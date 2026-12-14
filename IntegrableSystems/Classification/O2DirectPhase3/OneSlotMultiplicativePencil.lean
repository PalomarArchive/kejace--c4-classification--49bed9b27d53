/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMultiplicativeSlice
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMultiplicativeLower

/-!
# The output pencil on the multiplicative slice

Specialization is applied to polynomials first. The resulting lower ratios
are formed only after their denominators have been proved nonzero.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativePencil

open Function Finset MvPolynomial O2Direct
open OneSlotNormalized OneSlotAdditiveForm OneSlotAdditiveCube OneSlotMultiplicativeSupport
open OneSlotMultiplicativeLower OneSlotMultiplicativeFrame OneSlotMultiplicativeSlice

noncomputable section

variable {K : Type*} [Field K]

/-- Polynomial specialization at x14 = 0, followed by the fraction-field embedding. -/
def slice : MvPolynomial (Fin 11) K →ₐ[K] RatF (Fin 11) K :=
  (IsScalarTower.toAlgHom K (MvPolynomial (Fin 11) K) (RatF (Fin 11) K)).comp
    (aeval (update X 7 0))

/-- Specialization is performed before embedding in the fraction field. -/
theorem slice_apply (Q : MvPolynomial (Fin 11) K) : slice Q = toRat (evalVarZero 7 Q) := rfl

/-- The sliced initial coordinates. -/
theorem slice_X (j : Fin 11) : slice (X j : MvPolynomial (Fin 11) K) =
    if j = 7 then 0 else toRat (X j) := by
  rw [slice_apply]
  by_cases hj : j = 7 <;> simp [evalVarZero, hj]

/-- Cube 234 does not meet the sliced coordinate. -/
theorem slice_lowerCoeff_three [CharZero K] (F G : MvPolynomial (Fin 4) K) (b5 b6 : Bool) :
    evalVarZero 7 (lowerCoeff F G b5 b6 3) = lowerCoeff F G b5 b6 3 := by
  have hF := slice_atBase F 3
  have hG := slice_atBase G 3
  simp only [evalVarZero, aeval_eq_bind₁] at hF hG
  cases b5 <;> cases b6 <;>
    simp [evalVarZero, lowerCoeff, lowerEdges, hF, hG]

/-- The specialized lower coefficients on cube 234 are unchanged. -/
theorem slice_lower_three [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {U1 U0 V1 V0 : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (hform : P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6) :
    slice (lowerA (evalP P) 3) = toRat (lowerA (evalP P) 3) ∧
      slice (lowerB (evalP P) 3) = toRat (lowerB (evalP P) 3) := by
  obtain ⟨ha, hb⟩ := lower_coefficients hMA hform 3
  simp only [slice_apply, ha, hb, slice_lowerCoeff_three, and_self]

/-- The specialized lower slope is nonzero if the selected form has nonzero slope. -/
theorem slice_lowerA_ne_zero [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {U1 U0 V1 V0 : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (hform : P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6)
    (hZ1 : selected U1 V1 b5 ≠ 0) {c : Fin 4} (hc : c = 1 ∨ c = 2) :
    slice (lowerA (evalP P) c) ≠ 0 := by
  rw [slice_apply, (lower_coefficients hMA hform c).1]
  exact toRat_ne_zero_iff.mpr (slice_lowerCoeff_ne_zero hZ1 hc)

/-- Cancelling the nonzero monomial gives the same selected base root on both lower cubes. -/
theorem slice_lower_solve [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {U1 U0 V1 V0 : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (hform : P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6)
    (hZ1 : selected U1 V1 b5 ≠ 0) {c : Fin 4} (hc : c = 1 ∨ c = 2) :
    -slice (lowerB (evalP P) c) / slice (lowerA (evalP P) c) =
      OneSlotRational.atCube (lowerCube c)
        (OneSlotRational.ratio (selected U1 V1 b5) (selected U0 V0 b5)) := by
  obtain ⟨ha, hb⟩ := lower_coefficients hMA hform c
  rw [slice_apply, slice_apply, ha, hb, slice_lowerCoeff _ _ _ _ hc,
    slice_lowerCoeff _ _ _ _ hc, OneSlotRational.atCube_ratio]
  have hn := toRat_ne_zero_iff.mpr (sliceFactor_ne_zero (K := K) b5 b6 c)
  have hz := toRat_ne_zero_iff.mpr (atBase_ne_zero hZ1 (lowerCube c))
  simp only [map_mul, atBase] at hz ⊢
  field_simp

/-- The actual upper equation vanishes for every output value on the slice. -/
theorem pencil_eq_zero [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P)
    {U1 U0 V1 V0 : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (hform : P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6)
    (hZ1 : selected U1 V1 b5 ≠ 0) (t : RatF (Fin 11) K) :
    aeval ![toRat (X 4), 0, toRat (X 9), toRat (X 10),
      OneSlotRational.atCube 1 (OneSlotRational.ratio (selected U1 V1 b5) (selected U0 V0 b5)),
      OneSlotRational.atCube 2 (OneSlotRational.ratio (selected U1 V1 b5) (selected U0 V0 b5)),
      solCoord P 14, t] P = 0 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨hA, hB⟩ := upper_four_slice_zero hirr hMA hvars hGA hframe
  obtain ⟨ha3, hb3⟩ := slice_lower_three hMA hform
  have ha1 := slice_lowerA_ne_zero hMA hform hZ1 (c := 1) (Or.inl rfl)
  have ha2 := slice_lowerA_ne_zero hMA hform hZ1 (c := 2) (Or.inr rfl)
  have h3 : slice (lowerA (evalP P) 3) ≠ 0 := by
    rw [ha3]
    exact toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg 3)
  have hden : ∀ j : Fin 8, slice (upperD (evalP P) 1 3 j) ≠ 0 := by
    intro j
    fin_cases j <;> simp [upperD, ha1, ha2, h3]
  have he := OneSlotUpperCoefficients.specialize_pencil hMA 3 slice
    (by rw [slice_apply, hA, toRat_zero]) (by rw [slice_apply, hB, toRat_zero]) hden t
  have hs1 := slice_lower_solve hMA hform hZ1 (c := 1) (Or.inl rfl)
  have hs2 := slice_lower_solve hMA hform hZ1 (c := 2) (Or.inr rfl)
  convert he using 2
  ext j
  fin_cases j <;>
    simp [upperN, upperD, slice_X, map_neg, hs1, hs2, lowerCube, ha3, hb3, solCoord]

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativePencil
