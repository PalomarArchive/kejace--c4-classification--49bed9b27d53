/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMultiplicativeFrame
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotUpperCoefficients

/-!
# The multiplicative slice at x14 = 0

The first two-path identity forces both cleared coefficients of the fourth
upper equation to vanish on this slice (reviewed dossier §10.6).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeSlice

open Function Finset MvPolynomial O2Direct
open OneSlotMultiplicativeFrame OneSlotUpperCoefficients

noncomputable section

variable {K : Type*} [Field K]

/-- A lower solved coordinate is nonzero, as one of its derivatives is nonzero. -/
theorem lower_output_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hreg : regPoly (evalP P) ≠ 0) (l : Fin 4) :
    solCoord P ⟨11 + l.val, by omega⟩ ≠ 0 := by
  intro h
  have hd := pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg l (s := 4) (by decide)
  rw [h, pderivFrac_zero] at hd
  exact hd rfl

/-- Clearing the common lower slopes in the x12 two-path identity. -/
theorem first_two_path_cleared [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) :
    aeval (cubeRestrict P 6) (splitDet P 4) * toRat (upperA (evalP P) 3) ^ 2 *
        toRat (lowerW (evalP P) 5 0) =
      aeval (cubeRestrict P 7) (splitDet P 4) * toRat (upperA (evalP P) 2) ^ 2 *
        toRat (lowerW (evalP P) 5 1) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have h := (two_path_six hMA hGA).1
  change aeval (cubeRestrict P 6) (splitDet P 4) *
      (gradP P 7 7 * toRat (lowerA (evalP P) 1)) ^ 2 * toRat (lowerW (evalP P) 5 0) =
    aeval (cubeRestrict P 7) (splitDet P 4) *
      (gradP P 6 7 * toRat (lowerA (evalP P) 0)) ^ 2 * toRat (lowerW (evalP P) 5 1) at h
  have hp2 : lowerProduct P 2 = lowerA (evalP P) 0 * lowerA (evalP P) 2 *
      lowerA (evalP P) 3 := by simp [lowerProduct, Fin.prod_univ_three, upperLow]
  have hp3 : lowerProduct P 3 = lowerA (evalP P) 1 * lowerA (evalP P) 2 *
      lowerA (evalP P) 3 := by simp [lowerProduct, Fin.prod_univ_three, upperLow]
  rw [upperA_rat hMA hreg 3, upperA_rat hMA hreg 2, hp2, hp3]
  simp only [map_mul]
  change aeval (cubeRestrict P 6) (splitDet P 4) *
      (toRat (lowerA (evalP P) 1) * toRat (lowerA (evalP P) 2) *
        toRat (lowerA (evalP P) 3) * gradP P 7 7) ^ 2 * toRat (lowerW (evalP P) 5 0) =
    aeval (cubeRestrict P 7) (splitDet P 4) *
      (toRat (lowerA (evalP P) 0) * toRat (lowerA (evalP P) 2) *
        toRat (lowerA (evalP P) 3) * gradP P 6 7) ^ 2 * toRat (lowerW (evalP P) 5 1)
  linear_combination (toRat (lowerA (evalP P) 2) * toRat (lowerA (evalP P) 3)) ^ 2 * h

/-- The square relation between the cleared third and fourth upper slopes. -/
theorem upperA_square [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P) :
    (upperA (evalP P) 3) ^ 2 * (X 3 * X 6 * X 8) ^ 2 =
      (upperA (evalP P) 2) ^ 2 * (X 4 * X 7 * X 9) ^ 2 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨c, hc⟩ := hframe
  have h4 := hc 0
  change splitDet P 4 = C (c 0) * baseProduct * (X 5 * X 6) at h4
  have hc0 : c 0 ≠ 0 := by
    intro he
    apply splitDet_ne_zero_of_irrFull hirr hMA hvars (by decide : (4 : Fin 8) ≠ 7)
    simpa [he] using h4
  have h := first_two_path_cleared hMA hGA
  have hw0 := FaceLemmaAux.lowerW_eq_rename_splitDet hMA 0 4
  have hw1 := FaceLemmaAux.lowerW_eq_rename_splitDet hMA 1 4
  change lowerW (evalP P) 5 0 = _ at hw0
  change lowerW (evalP P) 5 1 = _ at hw1
  rw [hw0, hw1, h4] at h
  simp only [baseProduct, map_mul, aeval_C, aeval_X, rename_C, rename_X] at h
  have hy2 : solCoord P 13 ≠ 0 := lower_output_ne_zero hirr hMA hvars hreg 2
  have hy3 : solCoord P 14 ≠ 0 := lower_output_ne_zero hirr hMA hvars hreg 3
  let factor : RatF (Fin 11) K := toRat (C (c 0)) ^ 2 *
    toRat (X 0) * toRat (X 1) * toRat (X 2) * toRat (X 10) * solCoord P 13 * solCoord P 14
  have hf : factor ≠ 0 := by
    dsimp only [factor]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (toRat_ne_zero_iff.mpr (C_ne_zero.mpr hc0)))
        (toRat_ne_zero_iff.mpr (X_ne_zero 0))) (toRat_ne_zero_iff.mpr (X_ne_zero 1)))
        (toRat_ne_zero_iff.mpr (X_ne_zero 2))) (toRat_ne_zero_iff.mpr (X_ne_zero 10))) hy2) hy3
  apply toRat_injective
  apply mul_left_cancel₀ hf
  simp only [map_mul, map_pow]
  dsimp only [factor]
  change (toRat (C (c 0)) * (toRat (X 3) * toRat (X 6) * toRat (X 8) * toRat (X 10)) *
      (solCoord P 13 * solCoord P 14)) * toRat (upperA (evalP P) 3) ^ 2 *
      (toRat (C (c 0)) * (toRat (X 0) * toRat (X 1) * toRat (X 2) * toRat (X 3)) *
        (toRat (X 6) * toRat (X 8))) =
    (toRat (C (c 0)) * (toRat (X 4) * toRat (X 7) * toRat (X 9) * toRat (X 10)) *
      (solCoord P 13 * solCoord P 14)) * toRat (upperA (evalP P) 2) ^ 2 *
      (toRat (C (c 0)) * (toRat (X 0) * toRat (X 1) * toRat (X 2) * toRat (X 4)) *
        (toRat (X 7) * toRat (X 9))) at h
  linear_combination h

/-- A square relation for slopes and the cross equation give the same relation for constants. -/
theorem square_transfer {R : Type*} [CommRing R] [IsDomain R] {a b c d l r : R}
    (ha : a ≠ 0) (hab : a * d - c * b = 0) (hs : c ^ 2 * l ^ 2 = a ^ 2 * r ^ 2) :
    d ^ 2 * l ^ 2 = b ^ 2 * r ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  linear_combination (a * d + c * b) * l ^ 2 * hab + b ^ 2 * hs

/-- The square relation also holds for the cleared constant coefficients. -/
theorem upperB_square [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P) :
    (upperB (evalP P) 3) ^ 2 * (X 3 * X 6 * X 8) ^ 2 =
      (upperB (evalP P) 2) ^ 2 * (X 4 * X 7 * X 9) ^ 2 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  apply square_transfer (upperA_ne_zero_of_reg hreg 2) ?_
    (upperA_square hirr hMA hvars hGA hframe)
  have h := O2Direct.crossPoly_eq_zero_of_genericAgree hMA hGA 2 3
  unfold crossPoly at h
  linear_combination -h

private theorem slice_zero_of_square {F G : MvPolynomial (Fin 11) K}
    (h : F ^ 2 * (X 3 * X 6 * X 8) ^ 2 = G ^ 2 * (X 4 * X 7 * X 9) ^ 2) :
    evalVarZero 7 F = 0 := by
  have hh := congrArg (evalVarZero 7) h
  simp only [evalVarZero, map_mul, map_pow, aeval_X] at hh
  simp only [update_of_ne (by decide : (3 : Fin 11) ≠ 7),
    update_of_ne (by decide : (6 : Fin 11) ≠ 7),
    update_of_ne (by decide : (8 : Fin 11) ≠ 7),
    update_of_ne (by decide : (4 : Fin 11) ≠ 7),
    update_of_ne (by decide : (9 : Fin 11) ≠ 7), update_self, mul_zero,
    zero_mul, zero_pow (by decide : 2 ≠ 0)] at hh
  have hs := (mul_eq_zero.mp hh).resolve_right
    (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (X_ne_zero 3) (X_ne_zero 6)) (X_ne_zero 8)))
  simpa only [sq_eq_zero_iff, evalVarZero] using hs

/-- Both cleared coefficients of upper cube four vanish on x14 = 0. -/
theorem upper_four_slice_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P) :
    evalVarZero 7 (upperA (evalP P) 3) = 0 ∧ evalVarZero 7 (upperB (evalP P) 3) = 0 :=
  ⟨slice_zero_of_square (upperA_square hirr hMA hvars hGA hframe),
    slice_zero_of_square (upperB_square hirr hMA hvars hGA hframe)⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeSlice
