/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPoleTools

/-!
# The lower poles in the additive normal form

Explicit rational roots of the lower output slopes, and the nonvanishing
facts used when specializing the cleared upper equations in dossier §10.7.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditivePole

open Function Finset MvPolynomial O2Direct OneSlotNormalized OneSlotAdditiveForm
open OneSlotAdditiveCube OneSlotPoleTools

noncomputable section

variable {K : Type*} [Field K]

/-- The part of a lower slope independent of its last initial edge. -/
def remainder (F : MvPolynomial (Fin 4) K) (A : Fin 3 → MvPolynomial (Fin 4) K)
    (c : Fin 4) : MvPolynomial (Fin 11) K :=
  atBase (lowerCube c) F + atBase (lowerCube c) (A 0) * X (lowerEdges c 0) +
    atBase (lowerCube c) (A 1) * X (lowerEdges c 1)

/-- The affine root of a lower output slope in its last initial edge. -/
def pole (F : MvPolynomial (Fin 4) K) (A : Fin 3 → MvPolynomial (Fin 4) K)
    (c : Fin 4) : RatF (Fin 11) K :=
  -toRat (remainder F A c) / toRat (atBase (lowerCube c) (A 2))

/-- Polynomial specialization at the selected lower pole. -/
def ev (F : MvPolynomial (Fin 4) K) (A : Fin 3 → MvPolynomial (Fin 4) K)
    (c : Fin 4) : MvPolynomial (Fin 11) K →ₐ[K] RatF (Fin 11) K :=
  substitute (lowerEdges c 2) (pole F A c)

/-- The displayed affine expansion of a lower slope. -/
theorem lower_eq_linear (F : MvPolynomial (Fin 4) K)
    (A : Fin 3 → MvPolynomial (Fin 4) K) (c : Fin 4) :
    lower F A c = atBase (lowerCube c) (A 2) * X (lowerEdges c 2) + remainder F A c := by
  simp only [lower, remainder, Fin.sum_univ_three]
  ring

/-- The remainder omits the last initial edge. -/
theorem pderiv_remainder_last (F : MvPolynomial (Fin 4) K)
    (A : Fin 3 → MvPolynomial (Fin 4) K) (c : Fin 4) :
    pderiv (lowerEdges c 2) (remainder F A c) = 0 := by
  have hb : ∀ i, baseOnCube (lowerCube c) i ≠ lowerEdges c 2 := by fin_cases c <;> decide
  have h0 : lowerEdges c 0 ≠ lowerEdges c 2 := by fin_cases c <;> decide
  have h1 : lowerEdges c 1 ≠ lowerEdges c 2 := by fin_cases c <;> decide
  simp [remainder, Derivation.leibniz, smul_eq_mul, pderiv_atBase_omitted _ hb,
    pderiv_X_of_ne h0, pderiv_X_of_ne h1]

/-- Every polynomial on the lower base is fixed by its pole substitution. -/
theorem ev_atBase [CharZero K] (F G : MvPolynomial (Fin 4) K)
    (A : Fin 3 → MvPolynomial (Fin 4) K) (c : Fin 4) :
    ev F A c (atBase (lowerCube c) G) = toRat (atBase (lowerCube c) G) :=
  substitute_eq_toRat (pderiv_atBase_omitted _ (by fin_cases c <;> decide))

/-- The chosen pole annihilates its lower output slope. -/
theorem ev_lower [CharZero K] (F : MvPolynomial (Fin 4) K)
    {A : Fin 3 → MvPolynomial (Fin 4) K} (hA : A 2 ≠ 0) (c : Fin 4) :
    ev F A c (lower F A c) = 0 := by
  rw [lower_eq_linear]
  exact substitute_linear_root (atBase_ne_zero hA _)
    (pderiv_atBase_omitted _ (by fin_cases c <;> decide)) (pderiv_remainder_last F A c)

/-- The output-slope root omits any coordinate absent from its defining base and first two edges. -/
theorem pderivFrac_pole_omitted (F : MvPolynomial (Fin 4) K)
    (A : Fin 3 → MvPolynomial (Fin 4) K) {c : Fin 4} {j : Fin 11}
    (hb : ∀ i, baseOnCube (lowerCube c) i ≠ j)
    (h0 : lowerEdges c 0 ≠ j) (h1 : lowerEdges c 1 ≠ j) :
    pderivFrac j (pole F A c) = 0 := by
  have hr : pderiv j (remainder F A c) = 0 := by
    simp [remainder, Derivation.leibniz, smul_eq_mul, pderiv_atBase_omitted _ hb,
      pderiv_X_of_ne h0, pderiv_X_of_ne h1]
  simp [pole, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat, hr,
    pderiv_atBase_omitted _ hb]

/-- The first edge changes the pole with a nonzero base-coefficient ratio. -/
theorem pderivFrac_pole_first (F : MvPolynomial (Fin 4) K)
    {A : Fin 3 → MvPolynomial (Fin 4) K} (hA : A 2 ≠ 0) (c : Fin 4) :
    pderivFrac (lowerEdges c 0) (pole F A c) =
      -toRat (atBase (lowerCube c) (A 0)) / toRat (atBase (lowerCube c) (A 2)) := by
  have hb : ∀ i, baseOnCube (lowerCube c) i ≠ lowerEdges c 0 := by fin_cases c <;> decide
  have h10 : lowerEdges c 1 ≠ lowerEdges c 0 := by fin_cases c <;> decide
  have hr : pderiv (lowerEdges c 0) (remainder F A c) = atBase (lowerCube c) (A 0) := by
    simp [remainder, Derivation.leibniz, smul_eq_mul, pderiv_atBase_omitted _ hb,
      pderiv_X_of_ne h10]
  have hn := toRat_ne_zero_iff.mpr (atBase_ne_zero hA (lowerCube c))
  simp only [pole, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat, hr,
    pderiv_atBase_omitted _ hb, toRat_zero, mul_zero, sub_zero]
  field_simp

/-- Parallel coefficient forms give a lower coefficient determinant with no edge variables. -/
theorem lower_cross (F1 F0 : MvPolynomial (Fin 4) K)
    {A B : Fin 3 → MvPolynomial (Fin 4) K} (hpar : ∀ i j, A i * B j = A j * B i)
    (c : Fin 4) (j : Fin 3) :
    atBase (lowerCube c) (A j) * lower F0 B c -
      atBase (lowerCube c) (B j) * lower F1 A c =
        atBase (lowerCube c) (A j * F0 - B j * F1) := by
  have h (i : Fin 3) := congrArg (rename (baseOnCube (lowerCube c))) (hpar j i)
  simp only [map_mul] at h
  simp only [lower, atBase, map_sub, map_mul, Fin.sum_univ_three]
  linear_combination X (lowerEdges c 0) * h 0 + X (lowerEdges c 1) * h 1 +
    X (lowerEdges c 2) * h 2

/-- Irreducibility makes the lower constant coefficient nonzero at a pole of its slope. -/
theorem ev_lower_const_ne_zero [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {F1 F0 : MvPolynomial (Fin 4) K} {A B : Fin 3 → MvPolynomial (Fin 4) K}
    (hform : P = OneSlotAdditiveForm.rule F1 F0 A B)
    (hpar : ∀ i j, A i * B j = A j * B i) (hA : A 2 ≠ 0) (c : Fin 4) :
    ev F1 A c (lower F0 B c) ≠ 0 := by
  have hD : A 2 * F0 - B 2 * F1 ≠ 0 := by
    intro hz
    have hn := splitDet_ne_zero_of_irrFull hirr hMA hvars (show high 2 ≠ 7 by decide)
    apply hn
    rw [splitDet_high_of_parallel hMA hform hpar]
    have he : F1 * B 2 - F0 * A 2 = 0 := by linear_combination -hz
    rw [he, map_zero]
  have h := congrArg (ev F1 A c) (lower_cross F1 F0 hpar c 2)
  rw [map_sub, map_mul, map_mul, ev_lower F1 hA c, mul_zero, sub_zero,
    ev_atBase, ev_atBase] at h
  intro hz
  rw [hz, mul_zero] at h
  exact (toRat_ne_zero_iff.mpr (atBase_ne_zero hD _)) h.symm

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditivePole
