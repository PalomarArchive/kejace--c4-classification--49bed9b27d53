/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMultiplicativeSupport
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAdditiveCube
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotRational

/-!
# Lower coefficients on the multiplicative slice

The two lower cubes meeting x14 have the same surviving coefficient form.
Nonzero numerator and denominator coefficients give finite nonzero roots
on both cubes, with all monomial factors explicitly cancelled (§10.6).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeLower

open Function Finset MvPolynomial O2Direct
open OneSlotNormalized OneSlotAdditiveForm OneSlotAdditiveCube OneSlotMultiplicativeSupport

noncomputable section

variable {K : Type*} [Field K]

/-- A coefficient of the output variable on a lower cube. -/
def lowerCoeff (F G : MvPolynomial (Fin 4) K) (b5 b6 : Bool) (c : Fin 4) :
    MvPolynomial (Fin 11) K :=
  atBase (lowerCube c) F * (if b5 then X (lowerEdges c 1) else 1) *
      (if b6 then X (lowerEdges c 2) else 1) +
    atBase (lowerCube c) G * X (lowerEdges c 0) *
      (if !b5 then X (lowerEdges c 1) else 1) * (if !b6 then X (lowerEdges c 2) else 1)

/-- Base renaming agrees with the lower cube convention. -/
theorem rename_lower_base (F : MvPolynomial (Fin 4) K) (c : Fin 4) :
    rename (faceMap c) (rename baseSlots F) = atBase (lowerCube c) F := by
  unfold atBase
  rw [rename_rename]
  have hf : faceMap c ∘ baseSlots = baseOnCube (lowerCube c) := by
    ext i
    fin_cases c <;> fin_cases i <;> rfl
  rw [hf]

/-- Lower slope and constant term from the actual opposite-corner representation. -/
theorem lower_coefficients [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {U1 U0 V1 V0 : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (hform : P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6) (c : Fin 4) :
    lowerA (evalP P) c = lowerCoeff U1 V1 b5 b6 c ∧
      lowerB (evalP P) c = lowerCoeff U0 V0 b5 b6 c := by
  have hp : pderiv 7 P = oppositeRule (rename baseSlots U1) (rename baseSlots V1) b5 b6 := by
    rw [hform]
    cases b5 <;> cases b6 <;>
      simp [oppositeRule, bitFactor, pderiv_coefficient_seven, pderiv_X] <;> ring
  have hzero : evalVarZero 7 P = oppositeRule (rename baseSlots U0) (rename baseSlots V0) b5 b6 := by
    have hbase (F : MvPolynomial (Fin 4) K) :
        aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) (rename baseSlots F) =
          rename baseSlots F := by
      apply OneSlotPairCoefficients.evalVarZero_eq_self
      exact pderiv_base 7 (by decide) F
    rw [hform]
    cases b5 <;> cases b6 <;>
      simp only [oppositeRule, coefficient, bitFactor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false, evalVarZero, map_add, map_mul, map_one,
        aeval_X, update_self, mul_zero, zero_add, mul_one, hbase]
    all_goals simp [update_of_ne]
  rw [lowerA_eq_rename hMA, lowerB_eq_rename hMA, hp, hzero]
  cases b5 <;> cases b6 <;>
    simp only [oppositeRule, bitFactor, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, map_add, map_mul, map_one, rename_X, rename_lower_base, lowerCoeff]
  all_goals fin_cases c <;> simp [faceMap, lowerEdges]

/-- The coefficient selected by the vanishing of X5. -/
def selected (F G : MvPolynomial (Fin 4) K) (b5 : Bool) := if b5 then G else F

/-- The remaining monomial factor on the x14 slice. -/
def sliceFactor (b5 b6 : Bool) (c : Fin 4) : MvPolynomial (Fin 11) K :=
  (if b5 then X (lowerEdges c 0) else 1) *
    (if (if b5 then !b6 else b6) then X (lowerEdges c 2) else 1)

/-- The remaining monomial factor never vanishes identically. -/
theorem sliceFactor_ne_zero (b5 b6 : Bool) (c : Fin 4) : sliceFactor (K := K) b5 b6 c ≠ 0 := by
  cases b5 <;> cases b6 <;> simp [sliceFactor]

/-- All lower base polynomials are unchanged on the x14 slice. -/
theorem slice_atBase [CharZero K] (F : MvPolynomial (Fin 4) K) (c : Fin 4) :
    evalVarZero 7 (atBase (lowerCube c) F) = atBase (lowerCube c) F := by
  have hn : (7 : Fin 11) ∉ (atBase (lowerCube c) F).vars :=
    notMem_vars_of_pderiv_eq_zero (pderiv_atBase_omitted F (by fin_cases c <;> decide))
  unfold evalVarZero
  calc
    aeval (update X 7 0) (atBase (lowerCube c) F) = aeval X (atBase (lowerCube c) F) := by
      apply aeval_congr_vars
      intro j hj
      have hj7 : j ≠ 7 := fun he ↦ hn (he ▸ hj)
      exact update_of_ne hj7 0 X
    _ = _ := by simp

/-- The lower coefficient on cubes 124 and 134 has the stated single surviving factor. -/
theorem slice_lowerCoeff [CharZero K] (F G : MvPolynomial (Fin 4) K) (b5 b6 : Bool)
    {c : Fin 4} (hc : c = 1 ∨ c = 2) :
    evalVarZero 7 (lowerCoeff F G b5 b6 c) =
      atBase (lowerCube c) (selected F G b5) * sliceFactor b5 b6 c := by
  have hF := slice_atBase F c
  have hG := slice_atBase G c
  unfold evalVarZero at hF hG
  simp only [aeval_eq_bind₁] at hF hG
  rcases hc with rfl | rfl <;> cases b5 <;> cases b6 <;>
    simp [evalVarZero, lowerCoeff, selected, sliceFactor, lowerEdges, hF, hG, mul_assoc]

/-- A nonzero selected base coefficient gives a nonzero sliced lower coefficient. -/
theorem slice_lowerCoeff_ne_zero [CharZero K] {F G : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (h : selected F G b5 ≠ 0) {c : Fin 4} (hc : c = 1 ∨ c = 2) :
    evalVarZero 7 (lowerCoeff F G b5 b6 c) ≠ 0 := by
  rw [slice_lowerCoeff F G b5 b6 hc]
  exact mul_ne_zero (atBase_ne_zero h _) (sliceFactor_ne_zero b5 b6 c)

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeLower
