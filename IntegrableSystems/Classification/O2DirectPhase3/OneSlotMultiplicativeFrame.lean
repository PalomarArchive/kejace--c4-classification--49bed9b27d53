/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMultiplicativeSupport

/-!
# The normalized multiplicative determinant frame

In the common frame with roots `0, ∞`, the three high-slot determinants
are scalar multiples of the products of their six remaining coordinates.
The actual determinant equations imply opposite-corner support (§10.6).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeFrame

open Function Finset MvPolynomial O2Direct ParityPencil
open OneSlotMultiplicativeSupport OneSlotAdditiveForm

noncomputable section

variable {K : Type*} [Field K]

/-- The product of the four base coordinates. -/
def baseProduct : MvPolynomial (Fin 8) K := X 0 * X 1 * X 2 * X 3

/-- The other two high coordinates in the determinant of a selected slot. -/
def otherProduct (i : Fin 3) : MvPolynomial (Fin 8) K :=
  ![X 5 * X 6, X 4 * X 6, X 4 * X 5] i

/-- All three determinants in the common `0, ∞` frame. -/
def Frame (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ c : Fin 3 → K, ∀ i : Fin 3,
    splitDet P (high i) = C (c i) * baseProduct * otherProduct i

/-- Each determinant vanishes when another high coordinate is zero. -/
theorem eval_zero {P : MvPolynomial (Fin 8) K} (h : Frame P)
    {i j : Fin 3} (hij : i ≠ j) : evalVarZero (high j) (splitDet P (high i)) = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [hc]
  fin_cases i <;> fin_cases j <;>
    simp_all [high, baseProduct, otherProduct, evalVarZero, aeval_X, aeval_C]

/-- Every determinant is affine in each other high coordinate. -/
theorem second_zero {P : MvPolynomial (Fin 8) K} (h : Frame P) (i j : Fin 3) :
    pderiv (high j) (pderiv (high j) (splitDet P (high i))) = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [hc]
  fin_cases i <;> fin_cases j <;>
    simp [high, baseProduct, otherProduct, pderiv_mul, pderiv_X]

/-- The determinant frame gives both opposite-corner pair identities. -/
theorem pair_euler [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ) (h : Frame P) :
    PairEuler P 4 5 ∧ PairEuler P 4 6 := by
  constructor
  · exact pairEuler_of_multiplicative hirr hMA hvars (by decide) (by decide) (by decide)
      (eval_zero h (i := 0) (j := 1) (by decide))
      (eval_zero h (i := 1) (j := 0) (by decide))
      (second_zero h 0 1) (second_zero h 1 0)
  · exact pairEuler_of_multiplicative hirr hMA hvars (by decide) (by decide) (by decide)
      (eval_zero h (i := 0) (j := 2) (by decide))
      (eval_zero h (i := 2) (j := 0) (by decide))
      (second_zero h 0 2) (second_zero h 2 0)

/-- Opposite high-coordinate support follows from the actual determinant frame. -/
theorem opposite_base_rule [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ) (h : Frame P) :
    ∃ b5 b6 : Bool, ∃ U1 U0 V1 V0 : MvPolynomial (Fin 4) K,
      P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6 := by
  obtain ⟨h45, h46⟩ := pair_euler hirr hMA hvars h
  exact exists_opposite_base_rule hMA h45 h46

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeFrame
