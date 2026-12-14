/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootSpace
public import IntegrableSystems.Classification.O2DirectPhase3.DiagTwoSlices

/-!
# Four-coordinate representations of odd multi-affine sections

The sixteen coefficients here are extracted from the actual polynomial. They
connect elementary interpolation to the section-space API, without assuming
the diagonal-root dimension bound.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagTwoSlices

open MvPolynomial Finset ParityPencil DiagRootLinear

noncomputable section

variable {K : Type*} [Field K]

/-- A polynomial supported in a block has its monomial expansion inside that block. -/
theorem block_expansion {P : MvPolynomial (Fin 8) K} {S : Finset (Fin 8)}
    (hP : PolyMA P) (hv : P.vars ⊆ S) :
    P = ∑ T ∈ S.powerset, C (Multiaffine.recover P T) * ∏ j ∈ T, X j := by
  conv_lhs => rw [← Multiaffine.polynomial_recover P hP]
  change (∑ T : Finset (Fin 8), C (Multiaffine.recover P T) * ∏ j ∈ T, X j) = _
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro T _ hT
  have hz : Multiaffine.recover P T = 0 := by
    by_contra hn
    have hm : Multiaffine.squarefreeExponent T ∈ P.support := mem_support_iff.mpr hn
    apply hT
    rw [mem_powerset]
    exact (Multiaffine.squarefreeExponent_support T ▸ support_subset_vars_of_mem_support hm).trans hv
  rw [hz, C_0, zero_mul]

/-- The scalar coefficients in the fixed odd-slot order 1,2,3,7. -/
def oddCoordinates (P : MvPolynomial (Fin 8) K) : Fin 16 → K :=
  ![Multiaffine.recover P ∅,
    Multiaffine.recover P {7}, Multiaffine.recover P {3}, Multiaffine.recover P {3, 7},
    Multiaffine.recover P {2}, Multiaffine.recover P {2, 7},
    Multiaffine.recover P {2, 3}, Multiaffine.recover P {2, 3, 7},
    Multiaffine.recover P {1}, Multiaffine.recover P {1, 7},
    Multiaffine.recover P {1, 3}, Multiaffine.recover P {1, 3, 7},
    Multiaffine.recover P {1, 2}, Multiaffine.recover P {1, 2, 7},
    Multiaffine.recover P {1, 2, 3}, Multiaffine.recover P {1, 2, 3, 7}]

/-- An actual odd section equals the sixteen-coefficient expression. -/
theorem eq_form_oddCoordinates {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hv : P.vars ⊆ oddSlots) :
    P = form (fun j ↦ C (oddCoordinates P j)) (X 1) (X 2) (X 3) (X 7) := by
  have hs : oddSlots.powerset =
      {∅, {7}, {3}, {3, 7}, {2}, {2, 7}, {2, 3}, {2, 3, 7},
       {1}, {1, 7}, {1, 3}, {1, 3, 7}, {1, 2}, {1, 2, 7},
       {1, 2, 3}, {1, 2, 3, 7}} := by decide
  conv_lhs => rw [block_expansion hP hv, hs]
  simp (disch := decide) [form, oddCoordinates, Finset.sum_insert, Finset.prod_insert]
  <;> ring

/-- Evaluation of an odd section is evaluation of its extracted coordinates. -/
theorem eval_eq_form {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hv : P.vars ⊆ oddSlots) (x : Fin 8 → K) :
    eval x P = form (oddCoordinates P) (x 1) (x 2) (x 3) (x 7) := by
  conv_lhs => rw [eq_form_oddCoordinates hP hv]
  simp [form]

/-- The two-diagonal interpolation formula for an actual odd polynomial section. -/
theorem eq_five_parameter_of_two_slices [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hv : P.vars ⊆ oddSlots)
    (ha : ∀ a b : K, eval ![0, a, b, a, 0, 0, 0, a] P = 0)
    (hb : ∀ a b : K, eval ![0, a, b, b, 0, 0, 0, b] P = 0) :
    let k := oddCoordinates P
    P = C (k 12) * (X 3 - X 1) * (X 7 - X 2) +
      (X 7 - X 3) * (C (k 1) + C (k 9 + k 12) * X 1 + C (k 5) * X 2 +
        C (k 13) * X 1 * X 2) := by
  dsimp only
  have ha' (a b : K) : form (oddCoordinates P) a b a a = 0 := by
    simpa [eval_eq_form hP hv] using ha a b
  have hb' (a b : K) : form (oddCoordinates P) a b b b = 0 := by
    simpa [eval_eq_form hP hv] using hb a b
  apply MvPolynomial.funext
  intro x
  rw [eval_eq_form hP hv, form_eq_of_two_slices _ ha' hb']
  simp

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagTwoSlices
