/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.RationalGraphThree
public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaAlg

/-!
# Recovering coefficient support from a rational graph

The output derivative and the zero-output slice recover the denominator
and numerator. Thus an input omitted by the graph is omitted by both
coefficients. No reducedness, degree bounds, or characteristic assumption
is required.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.RationalGraphThree

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

noncomputable section

variable {K : Type*} [Field K]

/-- The zero-output slice recovers the negated numerator. -/
theorem evalVarZero_two_graph (a b : MvPolynomial (Fin 2) K) :
    evalVarZero 2 (graph a b) = -rename Fin.castSucc a := by
  have he : (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) ∘
      (Fin.castSucc : Fin 2 → Fin 3) = fun i ↦ X (Fin.castSucc i) := by
    funext i
    fin_cases i <;> rfl
  simp only [graph, evalVarZero, map_sub, map_mul, aeval_X, update_self,
    mul_zero, zero_sub, aeval_rename, he]
  rw [rename_eq_aeval]
  rfl

/-- Differentiation in the graph's output recovers its denominator. -/
theorem pderiv_two_graph (a b : MvPolynomial (Fin 2) K) :
    pderiv 2 (graph a b) = rename Fin.castSucc b := by
  have hz (p : MvPolynomial (Fin 2) K) :
      pderiv (2 : Fin 3) (rename Fin.castSucc p) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    simp only [mem_vars_iff_degreeOf_ne_zero, degreeOf_two_rename_castSucc,
      ne_eq, not_not]
  simp [graph, Derivation.leibniz, hz, smul_eq_mul]

/-- Every input absent from the graph is absent from both coefficients. -/
theorem notMem_coefficients_of_notMem_graph {a b : MvPolynomial (Fin 2) K}
    {i : Fin 2} (hi : Fin.castSucc i ∉ (graph a b).vars) :
    i ∉ a.vars ∧ i ∉ b.vars := by
  have hren (p : MvPolynomial (Fin 2) K) (hp : i ∈ p.vars) :
      Fin.castSucc i ∈ (rename Fin.castSucc p).vars := by
    apply mem_vars_iff_degreeOf_ne_zero.mpr
    rw [degreeOf_rename_of_injective (Fin.castSucc_injective 2)]
    exact mem_vars_iff_degreeOf_ne_zero.mp hp
  constructor
  · intro ha
    apply hi
    apply vars_evalVarZero_subset 2 (graph a b)
    rw [evalVarZero_two_graph, vars_neg]
    exact hren a ha
  · intro hb
    apply hi
    apply vars_pderiv_subset' 2 (graph a b)
    rw [pderiv_two_graph]
    exact hren b hb

end

end IntegrableSystems.CubeType.O2DirectPhase3.RationalGraphThree
