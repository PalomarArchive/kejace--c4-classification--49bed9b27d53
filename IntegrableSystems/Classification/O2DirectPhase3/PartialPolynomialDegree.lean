/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Degree bounds for a partial polynomial substitution -/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.PartialPolynomialDegree

open MvPolynomial Finset

/-- If only one input can contribute a given output variable, with degree
at most one, substitution does not increase the degree in that input. -/
theorem degreeOf_eval₂_le {R S σ τ : Type*} [CommSemiring R] [CommSemiring S]
    [Fintype σ] [DecidableEq σ] (f : R →+* S)
    (g : σ → MvPolynomial τ S) (i : τ) (j : σ)
    (hg : ∀ k, (g k).degreeOf i ≤ if k = j then 1 else 0)
    (p : MvPolynomial σ R) :
    (eval₂ (C.comp f) g p).degreeOf i ≤ p.degreeOf j := by
  classical
  rw [eval₂_eq']
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  change (C (f (p.coeff d)) * ∏ k, g k ^ d k).degreeOf i ≤ p.degreeOf j
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_prod_le i univ _).trans
  calc
    (∑ k, (g k ^ d k).degreeOf i) ≤ ∑ k, d k * (if k = j then 1 else 0) := by
      apply Finset.sum_le_sum
      intro k _
      exact (degreeOf_pow_le i (g k) (d k)).trans (Nat.mul_le_mul_left _ (hg k))
    _ = d j := by simp
    _ ≤ p.degreeOf j := monomial_le_degreeOf j hd

end IntegrableSystems.CubeType.O2DirectPhase3.PartialPolynomialDegree
