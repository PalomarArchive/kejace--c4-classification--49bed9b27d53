/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMoving

/-! # Derivatives of the affine cube root through split determinants -/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.CubeRootDerivative

open Finset MvPolynomial
open IntegrableSystems.CubeType.O2Direct

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The total derivative of a solved cube root is a weighted sum of
its split determinants. This formula includes a zero evaluated slope. -/
theorem formula (δ : Derivation K L L) (g : Fin 8 → L)
    (P : MvPolynomial (Fin 8) K) :
    δ (-aeval g (evalVarZero 7 P) / aeval g (pderiv 7 P)) =
      -(∑ k : Fin 8, aeval g (splitDet P k) * δ (g k)) /
        aeval g (pderiv 7 P) ^ 2 := by
  rw [Derivation.leibniz_div, map_neg, FaceDivisor.derivation_aeval,
    FaceDivisor.derivation_aeval]
  simp only [smul_eq_mul, splitDet, map_sub, map_mul]
  have hn :
      aeval g (pderiv 7 P) * -(∑ k : Fin 8, aeval g (pderiv k (evalVarZero 7 P)) * δ (g k)) -
        -aeval g (evalVarZero 7 P) * (∑ k : Fin 8, aeval g (pderiv k (pderiv 7 P)) * δ (g k)) =
      -(∑ k : Fin 8, (aeval g (pderiv 7 P) * aeval g (pderiv k (evalVarZero 7 P)) -
        aeval g (evalVarZero 7 P) * aeval g (pderiv k (pderiv 7 P))) * δ (g k)) := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, neg_mul, Finset.mul_sum,
      mul_assoc, Finset.sum_neg_distrib]
    ring
  rw [hn]
  simp only [inv_pow, div_eq_mul_inv, mul_comm]

/-- If every determinant-weighted velocity vanishes, the root is constant. -/
theorem zero_of_terms (δ : Derivation K L L) (g : Fin 8 → L)
    (P : MvPolynomial (Fin 8) K)
    (h : ∀ k, aeval g (splitDet P k) * δ (g k) = 0) :
    δ (-aeval g (evalVarZero 7 P) / aeval g (pderiv 7 P)) = 0 := by
  rw [formula]
  simp only [h, sum_const_zero, neg_zero, zero_div]

/-- A single moving input with nonzero velocity and determinant forces
a nonzero root derivative, provided the solved slope survives. -/
theorem ne_of_single (δ : Derivation K L L) (g : Fin 8 → L)
    (P : MvPolynomial (Fin 8) K) (j : Fin 8)
    (hg : ∀ k, k ≠ j → δ (g k) = 0)
    (hv : δ (g j) ≠ 0) (hd : aeval g (splitDet P j) ≠ 0)
    (ha : aeval g (pderiv 7 P) ≠ 0) :
    δ (-aeval g (evalVarZero 7 P) / aeval g (pderiv 7 P)) ≠ 0 := by
  rw [formula, sum_eq_single j]
  · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hd hv)) (pow_ne_zero _ ha)
  · intro k _ hk
    rw [hg k hk, mul_zero]
  · intro hj
    exact (hj (mem_univ j)).elim

end

end IntegrableSystems.CubeType.O2DirectPhase3.CubeRootDerivative
