/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagRoot

/-!
# Elementary algebra for diagonal-root coefficient spaces

These interpolation lemmas concern affine polynomial substitutions. They do
not assume cube consistency and do not close the diagonal-root conjecture.
The module obeys the dependency restrictions of O2 Path A.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- An affine polynomial in one slot that vanishes when that slot equals
one of two distinct indeterminates is zero. -/
theorem eq_zero_of_two_diagonal_slices {Q : MvPolynomial (Fin 8) K}
    {u v w : Fin 8} (huv : u ≠ v) (hQ : Q.degreeOf w ≤ 1)
    (hu : bdSl u w 1 0 Q = 0) (hv : bdSl v w 1 0 Q = 0) : Q = 0 := by
  simp only [bdSl_split 1 0 hQ, C_1, C_0, one_mul, add_zero] at hu hv
  have hprod : (X u - X v) * pderiv w Q = 0 := by
    linear_combination hu - hv
  have hd : pderiv w Q = 0 := (mul_eq_zero.mp hprod).resolve_left
    (sub_ne_zero.mpr (fun h ↦ huv (X_injective h)))
  have hz : O2Direct.evalVarZero w Q = 0 := by simpa [hd] using hu
  simpa only [hd, hz, zero_mul, zero_add] using
    (O2Direct.eq_pderiv_mul_X_add_of_deg_le_one hQ)

/-- A nonzero univariate weight can be cancelled from an identity that holds
at every polynomial input over an infinite field. -/
theorem eq_zero_of_weighted_eval [Infinite K] {σ : Type*}
    {Q : MvPolynomial σ K} {d : Polynomial K} (hd : d ≠ 0) (u : σ)
    (h : ∀ x : σ → K, Polynomial.eval (x u) d * MvPolynomial.eval x Q = 0) : Q = 0 := by
  have hp : d.toMvPolynomial u * Q = 0 := MvPolynomial.funext fun x ↦ by
    simpa using h x
  exact (mul_eq_zero.mp hp).resolve_left fun h0 ↦
    hd (Polynomial.toMvPolynomial_injective u (by simpa using h0))

end

end IntegrableSystems.CubeType.O2DirectPhase3
