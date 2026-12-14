module

public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariant

/-!
# Dominance from a Jacobian right inverse, block-difference left-inverse bridge, and scaling invariance

This module provides reusable, parameter-uniform algebraic lemmas for `O2ResidualInvariant`:

* `aeval_injective_of_jacobian_rightInverse`: if the `n × m` Jacobian `J(z)` of a polynomial map
  `W : Fin n → MvPolynomial (Fin m) L` at a point `z : Fin m → L` admits a right inverse modulo a
  nonzero scalar (`J(z) * T = d • 1`, `d ≠ 0`), then `aeval W` is injective. This avoids selecting
  an `n × n` minor or splitting cases on parameters by composing `W` with the affine slice
  `y ↦ z + T y` whose square Jacobian at `0` is `d • 1`.
* `aeval_injective_of_blockDiffMatrix_leftInverse`: a single left inverse `Lmat` of the specialized
  block difference matrix `(blockDiffMatrix W).map (eval z)` modulo `d ≠ 0` restricts to a right
  inverse for every individual Jacobian `J_l(z)` (`l : Fin (k + 1)`), proving dominance of all
  `k + 1` maps simultaneously.
* `commonRatInvariantRigidFrac_of_blockDiffMatrix_leftInverse`: combines the above with
  `mulVec_injective_of_leftInverse_eval` and `commonRatInvariantRigidFrac_of_mulVec_injective`.
* `aeval_injective_of_scale` and `commonRatInvariantRigidFrac_of_scale`: dominance and
  `CommonRatInvariantRigidFrac` are invariant under any nonzero coordinate scaling
  `W l i ↦ C (c i) * W l i` (in particular, scaling the last three outputs `(P, Q, R)` by a
  common nonzero projective factor `μ ≠ 0`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualInvariantJFamily

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2ResidualJacobian
open IntegrableSystems.CubeType.O2ResidualWeighted
open IntegrableSystems.CubeType.O2ResidualInvariant

noncomputable section

variable {L : Type*} [Field L]

/-! ## 1. Dominance from a Jacobian right inverse at a point -/

/-- **Jacobian right-inverse dominance criterion**: if a polynomial map
`W : Fin n → MvPolynomial (Fin m) L` over a field `L` has a point `z : Fin m → L` and a matrix
`T : Matrix (Fin m) (Fin n) L` such that `J(z) * T = d • 1` with `d ≠ 0`, then `aeval W` is
injective. -/
theorem aeval_injective_of_jacobian_rightInverse {n m : ℕ}
    (W : Fin n → MvPolynomial (Fin m) L) (z : Fin m → L)
    (T : Matrix (Fin m) (Fin n) L) {d : L} (hd : d ≠ 0)
    (hJT : Matrix.of (fun i k ↦ MvPolynomial.eval z (pderiv k (W i))) * T =
      d • (1 : Matrix (Fin n) (Fin n) L)) :
    Function.Injective (aeval W : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin m) L) := by
  let Φ : Fin m → MvPolynomial (Fin n) L := fun k ↦ C (z k) + ∑ j : Fin n, C (T k j) * X j
  let W' : Fin n → MvPolynomial (Fin n) L := fun i ↦ aeval Φ (W i)
  have hpderiv_Φ : ∀ (k : Fin m) (j : Fin n), pderiv j (Φ k) = C (T k j) := fun k j ↦ by
    simp only [Φ, map_add, pderiv_C, zero_add, map_sum, pderiv_mul, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [pderiv_X_of_ne hj']
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have heval0_Φ : ∀ k : Fin m, MvPolynomial.eval (0 : Fin n → L) (Φ k) = z k := fun k ↦ by
    simp [Φ]
  have heval0_aeval : ∀ f : MvPolynomial (Fin m) L,
      MvPolynomial.eval (0 : Fin n → L) (aeval Φ f) = MvPolynomial.eval z f := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k ih => simp only [map_mul, aeval_X, eval_X, ih, heval0_Φ]
  have heval0_pderiv_W' : ∀ i j : Fin n,
      MvPolynomial.eval (0 : Fin n → L) (pderiv j (W' i)) =
        (Matrix.of (fun i k ↦ MvPolynomial.eval z (pderiv k (W i))) * T) i j := fun i j ↦ by
    change MvPolynomial.eval (0 : Fin n → L) (pderiv j (aeval Φ (W i))) = _
    rw [pderiv_aeval_chain, map_sum]
    simp only [map_mul, heval0_aeval, hpderiv_Φ, eval_C, Matrix.mul_apply, Matrix.of_apply]
  have hdet_ne : jacobianDet W' id ≠ 0 := by
    intro h0
    have hev : MvPolynomial.eval (0 : Fin n → L) (jacobianDet W' id) = 0 := by
      rw [h0, map_zero]
    have hmat : (Matrix.of fun i j ↦ pderiv j (W' i)).map (MvPolynomial.eval (0 : Fin n → L)) =
        d • (1 : Matrix (Fin n) (Fin n) L) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, heval0_pderiv_W', hJT]
    have hdet_eval : MvPolynomial.eval (0 : Fin n → L) (jacobianDet W' id) =
        ((Matrix.of fun i j ↦ pderiv j (W' i)).map (MvPolynomial.eval (0 : Fin n → L))).det := by
      unfold jacobianDet
      exact RingHom.map_det (MvPolynomial.eval (0 : Fin n → L)) _
    rw [hdet_eval, hmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hev
    exact pow_ne_zero n hd hev
  have hW'_inj : Function.Injective (aeval W' : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L) :=
    aeval_injective_of_jacobianDet_ne_zero W' id injective_id hdet_ne
  have hcomp : (aeval W' : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L) =
      (aeval Φ).comp (aeval W) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [W']
  intro f₁ f₂ hf
  apply hW'_inj
  rw [hcomp, AlgHom.comp_apply, AlgHom.comp_apply, hf]

/-! ## 2. Block-difference left inverse implies dominance of every map and full rigidity -/

/-- A left inverse `Lmat` of the specialized block difference matrix `(blockDiffMatrix W).map
(eval z)` modulo a nonzero scalar `d ≠ 0` restricts to a right inverse for each individual
Jacobian `J_l(z)` (`l : Fin (k + 1)`), hence implies dominance (`aeval (W l)` injective) for
every `l`. -/
theorem aeval_injective_of_blockDiffMatrix_leftInverse {k n m : ℕ}
    (W : Fin (k + 1) → Fin n → MvPolynomial (Fin m) L) (z : Fin m → L)
    (Lmat : Matrix (Fin (k + 1) × Fin n) (Fin k × Fin m) L) {d : L} (hd : d ≠ 0)
    (hinv : Lmat * (blockDiffMatrix W).map (MvPolynomial.eval z) =
      d • (1 : Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) L)) :
    ∀ l : Fin (k + 1),
      Function.Injective (aeval (W l) : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin m) L) := by
  intro l
  refine Fin.cases ?_ (fun s ↦ ?_) l
  · -- Block `0`: sum the `k` negative source blocks.
    let T : Matrix (Fin m) (Fin n) L := Matrix.of fun j i ↦ -(∑ r : Fin k, Lmat (0, i) (r, j))
    refine aeval_injective_of_jacobian_rightInverse (W 0) z T hd ?_
    ext i' i
    have hEntry := congrArg (fun M ↦ M (0, i) (0, i')) hinv
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.map_apply, blockDiffMatrix,
      Matrix.of_apply, (Fin.succ_ne_zero _).symm, ↓reduceIte, map_neg, Matrix.smul_apply,
      Matrix.one_apply, Prod.mk.injEq, true_and, smul_eq_mul, mul_boole] at hEntry
    simp only [Matrix.mul_apply, Matrix.of_apply, T, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_boole]
    have hsum : (∑ j : Fin m, MvPolynomial.eval z (pderiv j (W 0 i')) *
          -(∑ r : Fin k, Lmat (0, i) (r, j))) =
        ∑ r : Fin k, ∑ j : Fin m, Lmat (0, i) (r, j) * -MvPolynomial.eval z (pderiv j (W 0 i')) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hsum, hEntry]
    by_cases h : i = i'
    · subst h; simp
    · simp [h, Ne.symm h]
  · -- Block `s.succ`: restrict to source block `s`.
    let T : Matrix (Fin m) (Fin n) L := Matrix.of fun j i ↦ Lmat (s.succ, i) (s, j)
    refine aeval_injective_of_jacobian_rightInverse (W s.succ) z T hd ?_
    ext i' i
    have hEntry := congrArg (fun M ↦ M (s.succ, i) (s.succ, i')) hinv
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.map_apply, blockDiffMatrix,
      Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, true_and, smul_eq_mul, mul_boole] at hEntry
    have hcollapse : (∑ r : Fin k, ∑ j : Fin m,
          Lmat (s.succ, i) (r, j) *
            MvPolynomial.eval z (if s.succ = r.succ then pderiv j (W r.succ i') else 0)) =
        ∑ j : Fin m, MvPolynomial.eval z (pderiv j (W s.succ i')) * Lmat (s.succ, i) (s, j) := by
      rw [Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [mul_comm]
      · intro r _ hrs
        have hne : s.succ ≠ r.succ := fun h ↦ hrs ((Fin.succ_injective k h).symm)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ s) hnot
    rw [hcollapse] at hEntry
    simp only [Matrix.mul_apply, Matrix.of_apply, T, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_boole, hEntry]
    by_cases h : i = i'
    · subst h; simp
    · simp [h, Ne.symm h]

/-- **One-certificate rigidity criterion**: over any characteristic-zero field `L`, a single left
inverse `Lmat` of `(blockDiffMatrix W).map (eval z)` modulo `d ≠ 0` implies both dominance of all
maps `W l` and `CommonRatInvariantRigidFrac (L := L) W`. -/
theorem commonRatInvariantRigidFrac_of_blockDiffMatrix_leftInverse [CharZero L] {k n m : ℕ}
    (W : Fin (k + 1) → Fin n → MvPolynomial (Fin m) L) (z : Fin m → L)
    (Lmat : Matrix (Fin (k + 1) × Fin n) (Fin k × Fin m) L) {d : L} (hd : d ≠ 0)
    (hinv : Lmat * (blockDiffMatrix W).map (MvPolynomial.eval z) =
      d • (1 : Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) L)) :
    CommonRatInvariantRigidFrac (L := L) W :=
  commonRatInvariantRigidFrac_of_mulVec_injective W
    (aeval_injective_of_blockDiffMatrix_leftInverse W z Lmat hd hinv)
    (mulVec_injective_of_leftInverse_eval (blockDiffMatrix W) z Lmat hd hinv)

/-! ## 3. Invariance under nonzero coordinate scaling -/

/-- Nonzero diagonal scaling of output coordinates preserves dominance (`aeval` injectivity). -/
theorem aeval_injective_of_scale {n m : ℕ}
    (W : Fin n → MvPolynomial (Fin m) L) (c : Fin n → L) (hc : ∀ i, c i ≠ 0)
    (hdom : Function.Injective (aeval W : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin m) L)) :
    Function.Injective
      (aeval (fun i ↦ C (c i) * W i) : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin m) L) := by
  let σ : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L :=
    aeval (fun i ↦ C (c i) * X i)
  let σInv : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L :=
    aeval (fun i ↦ C (c i)⁻¹ * X i)
  have hcomp : (aeval (fun i ↦ C (c i) * W i) : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin m) L) =
      (aeval W).comp σ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [σ]
  have hleft : σInv.comp σ = AlgHom.id L (MvPolynomial (Fin n) L) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, σ, σInv, aeval_X, map_mul, aeval_C,
      algebraMap_eq]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul]
  have hσ_inj : Function.Injective σ := by
    intro f₁ f₂ hf
    have := congrArg σInv hf
    simpa [← AlgHom.comp_apply, hleft] using this
  rw [hcomp]
  exact hdom.comp hσ_inj

/-- Nonzero diagonal scaling of output coordinates preserves `CommonRatInvariantRigidFrac`. -/
theorem commonRatInvariantRigidFrac_of_scale {k n m : ℕ}
    (W : Fin k → Fin n → MvPolynomial (Fin m) L) (c : Fin n → L) (hc : ∀ i, c i ≠ 0)
    (hrigid : CommonRatInvariantRigidFrac (L := L) W) :
    CommonRatInvariantRigidFrac (L := L) (fun l i ↦ C (c i) * W l i) := by
  let σ : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L :=
    aeval (fun i ↦ C (c i) * X i)
  let σInv : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin n) L :=
    aeval (fun i ↦ C (c i)⁻¹ * X i)
  have hleft : σInv.comp σ = AlgHom.id L (MvPolynomial (Fin n) L) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, σ, σInv, aeval_X, map_mul, aeval_C,
      algebraMap_eq]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul]
  have hσ_inj : Function.Injective σ := by
    intro f₁ f₂ hf
    have := congrArg σInv hf
    simpa [← AlgHom.comp_apply, hleft] using this
  have hcomp : ∀ l : Fin k,
      (aeval (fun i ↦ C (c i) * W l i) : MvPolynomial (Fin n) L →ₐ[L] MvPolynomial (Fin m) L) =
        (aeval (W l)).comp σ := fun l ↦ by
    apply MvPolynomial.algHom_ext
    intro i
    simp [σ]
  intro P Q hP hfrac
  have hσP : σ P ≠ 0 := fun h0 ↦ hP (hσ_inj (by rw [h0, map_zero]))
  obtain ⟨a, ha⟩ := hrigid (σ P) (σ Q) hσP fun l m ↦ by
    simpa only [hcomp, AlgHom.comp_apply] using hfrac l m
  refine ⟨a, hσ_inj ?_⟩
  rw [ha, map_mul, show σ (C a) = C a by simp [σ]]

end

end IntegrableSystems.CubeType.O2ResidualInvariantJFamily
