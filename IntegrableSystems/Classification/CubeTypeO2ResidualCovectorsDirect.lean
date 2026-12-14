/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariantJacobianRank
public import IntegrableSystems.Classification.CubeTypeO2ResidualInvariantJ
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Direct universal dominance and common-invariant rigidity for bilinear Hessians

This module gives a self-contained, parameter-uniform proof of dominance and common rational
invariant rigidity (`DominantRigid a b c d`) for the four weighted upper Hessian maps
`hessianW a b c d : Fin 4 → Fin 7 → MvPolynomial (Fin 10) K` over any field `K` of characteristic
zero, for every `(a, b, c, d)` outside the three singleton-factor planes `SingletonFactor a b c d`.

## Proof architecture

Instead of constructing explicit `28 × 30` polynomial left-inverse matrices across open charts and
boundary families, we exploit the exact block structure of `blockDiffMatrix (hessianW a b c d)`:

1. **Kernel triviality suffices**: at any specialization point `z : Fin 10 → K`, injectivity of
   `((blockDiffMatrix (hessianW a b c d)).map (eval z)).mulVec` over the field `K` yields a linear
   left inverse `L` with `L * M(z) = 1`, which immediately implies both dominance and
   `CommonRatInvariantRigidFrac` via `O2ResidualInvariantJFamily`.
2. **Reduction to 14 quadratic equations in 12 unknowns**: the 16 linear coordinate covectors are
   eliminated identically, leaving 6 two-variable equations (depending only on `s₁, s₂, s₃, s₄`)
   and 8 `s`-derivative equations (depending only on `e, f, g, h, i, j`).
3. **Face-decoupled triangularization**:
   - Setting `h = i = j = 0` kills `∇_s S` and splits the 12 unknowns into three independent `2 × 2`
     systems, one `3 × 3` system, and three `1 × 1` pivots. Over an infinite field (`CharZero K`),
     nonvanishing of those 7 polynomials in `K[s₁, s₂, s₃, s₄, e, f, g]` covers all of `K⁴` outside
     `SingletonFactor`, the three `PairFactor` planes, the plane `(-c, b, c, 0)`, and the line
     `(d, -d, 0, d)`.
   - Setting `e = f = h = 0` kills `∇_s P` and gives the symmetric 7-piece decoupling, covering
     `(d, -d, 0, d)` and `(-c, b, c, 0)` for `b ≠ c` at explicit constant points.
   - Each of the three `PairFactor` planes collapses by direct triangular elimination at a single
     constant `{0, 1, -1}` point.
   - The remaining one-dimensional `J` cocycle line `(-b, b, b, 0)` (`b ≠ 0`) follows from
     `O2ResidualInvariantJ` by projective scaling.

## Main results

* `O2ResidualCovectorsDirect.dominant_and_rigid`: universal dominance and rigidity outside
  `SingletonFactor a b c d`.
* `O2ResidualCovectorsDirect.dominant_and_rigid_of_chart1`: direct 10-line proof on the open
  locus `a * b * (a + b) * (a + c) ≠ 0`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualCovectorsDirect

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2ResidualWeighted
open IntegrableSystems.CubeType.O2ResidualInvariant
open IntegrableSystems.CubeType.O2ResidualInvariantJ
open IntegrableSystems.CubeType.O2ResidualInvariantJFamily

noncomputable section

variable {K : Type*} [Field K]

/-- The three coefficient planes producing a singleton-difference factor.
Definitionally equal to `O2ResidualCovectorsLocus.SingletonFactor`. -/
def SingletonFactor (a b c d : K) : Prop :=
  (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) ∨ (a + c = 0 ∧ b + d = 0)

/-- Combined dominance of all four ordered Hessian maps and common rational invariant rigidity.
Definitionally equal to `O2ResidualCovectorsFamilyAssembly.DominantRigid`. -/
def DominantRigid (a b c d : K) : Prop :=
  (∀ l, Function.Injective (aeval (hessianW a b c d l) :
    MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 10) K)) ∧
  CommonRatInvariantRigidFrac (L := K) (hessianW a b c d)

/-! ## 1. Projective scaling and left-inverse bridge from kernel triviality -/

private theorem hessianN_mul (μ a b c d : K) (u v w E F H : MvPolynomial (Fin 10) K) :
    hessianN (μ * a) (μ * b) (μ * c) (μ * d) u v w E F H =
      C μ * hessianN a b c d u v w E F H := by
  unfold hessianN
  simp only [map_mul]
  ring

private theorem hessianW_mul_eq_diag (μ a b c d : K) :
    hessianW (μ * a) (μ * b) (μ * c) (μ * d) =
      fun l i ↦ C ((![1, 1, 1, 1, μ, μ, μ] : Fin 7 → K) i) * hessianW a b c d l i := by
  funext l i
  fin_cases l <;> fin_cases i <;> simp [hessianW, hessianN_mul]

/-- Nonzero projective scaling preserves `DominantRigid`. -/
theorem dominantRigid_mul {μ a b c d : K} (hμ : μ ≠ 0) (h : DominantRigid a b c d) :
    DominantRigid (μ * a) (μ * b) (μ * c) (μ * d) := by
  have hsc : ∀ i : Fin 7, (![1, 1, 1, 1, μ, μ, μ] : Fin 7 → K) i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [hμ]
  rw [DominantRigid, hessianW_mul_eq_diag]
  exact ⟨fun l ↦ aeval_injective_of_scale (hessianW a b c d l) _ hsc (h.1 l),
    commonRatInvariantRigidFrac_of_scale (hessianW a b c d) _ hsc h.2⟩

/-- **Kernel-triviality bridge**: if the specialized `30 × 28` block difference matrix at some
point `z : Fin 10 → K` has trivial kernel over `K`, then it admits a left inverse over `K`,
giving both dominance and common rational invariant rigidity. -/
theorem dominantRigid_of_eval_ker_eq_zero [CharZero K] {a b c d : K} (z : Fin 10 → K)
    (hker : ∀ v : Fin 4 × Fin 7 → K,
      ((blockDiffMatrix (hessianW a b c d)).map (eval z)).mulVec v = 0 → v = 0) :
    DominantRigid a b c d := by
  set M := (blockDiffMatrix (hessianW a b c d)).map (eval z)
  have hinj : Function.Injective M.toLin' := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hker v (by simpa [Matrix.toLin'_apply] using hv)
  obtain ⟨g, hg⟩ := M.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let Lmat : Matrix (Fin 4 × Fin 7) (Fin 3 × Fin 10) K := LinearMap.toMatrix' g
  have hinv : Lmat * M = (1 : K) • (1 : Matrix (Fin 4 × Fin 7) (Fin 4 × Fin 7) K) := by
    rw [one_smul]
    have hmul : Lmat * M = LinearMap.toMatrix' (g.comp M.toLin') := by
      simp [Lmat, LinearMap.toMatrix'_comp]
    rw [hmul, hg, LinearMap.toMatrix'_id]
  exact ⟨aeval_injective_of_blockDiffMatrix_leftInverse (hessianW a b c d) z Lmat one_ne_zero hinv,
    commonRatInvariantRigidFrac_of_blockDiffMatrix_leftInverse (hessianW a b c d) z Lmat
      one_ne_zero hinv⟩

/-! ## 2. Exact partial derivatives and reduction to the 14 quadratic equations -/

private theorem eval_pderiv_X (z : Fin 10 → K) (k i : Fin 10) :
    eval z (pderiv k (X i : MvPolynomial (Fin 10) K)) = if k = i then 1 else 0 := by
  by_cases hi : i = k
  · subst hi; simp
  · rw [pderiv_X_of_ne hi]; simp [Ne.symm hi]

private def dN (z : Fin 10 → K) (a b c d : K) (u v w E F H k : Fin 10) : K :=
  let du := (if k = u then (1 : K) else 0) - (if k = w then 1 else 0)
  let dv := (if k = v then (1 : K) else 0) - (if k = w then 1 else 0)
  let dE := (if k = E then (1 : K) else 0) - (if k = H then 1 else 0)
  let dF := (if k = F then (1 : K) else 0) - (if k = H then 1 else 0)
  a * (du * (z E - z H) + (z u - z w) * dE) +
    b * (du * (z F - z H) + (z u - z w) * dF) +
    c * (dv * (z E - z H) + (z v - z w) * dE) +
    d * (dv * (z F - z H) + (z v - z w) * dF)

private theorem eval_pderiv_hessianN (z : Fin 10 → K) (a b c d : K) (u v w E F H k : Fin 10) :
    eval z (pderiv k (hessianN a b c d (X u) (X v) (X w) (X E) (X F) (X H))) =
      dN z a b c d u v w E F H k := by
  simp only [hessianN, map_add, pderiv_mul, pderiv_C, zero_mul, zero_add,
    map_mul, map_sub, eval_C, eval_X, eval_pderiv_X, dN]
  ring

/-- The 14-equation quadratic system obtained by eliminating the 16 linear covector coordinates from
`blockDiffMatrix (hessianW a b c d) *ᵥ v = 0` at `z`. -/
private structure QuadKernel (z : Fin 10 → K) (a b c d : K)
    (p0 q0 r0 p1 q1 su1 p2 r2 su2 q3 r3 su3 : K) : Prop where
  he  : p2 * dN z a b c d 0 1 2 4 5 7 4 = q3 * dN z a b c d 0 1 3 4 6 8 4
  hf  : p1 * dN z a b c d 0 1 2 4 5 7 5 = r3 * dN z a b c d 0 2 3 5 6 9 5
  hg  : q1 * dN z a b c d 0 1 3 4 6 8 6 = r2 * dN z a b c d 0 2 3 5 6 9 6
  hh  : p0 * dN z a b c d 0 1 2 4 5 7 7 = su3 * dN z a b c d 1 2 3 7 8 9 7
  hi  : q0 * dN z a b c d 0 1 3 4 6 8 8 = su2 * dN z a b c d 1 2 3 7 8 9 8
  hj  : r0 * dN z a b c d 0 2 3 5 6 9 9 = su1 * dN z a b c d 1 2 3 7 8 9 9
  hs1_12 : p1 * dN z a b c d 0 1 2 4 5 7 0 + q1 * dN z a b c d 0 1 3 4 6 8 0 =
           p2 * dN z a b c d 0 1 2 4 5 7 0 + r2 * dN z a b c d 0 2 3 5 6 9 0
  hs1_13 : p1 * dN z a b c d 0 1 2 4 5 7 0 + q1 * dN z a b c d 0 1 3 4 6 8 0 =
           q3 * dN z a b c d 0 1 3 4 6 8 0 + r3 * dN z a b c d 0 2 3 5 6 9 0
  hs2_02 : p0 * dN z a b c d 0 1 2 4 5 7 1 + q0 * dN z a b c d 0 1 3 4 6 8 1 =
           p2 * dN z a b c d 0 1 2 4 5 7 1 + su2 * dN z a b c d 1 2 3 7 8 9 1
  hs2_03 : p0 * dN z a b c d 0 1 2 4 5 7 1 + q0 * dN z a b c d 0 1 3 4 6 8 1 =
           q3 * dN z a b c d 0 1 3 4 6 8 1 + su3 * dN z a b c d 1 2 3 7 8 9 1
  hs3_01 : p0 * dN z a b c d 0 1 2 4 5 7 2 + r0 * dN z a b c d 0 2 3 5 6 9 2 =
           p1 * dN z a b c d 0 1 2 4 5 7 2 + su1 * dN z a b c d 1 2 3 7 8 9 2
  hs3_03 : p0 * dN z a b c d 0 1 2 4 5 7 2 + r0 * dN z a b c d 0 2 3 5 6 9 2 =
           r3 * dN z a b c d 0 2 3 5 6 9 2 + su3 * dN z a b c d 1 2 3 7 8 9 2
  hs4_01 : q0 * dN z a b c d 0 1 3 4 6 8 3 + r0 * dN z a b c d 0 2 3 5 6 9 3 =
           q1 * dN z a b c d 0 1 3 4 6 8 3 + su1 * dN z a b c d 1 2 3 7 8 9 3
  hs4_02 : q0 * dN z a b c d 0 1 3 4 6 8 3 + r0 * dN z a b c d 0 2 3 5 6 9 3 =
           r2 * dN z a b c d 0 2 3 5 6 9 3 + su2 * dN z a b c d 1 2 3 7 8 9 3

private theorem eval_blockDiff_eq {a b c d : K} {z : Fin 10 → K} {v : Fin 4 × Fin 7 → K}
    (hv : ((blockDiffMatrix (hessianW a b c d)).map (eval z)).mulVec v = 0)
    (r : Fin 3) (k : Fin 10) :
    (∑ i : Fin 7, eval z (pderiv k (hessianW a b c d r.succ i)) * v (r.succ, i)) =
      ∑ i : Fin 7, eval z (pderiv k (hessianW a b c d 0 i)) * v (0, i) := by
  have h := congrFun hv (r, k)
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ] at h
  have h0 : (∑ i : Fin 7,
      ((blockDiffMatrix (hessianW a b c d)).map (eval z)) (r, k) (0, i) * v (0, i)) =
      -(∑ i : Fin 7, eval z (pderiv k (hessianW a b c d 0 i)) * v (0, i)) := by
    simp [blockDiffMatrix, (Fin.succ_ne_zero r).symm, Finset.sum_neg_distrib]
  have hs : ∀ s : Fin 3,
      (∑ i : Fin 7,
        ((blockDiffMatrix (hessianW a b c d)).map (eval z)) (r, k) (s.succ, i) * v (s.succ, i)) =
      if s = r then ∑ i : Fin 7, eval z (pderiv k (hessianW a b c d r.succ i)) * v (r.succ, i)
      else 0 := fun s ↦ by
    by_cases hsr : s = r
    · subst hsr; simp [blockDiffMatrix]
    · simp [blockDiffMatrix, hsr, (Fin.succ_injective 3).ne hsr, Fin.succ_ne_zero]
  rw [h0] at h
  simp_rw [hs] at h
  rw [Finset.sum_ite_eq' Finset.univ r, ite_eq_left (Finset.mem_univ r)] at h
  linear_combination h

private def quadRow (z : Fin 10 → K) (a b c d : K) (v : Fin 4 × Fin 7 → K) (l : Fin 4)
    (k : Fin 10) : K :=
  ∑ i : Fin 7, eval z (pderiv k (hessianW a b c d l i)) * v (l, i)

private theorem quadRow_eq {a b c d : K} {z : Fin 10 → K} {v : Fin 4 × Fin 7 → K}
    (hv : ((blockDiffMatrix (hessianW a b c d)).map (eval z)).mulVec v = 0)
    (l₁ l₂ : Fin 4) (k : Fin 10) :
    quadRow z a b c d v l₁ k = quadRow z a b c d v l₂ k := by
  have h1 : ∀ l : Fin 4, quadRow z a b c d v l k = quadRow z a b c d v 0 k := fun l ↦ by
    refine Fin.cases rfl (fun r ↦ eval_blockDiff_eq hv r k) l
  rw [h1 l₁, h1 l₂]

private theorem quadRow_0 (z : Fin 10 → K) (a b c d : K) (v : Fin 4 × Fin 7 → K) (k : Fin 10) :
    quadRow z a b c d v 0 k =
      (if k = 0 then v (0, 0) else 0) + (if k = 4 then v (0, 1) else 0) +
      (if k = 5 then v (0, 2) else 0) + (if k = 6 then v (0, 3) else 0) +
      v (0, 4) * dN z a b c d 0 1 2 4 5 7 k +
      v (0, 5) * dN z a b c d 0 1 3 4 6 8 k +
      v (0, 6) * dN z a b c d 0 2 3 5 6 9 k := by
  simp only [quadRow, Fin.sum_univ_seven, hessianW, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, eval_pderiv_X, eval_pderiv_hessianN, ite_mul, one_mul, zero_mul]
  ring

private theorem quadRow_1 (z : Fin 10 → K) (a b c d : K) (v : Fin 4 × Fin 7 → K) (k : Fin 10) :
    quadRow z a b c d v 1 k =
      (if k = 1 then v (1, 0) else 0) + (if k = 4 then v (1, 1) else 0) +
      (if k = 7 then v (1, 2) else 0) + (if k = 8 then v (1, 3) else 0) +
      v (1, 4) * dN z a b c d 0 1 2 4 5 7 k +
      v (1, 5) * dN z a b c d 0 1 3 4 6 8 k +
      v (1, 6) * dN z a b c d 1 2 3 7 8 9 k := by
  simp only [quadRow, Fin.sum_univ_seven, hessianW, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, eval_pderiv_X, eval_pderiv_hessianN, ite_mul, one_mul, zero_mul]
  ring

private theorem quadRow_2 (z : Fin 10 → K) (a b c d : K) (v : Fin 4 × Fin 7 → K) (k : Fin 10) :
    quadRow z a b c d v 2 k =
      (if k = 2 then v (2, 0) else 0) + (if k = 5 then v (2, 1) else 0) +
      (if k = 7 then v (2, 2) else 0) + (if k = 9 then v (2, 3) else 0) +
      v (2, 4) * dN z a b c d 0 1 2 4 5 7 k +
      v (2, 5) * dN z a b c d 0 2 3 5 6 9 k +
      v (2, 6) * dN z a b c d 1 2 3 7 8 9 k := by
  simp only [quadRow, Fin.sum_univ_seven, hessianW, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, eval_pderiv_X, eval_pderiv_hessianN, ite_mul, one_mul, zero_mul]
  ring

private theorem quadRow_3 (z : Fin 10 → K) (a b c d : K) (v : Fin 4 × Fin 7 → K) (k : Fin 10) :
    quadRow z a b c d v 3 k =
      (if k = 3 then v (3, 0) else 0) + (if k = 6 then v (3, 1) else 0) +
      (if k = 8 then v (3, 2) else 0) + (if k = 9 then v (3, 3) else 0) +
      v (3, 4) * dN z a b c d 0 1 3 4 6 8 k +
      v (3, 5) * dN z a b c d 0 2 3 5 6 9 k +
      v (3, 6) * dN z a b c d 1 2 3 7 8 9 k := by
  simp only [quadRow, Fin.sum_univ_seven, hessianW, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, eval_pderiv_X, eval_pderiv_hessianN, ite_mul, one_mul, zero_mul]
  ring

private theorem dN_zero_of_disjoint {z : Fin 10 → K} {a b c d : K} {u v w E F H k : Fin 10}
    (hu : k ≠ u) (hv : k ≠ v) (hw : k ≠ w) (hE : k ≠ E) (hF : k ≠ F) (hH : k ≠ H) :
    dN z a b c d u v w E F H k = 0 := by
  simp [dN, hu, hv, hw, hE, hF, hH]

private theorem quadKernel_of_mulVec_eq_zero {a b c d : K} {z : Fin 10 → K} {v : Fin 4 × Fin 7 → K}
    (hv : ((blockDiffMatrix (hessianW a b c d)).map (eval z)).mulVec v = 0) :
    QuadKernel z a b c d (v (0, 4)) (v (0, 5)) (v (0, 6)) (v (1, 4)) (v (1, 5)) (v (1, 6))
      (v (2, 4)) (v (2, 5)) (v (2, 6)) (v (3, 4)) (v (3, 5)) (v (3, 6)) := by
  have dP_3 : dN z a b c d 0 1 2 4 5 7 3 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dP_6 : dN z a b c d 0 1 2 4 5 7 6 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dP_8 : dN z a b c d 0 1 2 4 5 7 8 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dP_9 : dN z a b c d 0 1 2 4 5 7 9 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dQ_2 : dN z a b c d 0 1 3 4 6 8 2 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dQ_5 : dN z a b c d 0 1 3 4 6 8 5 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dQ_7 : dN z a b c d 0 1 3 4 6 8 7 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dQ_9 : dN z a b c d 0 1 3 4 6 8 9 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dR_1 : dN z a b c d 0 2 3 5 6 9 1 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dR_4 : dN z a b c d 0 2 3 5 6 9 4 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dR_7 : dN z a b c d 0 2 3 5 6 9 7 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dR_8 : dN z a b c d 0 2 3 5 6 9 8 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dS_0 : dN z a b c d 1 2 3 7 8 9 0 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dS_4 : dN z a b c d 1 2 3 7 8 9 4 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dS_5 : dN z a b c d 1 2 3 7 8 9 5 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have dS_6 : dN z a b c d 1 2 3 7 8 9 6 = 0 := dN_zero_of_disjoint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := quadRow_eq hv 2 3 4; simp only [quadRow_2, quadRow_3, dR_4, dS_4] at h; simpa using h
  · have h := quadRow_eq hv 1 3 5; simp only [quadRow_1, quadRow_3, dQ_5, dS_5] at h; simpa using h
  · have h := quadRow_eq hv 1 2 6; simp only [quadRow_1, quadRow_2, dP_6, dS_6] at h; simpa using h
  · have h := quadRow_eq hv 0 3 7; simp only [quadRow_0, quadRow_3, dQ_7, dR_7] at h; simpa using h
  · have h := quadRow_eq hv 0 2 8; simp only [quadRow_0, quadRow_2, dP_8, dR_8] at h; simpa using h
  · have h := quadRow_eq hv 0 1 9; simp only [quadRow_0, quadRow_1, dP_9, dQ_9] at h; simpa using h
  · have h := quadRow_eq hv 1 2 0; simp only [quadRow_1, quadRow_2, dS_0] at h; simpa using h
  · have h := quadRow_eq hv 1 3 0; simp only [quadRow_1, quadRow_3, dS_0] at h; simpa using h
  · have h := quadRow_eq hv 0 2 1; simp only [quadRow_0, quadRow_2, dR_1] at h; simpa using h
  · have h := quadRow_eq hv 0 3 1; simp only [quadRow_0, quadRow_3, dR_1] at h; simpa using h
  · have h := quadRow_eq hv 0 1 2; simp only [quadRow_0, quadRow_1, dQ_2] at h; simpa using h
  · have h := quadRow_eq hv 0 3 2; simp only [quadRow_0, quadRow_3, dQ_2] at h; simpa using h
  · have h := quadRow_eq hv 0 1 3; simp only [quadRow_0, quadRow_1, dP_3] at h; simpa using h
  · have h := quadRow_eq hv 0 2 3; simp only [quadRow_0, quadRow_2, dP_3] at h; simpa using h

/-- **Reduction to the 14 quadratic equations**: if `QuadKernel z a b c d` forces all 12 quadratic
covector entries to vanish, then all 28 entries vanish, yielding `DominantRigid a b c d`. -/
private theorem dominantRigid_of_quadKernel [CharZero K] {a b c d : K} (z : Fin 10 → K)
    (hQ : ∀ p0 q0 r0 p1 q1 su1 p2 r2 su2 q3 r3 su3 : K,
      QuadKernel z a b c d p0 q0 r0 p1 q1 su1 p2 r2 su2 q3 r3 su3 →
      p0 = 0 ∧ q0 = 0 ∧ r0 = 0 ∧ p1 = 0 ∧ q1 = 0 ∧ su1 = 0 ∧
      p2 = 0 ∧ r2 = 0 ∧ su2 = 0 ∧ q3 = 0 ∧ r3 = 0 ∧ su3 = 0) :
    DominantRigid a b c d := by
  refine dominantRigid_of_eval_ker_eq_zero z fun v hv ↦ ?_
  obtain ⟨hp0, hq0, hr0, hp1, hq1, hsu1, hp2, hr2, hsu2, hq3, hr3, hsu3⟩ :=
    hQ _ _ _ _ _ _ _ _ _ _ _ _ (quadKernel_of_mulVec_eq_zero hv)
  have h00 : v (0, 0) = 0 := by
    have h := quadRow_eq hv 0 1 0
    simp only [quadRow_0, quadRow_1, hp0, hq0, hr0, hp1, hq1, hsu1] at h; simpa using h
  have h10 : v (1, 0) = 0 := by
    have h := quadRow_eq hv 1 0 1
    simp only [quadRow_1, quadRow_0, hp0, hq0, hr0, hp1, hq1, hsu1] at h; simpa using h
  have h20 : v (2, 0) = 0 := by
    have h := quadRow_eq hv 2 0 2
    simp only [quadRow_2, quadRow_0, hp0, hq0, hr0, hp2, hr2, hsu2] at h; simpa using h
  have h30 : v (3, 0) = 0 := by
    have h := quadRow_eq hv 3 0 3
    simp only [quadRow_3, quadRow_0, hp0, hq0, hr0, hq3, hr3, hsu3] at h; simpa using h
  have h01 : v (0, 1) = 0 := by
    have h := quadRow_eq hv 0 2 4
    simp only [quadRow_0, quadRow_2, hp0, hq0, hr0, hp2, hr2, hsu2] at h; simpa using h
  have h11 : v (1, 1) = 0 := by
    have h := quadRow_eq hv 1 2 4
    simp only [quadRow_1, quadRow_2, hp1, hq1, hsu1, hp2, hr2, hsu2] at h; simpa using h
  have h02 : v (0, 2) = 0 := by
    have h := quadRow_eq hv 0 1 5
    simp only [quadRow_0, quadRow_1, hp0, hq0, hr0, hp1, hq1, hsu1] at h; simpa using h
  have h21 : v (2, 1) = 0 := by
    have h := quadRow_eq hv 2 1 5
    simp only [quadRow_2, quadRow_1, hp2, hr2, hsu2, hp1, hq1, hsu1] at h; simpa using h
  have h03 : v (0, 3) = 0 := by
    have h := quadRow_eq hv 0 1 6
    simp only [quadRow_0, quadRow_1, hp0, hq0, hr0, hp1, hq1, hsu1] at h; simpa using h
  have h31 : v (3, 1) = 0 := by
    have h := quadRow_eq hv 3 1 6
    simp only [quadRow_3, quadRow_1, hq3, hr3, hsu3, hp1, hq1, hsu1] at h; simpa using h
  have h12 : v (1, 2) = 0 := by
    have h := quadRow_eq hv 1 0 7
    simp only [quadRow_1, quadRow_0, hp1, hq1, hsu1, hp0, hq0, hr0] at h; simpa using h
  have h22 : v (2, 2) = 0 := by
    have h := quadRow_eq hv 2 0 7
    simp only [quadRow_2, quadRow_0, hp2, hr2, hsu2, hp0, hq0, hr0] at h; simpa using h
  have h13 : v (1, 3) = 0 := by
    have h := quadRow_eq hv 1 0 8
    simp only [quadRow_1, quadRow_0, hp1, hq1, hsu1, hp0, hq0, hr0] at h; simpa using h
  have h32 : v (3, 2) = 0 := by
    have h := quadRow_eq hv 3 0 8
    simp only [quadRow_3, quadRow_0, hq3, hr3, hsu3, hp0, hq0, hr0] at h; simpa using h
  have h23 : v (2, 3) = 0 := by
    have h := quadRow_eq hv 2 0 9
    simp only [quadRow_2, quadRow_0, hp2, hr2, hsu2, hp0, hq0, hr0] at h; simpa using h
  have h33 : v (3, 3) = 0 := by
    have h := quadRow_eq hv 3 0 9
    simp only [quadRow_3, quadRow_0, hq3, hr3, hsu3, hp0, hq0, hr0] at h; simpa using h
  funext ⟨l, i⟩
  fin_cases l <;> fin_cases i <;>
    simp [h00, h01, h02, h03, hp0, hq0, hr0, h10, h11, h12, h13, hp1, hq1, hsu1,
      h20, h21, h22, h23, hp2, hr2, hsu2, h30, h31, h32, h33, hq3, hr3, hsu3]

/-! ## 3. Tiny linear-algebra and infinite-field nonvanishing helpers -/

private theorem solve2x2 {a11 a12 a21 a22 x y : K}
    (h1 : x * a11 = y * a12) (h2 : x * a21 = y * a22)
    (hdet : a11 * a22 - a12 * a21 ≠ 0) : x = 0 ∧ y = 0 := by
  have hx : (a11 * a22 - a12 * a21) * x = 0 := by linear_combination a22 * h1 - a12 * h2
  have hy : (a11 * a22 - a12 * a21) * y = 0 := by linear_combination a21 * h1 - a11 * h2
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

private theorem solve3x3 {b1 b2 c1 c3 d2 d3 x y z : K}
    (h1 : x * b1 + y * b2 = 0) (h2 : x * c1 + z * c3 = 0) (h3 : y * d2 + z * d3 = 0)
    (hdet : -b1 * c3 * d2 - c1 * b2 * d3 ≠ 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : (-b1 * c3 * d2 - c1 * b2 * d3) * x = 0 := by
    linear_combination -c3 * d2 * h1 - b2 * d3 * h2 + b2 * c3 * h3
  have hy : (-b1 * c3 * d2 - c1 * b2 * d3) * y = 0 := by
    linear_combination -c1 * d3 * h1 + b1 * d3 * h2 - b1 * c3 * h3
  have hz : (-b1 * c3 * d2 - c1 * b2 * d3) * z = 0 := by
    linear_combination c1 * d2 * h1 - b1 * d2 * h2 - c1 * b2 * h3
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet,
    (mul_eq_zero.mp hy).resolve_left hdet,
    (mul_eq_zero.mp hz).resolve_left hdet⟩

private theorem exists_eval_seven_ne_zero [CharZero K]
    (P1 P2 P3 P4 P5 P6 P7 : MvPolynomial (Fin 7) K)
    (h1 : ∃ y, eval y P1 ≠ 0) (h2 : ∃ y, eval y P2 ≠ 0) (h3 : ∃ y, eval y P3 ≠ 0)
    (h4 : ∃ y, eval y P4 ≠ 0) (h5 : ∃ y, eval y P5 ≠ 0) (h6 : ∃ y, eval y P6 ≠ 0)
    (h7 : ∃ y, eval y P7 ≠ 0) :
    ∃ y : Fin 7 → K,
      eval y P1 ≠ 0 ∧ eval y P2 ≠ 0 ∧ eval y P3 ≠ 0 ∧ eval y P4 ≠ 0 ∧
      eval y P5 ≠ 0 ∧ eval y P6 ≠ 0 ∧ eval y P7 ≠ 0 := by
  have ne0 : ∀ {P : MvPolynomial (Fin 7) K}, (∃ y, eval y P ≠ 0) → P ≠ 0 := by
    rintro P ⟨y, hy⟩ rfl; exact hy (map_zero _)
  have hprod : P1 * P2 * P3 * P4 * P5 * P6 * P7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (ne0 h1) (ne0 h2)) (ne0 h3)) (ne0 h4)) (ne0 h5)) (ne0 h6)) (ne0 h7)
  have hex : ∃ y : Fin 7 → K, eval y (P1 * P2 * P3 * P4 * P5 * P6 * P7) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod (MvPolynomial.funext fun y ↦ by rw [hall y, map_zero])
  obtain ⟨y, hy⟩ := hex
  simp only [map_mul] at hy
  exact ⟨y, left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul hy))))),
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul hy))))),
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul hy)))),
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))),
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)),
    right_ne_zero_of_mul (left_ne_zero_of_mul hy),
    right_ne_zero_of_mul hy⟩

/-! ## 4. Face S decoupled solver (`h = i = j = 0`) -/

private def faceSPoint (y : Fin 7 → K) : Fin 10 → K :=
  ![y 0, y 1, y 2, y 3, y 4, y 5, y 6, 0, 0, 0]

private theorem dominantRigid_of_faceS_point [CharZero K] {a b c d : K} (y : Fin 7 → K)
    (h23 : dN (faceSPoint y) a b c d 0 1 2 4 5 7 4 * dN (faceSPoint y) a b c d 0 1 3 4 6 8 1 -
           dN (faceSPoint y) a b c d 0 1 3 4 6 8 4 * dN (faceSPoint y) a b c d 0 1 2 4 5 7 1 ≠ 0)
    (h13 : dN (faceSPoint y) a b c d 0 1 2 4 5 7 5 * dN (faceSPoint y) a b c d 0 2 3 5 6 9 2 -
           dN (faceSPoint y) a b c d 0 2 3 5 6 9 5 * dN (faceSPoint y) a b c d 0 1 2 4 5 7 2 ≠ 0)
    (h12 : dN (faceSPoint y) a b c d 0 1 3 4 6 8 6 * dN (faceSPoint y) a b c d 0 2 3 5 6 9 3 -
           dN (faceSPoint y) a b c d 0 2 3 5 6 9 6 * dN (faceSPoint y) a b c d 0 1 3 4 6 8 3 ≠ 0)
    (h0  : -dN (faceSPoint y) a b c d 0 1 2 4 5 7 1 * dN (faceSPoint y) a b c d 0 2 3 5 6 9 2 *
             dN (faceSPoint y) a b c d 0 1 3 4 6 8 3 -
           dN (faceSPoint y) a b c d 0 1 2 4 5 7 2 * dN (faceSPoint y) a b c d 0 1 3 4 6 8 1 *
             dN (faceSPoint y) a b c d 0 2 3 5 6 9 3 ≠ 0)
    (hsu3 : dN (faceSPoint y) a b c d 1 2 3 7 8 9 7 ≠ 0)
    (hsu2 : dN (faceSPoint y) a b c d 1 2 3 7 8 9 8 ≠ 0)
    (hsu1 : dN (faceSPoint y) a b c d 1 2 3 7 8 9 9 ≠ 0) :
    DominantRigid a b c d := by
  refine dominantRigid_of_quadKernel (faceSPoint y)
    fun p0 q0 r0 p1 q1 su1 p2 r2 su2 q3 r3 su3 hq ↦ ?_
  have dS1 : dN (faceSPoint y) a b c d 1 2 3 7 8 9 1 = 0 := by simp [dN, faceSPoint]
  have dS2 : dN (faceSPoint y) a b c d 1 2 3 7 8 9 2 = 0 := by simp [dN, faceSPoint]
  have dS3 : dN (faceSPoint y) a b c d 1 2 3 7 8 9 3 = 0 := by simp [dN, faceSPoint]
  have hs2_23 : p2 * dN (faceSPoint y) a b c d 0 1 2 4 5 7 1 =
      q3 * dN (faceSPoint y) a b c d 0 1 3 4 6 8 1 := by
    have := hq.hs2_02.symm.trans hq.hs2_03; simpa [dS1] using this
  have hs3_13 : p1 * dN (faceSPoint y) a b c d 0 1 2 4 5 7 2 =
      r3 * dN (faceSPoint y) a b c d 0 2 3 5 6 9 2 := by
    have := hq.hs3_01.symm.trans hq.hs3_03; simpa [dS2] using this
  have hs4_12 : q1 * dN (faceSPoint y) a b c d 0 1 3 4 6 8 3 =
      r2 * dN (faceSPoint y) a b c d 0 2 3 5 6 9 3 := by
    have := hq.hs4_01.symm.trans hq.hs4_02; simpa [dS3] using this
  obtain ⟨hp2, hq3⟩ := solve2x2 hq.he hs2_23 h23
  obtain ⟨hp1, hr3⟩ := solve2x2 hq.hf hs3_13 h13
  obtain ⟨hq1, hr2⟩ := solve2x2 hq.hg hs4_12 h12
  have h0_s2 : p0 * dN (faceSPoint y) a b c d 0 1 2 4 5 7 1 +
      q0 * dN (faceSPoint y) a b c d 0 1 3 4 6 8 1 = 0 := by
    simpa [hp2, dS1] using hq.hs2_02
  have h0_s3 : p0 * dN (faceSPoint y) a b c d 0 1 2 4 5 7 2 +
      r0 * dN (faceSPoint y) a b c d 0 2 3 5 6 9 2 = 0 := by
    simpa [hp1, dS2] using hq.hs3_01
  have h0_s4 : q0 * dN (faceSPoint y) a b c d 0 1 3 4 6 8 3 +
      r0 * dN (faceSPoint y) a b c d 0 2 3 5 6 9 3 = 0 := by
    simpa [hq1, dS3] using hq.hs4_01
  obtain ⟨hp0, hq0, hr0⟩ := solve3x3 h0_s2 h0_s3 h0_s4 h0
  have hsu3_0 : su3 = 0 := (mul_eq_zero.mp (by simpa [hp0] using hq.hh.symm)).resolve_right hsu3
  have hsu2_0 : su2 = 0 := (mul_eq_zero.mp (by simpa [hq0] using hq.hi.symm)).resolve_right hsu2
  have hsu1_0 : su1 = 0 := (mul_eq_zero.mp (by simpa [hr0] using hq.hj.symm)).resolve_right hsu1
  exact ⟨hp0, hq0, hr0, hp1, hq1, hsu1_0, hp2, hr2, hsu2_0, hq3, hr3, hsu3_0⟩

/-- Explicit polynomial formulas for the 7 Face S determinants over `MvPolynomial (Fin 7) K`
in variables `(s₁, s₂, s₃, s₄, e, f, g)`. -/
private def dPeS (a c : K) : MvPolynomial (Fin 7) K := C a * (X 0 - X 2) + C c * (X 1 - X 2)
private def dQeS (a c : K) : MvPolynomial (Fin 7) K := C a * (X 0 - X 3) + C c * (X 1 - X 3)
private def dPfS (b d : K) : MvPolynomial (Fin 7) K := C b * (X 0 - X 2) + C d * (X 1 - X 2)
private def dRfS (a c : K) : MvPolynomial (Fin 7) K := C a * (X 0 - X 3) + C c * (X 2 - X 3)
private def dQgS (b d : K) : MvPolynomial (Fin 7) K := C b * (X 0 - X 3) + C d * (X 1 - X 3)
private def dRgS (b d : K) : MvPolynomial (Fin 7) K := C b * (X 0 - X 3) + C d * (X 2 - X 3)
private def dPs2S (c d : K) : MvPolynomial (Fin 7) K := C c * X 4 + C d * X 5
private def dQs2S (c d : K) : MvPolynomial (Fin 7) K := C c * X 4 + C d * X 6
private def dPs3S (a b c d : K) : MvPolynomial (Fin 7) K := -(C a + C c) * X 4 - (C b + C d) * X 5
private def dRs3S (c d : K) : MvPolynomial (Fin 7) K := C c * X 5 + C d * X 6
private def dQs4S (a b c d : K) : MvPolynomial (Fin 7) K := -(C a + C c) * X 4 - (C b + C d) * X 6
private def dRs4S (a b c d : K) : MvPolynomial (Fin 7) K := -(C a + C c) * X 5 - (C b + C d) * X 6
private def dShS (a c : K) : MvPolynomial (Fin 7) K := C a * (X 1 - X 3) + C c * (X 2 - X 3)
private def dSiS (b d : K) : MvPolynomial (Fin 7) K := C b * (X 1 - X 3) + C d * (X 2 - X 3)
private def dSjS (a b c d : K) : MvPolynomial (Fin 7) K :=
  -(C a + C b) * (X 1 - X 3) - (C c + C d) * (X 2 - X 3)

private theorem eval_dN_faceS (y : Fin 7 → K) (a b c d : K) :
    dN (faceSPoint y) a b c d 0 1 2 4 5 7 4 = eval y (dPeS a c) ∧
    dN (faceSPoint y) a b c d 0 1 3 4 6 8 4 = eval y (dQeS a c) ∧
    dN (faceSPoint y) a b c d 0 1 2 4 5 7 5 = eval y (dPfS b d) ∧
    dN (faceSPoint y) a b c d 0 2 3 5 6 9 5 = eval y (dRfS a c) ∧
    dN (faceSPoint y) a b c d 0 1 3 4 6 8 6 = eval y (dQgS b d) ∧
    dN (faceSPoint y) a b c d 0 2 3 5 6 9 6 = eval y (dRgS b d) ∧
    dN (faceSPoint y) a b c d 0 1 2 4 5 7 1 = eval y (dPs2S c d) ∧
    dN (faceSPoint y) a b c d 0 1 3 4 6 8 1 = eval y (dQs2S c d) ∧
    dN (faceSPoint y) a b c d 0 1 2 4 5 7 2 = eval y (dPs3S a b c d) ∧
    dN (faceSPoint y) a b c d 0 2 3 5 6 9 2 = eval y (dRs3S c d) ∧
    dN (faceSPoint y) a b c d 0 1 3 4 6 8 3 = eval y (dQs4S a b c d) ∧
    dN (faceSPoint y) a b c d 0 2 3 5 6 9 3 = eval y (dRs4S a b c d) ∧
    dN (faceSPoint y) a b c d 1 2 3 7 8 9 7 = eval y (dShS a c) ∧
    dN (faceSPoint y) a b c d 1 2 3 7 8 9 8 = eval y (dSiS b d) ∧
    dN (faceSPoint y) a b c d 1 2 3 7 8 9 9 = eval y (dSjS a b c d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [dN, faceSPoint, dPeS, dQeS, dPfS, dRfS, dQgS, dRgS, dPs2S, dQs2S,
        dPs3S, dRs3S, dQs4S, dRs4S, dShS, dSiS, dSjS, map_add, map_sub, map_mul, map_neg,
        eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      ring

private theorem eval_P1_eq (a c d : K) (y : Fin 7 → K) :
    eval y (dPeS a c * dQs2S c d - dQeS a c * dPs2S c d) =
      (a * (y 0 - y 2) + c * (y 1 - y 2)) * (c * y 4 + d * y 6) -
      (a * (y 0 - y 3) + c * (y 1 - y 3)) * (c * y 4 + d * y 5) := by
  simp only [dPeS, dQs2S, dQeS, dPs2S, map_add, map_sub, map_mul, eval_C, eval_X]

private theorem eval_P2_eq (a b c d : K) (y : Fin 7 → K) :
    eval y (dPfS b d * dRs3S c d - dRfS a c * dPs3S a b c d) =
      (b * (y 0 - y 2) + d * (y 1 - y 2)) * (c * y 5 + d * y 6) -
      (a * (y 0 - y 3) + c * (y 2 - y 3)) * (-(a + c) * y 4 - (b + d) * y 5) := by
  simp only [dPfS, dRs3S, dRfS, dPs3S, map_add, map_sub, map_mul, map_neg, eval_C, eval_X]

private theorem eval_P3_eq (a b c d : K) (y : Fin 7 → K) :
    eval y (dQgS b d * dRs4S a b c d - dRgS b d * dQs4S a b c d) =
      (b * (y 0 - y 3) + d * (y 1 - y 3)) * (-(a + c) * y 5 - (b + d) * y 6) -
      (b * (y 0 - y 3) + d * (y 2 - y 3)) * (-(a + c) * y 4 - (b + d) * y 6) := by
  simp only [dQgS, dRs4S, dRgS, dQs4S, map_add, map_sub, map_mul, map_neg, eval_C, eval_X]

private theorem eval_P4_eq (a b c d : K) (y : Fin 7 → K) :
    eval y (-dPs2S c d * dRs3S c d * dQs4S a b c d - dPs3S a b c d * dQs2S c d * dRs4S a b c d) =
      -(c * y 4 + d * y 5) * (c * y 5 + d * y 6) * (-(a + c) * y 4 - (b + d) * y 6) -
      (-(a + c) * y 4 - (b + d) * y 5) * (c * y 4 + d * y 6) * (-(a + c) * y 5 - (b + d) * y 6) := by
  simp only [dPs2S, dRs3S, dQs4S, dPs3S, dQs2S, dRs4S, map_add, map_sub, map_mul, map_neg,
    eval_C, eval_X]

private theorem exists_eval_P4_ne_zero [CharZero K] {a b c d : K}
    (hn : ¬ SingletonFactor a b c d)
    (hp1 : ¬ (a = 0 ∧ c = 0))
    (hA : ¬ (a + c = 0 ∧ d = 0))
    (hB : ¬ (a = d ∧ b = -d ∧ c = 0)) :
    ∃ y : Fin 7 → K,
      eval y (-dPs2S c d * dRs3S c d * dQs4S a b c d -
        dPs3S a b c d * dQs2S c d * dRs4S a b c d) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hv1 : -c * (a + b) * (a + c) = 0 := by
    have h := hall ![0, 0, 0, 0, 1, 1, 0]
    rw [eval_P4_eq] at h
    simp only [Matrix.cons_val] at h
    linear_combination h
  have hv2 : c * (a - b) * (a + c) = 0 := by
    have h := hall ![0, 0, 0, 0, 1, -1, 0]
    rw [eval_P4_eq] at h
    simp only [Matrix.cons_val] at h
    linear_combination h
  have hv3 : -d * (a + b) * (b + d) = 0 := by
    have h := hall ![0, 0, 0, 0, 0, 1, 1]
    rw [eval_P4_eq] at h
    simp only [Matrix.cons_val] at h
    linear_combination h
  have hv4 : d * (a - b) * (b + d) = 0 := by
    have h := hall ![0, 0, 0, 0, 0, 1, -1]
    rw [eval_P4_eq] at h
    simp only [Matrix.cons_val] at h
    linear_combination h
  have hc_ac : c * (a + c) = 0 := by
    have ha' : (2 : K) * a * (c * (a + c)) = 0 := by linear_combination hv2 - hv1
    have hb' : (2 : K) * b * (c * (a + c)) = 0 := by linear_combination -hv1 - hv2
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb ↦ hn (Or.inl ⟨ha, hb⟩)
      exact (mul_eq_zero.mp hb').resolve_left (mul_ne_zero (by norm_num) hb)
    · exact (mul_eq_zero.mp ha').resolve_left (mul_ne_zero (by norm_num) ha)
  have hd_bd : d * (b + d) = 0 := by
    have ha' : (2 : K) * a * (d * (b + d)) = 0 := by linear_combination hv4 - hv3
    have hb' : (2 : K) * b * (d * (b + d)) = 0 := by linear_combination -hv3 - hv4
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb ↦ hn (Or.inl ⟨ha, hb⟩)
      exact (mul_eq_zero.mp hb').resolve_left (mul_ne_zero (by norm_num) hb)
    · exact (mul_eq_zero.mp ha').resolve_left (mul_ne_zero (by norm_num) ha)
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hc_ac with hc | hac
    · exact hc
    · rcases mul_eq_zero.mp hd_bd with hd | hbd
      · exact absurd ⟨hac, hd⟩ hA
      · exact absurd (Or.inr (Or.inr ⟨hac, hbd⟩)) hn
  have hbd0 : b + d = 0 := by
    rcases mul_eq_zero.mp hd_bd with hd | hbd
    · exact absurd (Or.inr (Or.inl ⟨hc0, hd⟩)) hn
    · exact hbd
  have hbd_eq : b = -d := by linear_combination hbd0
  have hv5 : -a * d * (a - d) = 0 := by
    have h := hall ![0, 0, 0, 0, 1, 1, 1]
    rw [eval_P4_eq] at h
    simp only [Matrix.cons_val, hc0, hbd_eq] at h
    linear_combination h
  have ha0 : a ≠ 0 := fun ha ↦ hp1 ⟨ha, hc0⟩
  have hd0 : d ≠ 0 := fun hd ↦ hn (Or.inr (Or.inl ⟨hc0, hd⟩))
  have had : a = d := sub_eq_zero.mp
    ((mul_eq_zero.mp hv5).resolve_left (mul_ne_zero (neg_ne_zero.mpr ha0) hd0))
  exact hB ⟨had, hbd_eq, hc0⟩

/-- **Generic Face S theorem**: covers every `(a, b, c, d)` outside `SingletonFactor`, the three
`PairFactor` planes, `Locus A` (`a + c = 0 ∧ d = 0`), and `Locus B` (`a = d ∧ b = -d ∧ c = 0`). -/
private theorem dominantRigid_faceS_generic [CharZero K] {a b c d : K}
    (hn : ¬ SingletonFactor a b c d)
    (hp1 : ¬ (a = 0 ∧ c = 0))
    (hp2 : ¬ (b = 0 ∧ d = 0))
    (hp3 : ¬ (a + b = 0 ∧ c + d = 0))
    (hA : ¬ (a + c = 0 ∧ d = 0))
    (hB : ¬ (a = d ∧ b = -d ∧ c = 0)) :
    DominantRigid a b c d := by
  let P1 := dPeS a c * dQs2S c d - dQeS a c * dPs2S c d
  let P2 := dPfS b d * dRs3S c d - dRfS a c * dPs3S a b c d
  let P3 := dQgS b d * dRs4S a b c d - dRgS b d * dQs4S a b c d
  let P4 := -dPs2S c d * dRs3S c d * dQs4S a b c d - dPs3S a b c d * dQs2S c d * dRs4S a b c d
  let P5 := dShS a c
  let P6 := dSiS b d
  let P7 := dSjS a b c d
  have h1 : ∃ y, eval y P1 ≠ 0 := by
    by_cases hd : d = 0
    · refine ⟨![0, 0, 0, 1, 1, 0, 0], ?_⟩
      change eval ![0, 0, 0, 1, 1, 0, 0] (dPeS a c * dQs2S c d - dQeS a c * dPs2S c d) ≠ 0
      rw [eval_P1_eq]
      have hval : (a * ((![0, 0, 0, 1, 1, 0, 0] : Fin 7 → K) 0 - ![0, 0, 0, 1, 1, 0, 0] 2) +
          c * (![0, 0, 0, 1, 1, 0, 0] 1 - ![0, 0, 0, 1, 1, 0, 0] 2)) *
          (c * ![0, 0, 0, 1, 1, 0, 0] 4 + d * ![0, 0, 0, 1, 1, 0, 0] 6) -
          (a * (![0, 0, 0, 1, 1, 0, 0] 0 - ![0, 0, 0, 1, 1, 0, 0] 3) +
          c * (![0, 0, 0, 1, 1, 0, 0] 1 - ![0, 0, 0, 1, 1, 0, 0] 3)) *
          (c * ![0, 0, 0, 1, 1, 0, 0] 4 + d * ![0, 0, 0, 1, 1, 0, 0] 5) = c * (a + c) := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hval]
      exact mul_ne_zero (fun hc ↦ hn (Or.inr (Or.inl ⟨hc, hd⟩))) (fun hac ↦ hA ⟨hac, hd⟩)
    · by_cases ha : a = 0
      · have hc : c ≠ 0 := fun hc ↦ hp1 ⟨ha, hc⟩
        refine ⟨![0, 1, 0, 0, 0, 0, 1], ?_⟩
        change eval ![0, 1, 0, 0, 0, 0, 1] (dPeS a c * dQs2S c d - dQeS a c * dPs2S c d) ≠ 0
        rw [eval_P1_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hcd : c * d ≠ 0 := mul_ne_zero hc hd
        convert hcd using 1; ring
      · refine ⟨![1, 0, 0, 0, 0, 0, 1], ?_⟩
        change eval ![1, 0, 0, 0, 0, 0, 1] (dPeS a c * dQs2S c d - dQeS a c * dPs2S c d) ≠ 0
        rw [eval_P1_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have had : a * d ≠ 0 := mul_ne_zero ha hd
        convert had using 1; ring
  have h2 : ∃ y, eval y P2 ≠ 0 := by
    by_cases hd : d = 0
    · have hac : a + c ≠ 0 := fun hac ↦ hA ⟨hac, hd⟩
      refine ⟨![0, 0, 0, 1, 1, 0, 0], ?_⟩
      change eval ![0, 0, 0, 1, 1, 0, 0] (dPfS b d * dRs3S c d - dRfS a c * dPs3S a b c d) ≠ 0
      rw [eval_P2_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsq : -(a + c) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hac)
      convert hsq using 1; ring
    · refine ⟨![0, 1, 0, 0, 0, 0, 1], ?_⟩
      change eval ![0, 1, 0, 0, 0, 0, 1] (dPfS b d * dRs3S c d - dRfS a c * dPs3S a b c d) ≠ 0
      rw [eval_P2_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsq : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
      convert hsq using 1; ring
  have h3 : ∃ y, eval y P3 ≠ 0 := by
    by_cases hbd : b + d = 0
    · have hac : a + c ≠ 0 := fun hac ↦ hn (Or.inr (Or.inr ⟨hac, hbd⟩))
      by_cases hb : b = 0
      · have hd : d ≠ 0 := fun hd ↦ hp2 ⟨hb, hd⟩
        refine ⟨![0, 0, 1, 0, 1, 0, 0], ?_⟩
        change eval ![0, 0, 1, 0, 1, 0, 0] (dQgS b d * dRs4S a b c d - dRgS b d * dQs4S a b c d) ≠ 0
        rw [eval_P3_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hne : d * (a + c) ≠ 0 := mul_ne_zero hd hac
        convert hne using 1; ring
      · refine ⟨![1, 0, 0, 0, 1, 0, 0], ?_⟩
        change eval ![1, 0, 0, 0, 1, 0, 0] (dQgS b d * dRs4S a b c d - dRgS b d * dQs4S a b c d) ≠ 0
        rw [eval_P3_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hne : b * (a + c) ≠ 0 := mul_ne_zero hb hac
        convert hne using 1; ring
    · by_cases hac : a + c = 0
      · have hd : d ≠ 0 := fun hd ↦ hA ⟨hac, hd⟩
        refine ⟨![0, 0, 1, 0, 0, 0, 1], ?_⟩
        change eval ![0, 0, 1, 0, 0, 0, 1] (dQgS b d * dRs4S a b c d - dRgS b d * dQs4S a b c d) ≠ 0
        rw [eval_P3_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hne : d * (b + d) ≠ 0 := mul_ne_zero hd hbd
        convert hne using 1; ring
      · refine ⟨![0, 0, 0, 1, 0, 1, 0], ?_⟩
        change eval ![0, 0, 0, 1, 0, 1, 0] (dQgS b d * dRs4S a b c d - dRgS b d * dQs4S a b c d) ≠ 0
        rw [eval_P3_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hne : (a + c) * (b + d) ≠ 0 := mul_ne_zero hac hbd
        convert hne using 1; ring
  have h4 : ∃ y, eval y P4 ≠ 0 := exists_eval_P4_ne_zero hn hp1 hA hB
  have h5 : ∃ y, eval y P5 ≠ 0 := by
    by_cases ha : a = 0
    · refine ⟨![0, 0, 1, 0, 0, 0, 0], ?_⟩
      simpa [P5, dShS] using fun hc ↦ hp1 ⟨ha, hc⟩
    · refine ⟨![0, 1, 0, 0, 0, 0, 0], ?_⟩
      simpa [P5, dShS] using ha
  have h6 : ∃ y, eval y P6 ≠ 0 := by
    by_cases hb : b = 0
    · refine ⟨![0, 0, 1, 0, 0, 0, 0], ?_⟩
      simpa [P6, dSiS] using fun hd ↦ hp2 ⟨hb, hd⟩
    · refine ⟨![0, 1, 0, 0, 0, 0, 0], ?_⟩
      simpa [P6, dSiS] using hb
  have h7 : ∃ y, eval y P7 ≠ 0 := by
    by_cases hab : a + b = 0
    · refine ⟨![0, 0, 1, 0, 0, 0, 0], ?_⟩
      have hval : eval ![0, 0, 1, 0, 0, 0, 0] P7 = -(c + d) := by simp [P7, dSjS]
      rw [hval]; exact neg_ne_zero.mpr (fun hcd ↦ hp3 ⟨hab, hcd⟩)
    · refine ⟨![0, 1, 0, 0, 0, 0, 0], ?_⟩
      have hval : eval ![0, 1, 0, 0, 0, 0, 0] P7 = -(a + b) := by simp [P7, dSjS]
      rw [hval]; exact neg_ne_zero.mpr hab
  obtain ⟨y, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩ :=
    exists_eval_seven_ne_zero P1 P2 P3 P4 P5 P6 P7 h1 h2 h3 h4 h5 h6 h7
  obtain ⟨ePe, eQe, ePf, eRf, eQg, eRg, ePs2, eQs2, ePs3, eRs3, eQs4, eRs4, eSh, eSi, eSj⟩ :=
    eval_dN_faceS y a b c d
  refine dominantRigid_of_faceS_point y ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ePe, eQs2, eQe, ePs2]; simpa [P1] using hy1
  · rw [ePf, eRs3, eRf, ePs3]; simpa [P2] using hy2
  · rw [eQg, eRs4, eRg, eQs4]; simpa [P3] using hy3
  · rw [ePs2, eRs3, eQs4, ePs3, eQs2, eRs4]; simpa [P4] using hy4
  · rw [eSh]; exact hy5
  · rw [eSi]; exact hy6
  · rw [eSj]; exact hy7

/-! ## 5. Face P decoupled solver (`e = f = h = 0`) for Locus A (`b ≠ c`) and Locus B -/

private def facePPoint (y : Fin 7 → K) : Fin 10 → K :=
  ![y 0, y 1, y 2, y 3, 0, 0, y 4, 0, y 5, y 6]

private theorem dominantRigid_of_faceP_point [CharZero K] {a b c d : K} (y : Fin 7 → K)
    (h12 : dN (facePPoint y) a b c d 0 1 3 4 6 8 6 * dN (facePPoint y) a b c d 0 2 3 5 6 9 0 -
           dN (facePPoint y) a b c d 0 2 3 5 6 9 6 * dN (facePPoint y) a b c d 0 1 3 4 6 8 0 ≠ 0)
    (h02 : dN (facePPoint y) a b c d 0 1 3 4 6 8 8 * dN (facePPoint y) a b c d 1 2 3 7 8 9 1 -
           dN (facePPoint y) a b c d 1 2 3 7 8 9 8 * dN (facePPoint y) a b c d 0 1 3 4 6 8 1 ≠ 0)
    (h01 : dN (facePPoint y) a b c d 0 2 3 5 6 9 9 * dN (facePPoint y) a b c d 1 2 3 7 8 9 2 -
           dN (facePPoint y) a b c d 1 2 3 7 8 9 9 * dN (facePPoint y) a b c d 0 2 3 5 6 9 2 ≠ 0)
    (h3  : -dN (facePPoint y) a b c d 0 1 3 4 6 8 0 * dN (facePPoint y) a b c d 1 2 3 7 8 9 1 *
             dN (facePPoint y) a b c d 0 2 3 5 6 9 2 -
           dN (facePPoint y) a b c d 0 2 3 5 6 9 0 * dN (facePPoint y) a b c d 0 1 3 4 6 8 1 *
             dN (facePPoint y) a b c d 1 2 3 7 8 9 2 ≠ 0)
    (hp2 : dN (facePPoint y) a b c d 0 1 2 4 5 7 4 ≠ 0)
    (hp1 : dN (facePPoint y) a b c d 0 1 2 4 5 7 5 ≠ 0)
    (hp0 : dN (facePPoint y) a b c d 0 1 2 4 5 7 7 ≠ 0) :
    DominantRigid a b c d := by
  refine dominantRigid_of_quadKernel (facePPoint y)
    fun p0 q0 r0 p1 q1 su1 p2 r2 su2 q3 r3 su3 hq ↦ ?_
  have dP0 : dN (facePPoint y) a b c d 0 1 2 4 5 7 0 = 0 := by simp [dN, facePPoint]
  have dP1 : dN (facePPoint y) a b c d 0 1 2 4 5 7 1 = 0 := by simp [dN, facePPoint]
  have dP2 : dN (facePPoint y) a b c d 0 1 2 4 5 7 2 = 0 := by simp [dN, facePPoint]
  have hs1_12 : q1 * dN (facePPoint y) a b c d 0 1 3 4 6 8 0 =
      r2 * dN (facePPoint y) a b c d 0 2 3 5 6 9 0 := by simpa [dP0] using hq.hs1_12
  have hs2_02 : q0 * dN (facePPoint y) a b c d 0 1 3 4 6 8 1 =
      su2 * dN (facePPoint y) a b c d 1 2 3 7 8 9 1 := by simpa [dP1] using hq.hs2_02
  have hs3_01 : r0 * dN (facePPoint y) a b c d 0 2 3 5 6 9 2 =
      su1 * dN (facePPoint y) a b c d 1 2 3 7 8 9 2 := by simpa [dP2] using hq.hs3_01
  obtain ⟨hq1, hr2⟩ := solve2x2 hq.hg hs1_12 h12
  obtain ⟨hq0, hsu2⟩ := solve2x2 hq.hi hs2_02 h02
  obtain ⟨hr0, hsu1⟩ := solve2x2 hq.hj hs3_01 h01
  have h3_s1 : q3 * dN (facePPoint y) a b c d 0 1 3 4 6 8 0 +
      r3 * dN (facePPoint y) a b c d 0 2 3 5 6 9 0 = 0 := by
    simpa [hq1, dP0] using hq.hs1_13.symm
  have h3_s2 : q3 * dN (facePPoint y) a b c d 0 1 3 4 6 8 1 +
      su3 * dN (facePPoint y) a b c d 1 2 3 7 8 9 1 = 0 := by
    simpa [hq0, dP1] using hq.hs2_03.symm
  have h3_s3 : r3 * dN (facePPoint y) a b c d 0 2 3 5 6 9 2 +
      su3 * dN (facePPoint y) a b c d 1 2 3 7 8 9 2 = 0 := by
    simpa [hr0, dP2] using hq.hs3_03.symm
  have h3_re : -dN (facePPoint y) a b c d 0 1 3 4 6 8 0 * dN (facePPoint y) a b c d 1 2 3 7 8 9 1 *
        dN (facePPoint y) a b c d 0 2 3 5 6 9 2 -
      dN (facePPoint y) a b c d 0 1 3 4 6 8 1 * dN (facePPoint y) a b c d 0 2 3 5 6 9 0 *
        dN (facePPoint y) a b c d 1 2 3 7 8 9 2 ≠ 0 := by
    convert h3 using 1; ring
  -- Order `(q3, r3, su3)`: `h3_s1` is `(q3, r3)`, `h3_s2` is `(q3, su3)`, `h3_s3` is `(r3, su3)`.
  obtain ⟨hq3, hr3, hsu3⟩ := solve3x3 h3_s1 h3_s2 h3_s3 h3_re
  have hp2_0 : p2 = 0 := (mul_eq_zero.mp (by simpa [hq3] using hq.he)).resolve_right hp2
  have hp1_0 : p1 = 0 := (mul_eq_zero.mp (by simpa [hr3] using hq.hf)).resolve_right hp1
  have hp0_0 : p0 = 0 := (mul_eq_zero.mp (by simpa [hsu3] using hq.hh)).resolve_right hp0
  exact ⟨hp0_0, hq0, hr0, hp1_0, hq1, hsu1, hp2_0, hr2, hsu2, hq3, hr3, hsu3⟩

private theorem dominantRigid_locusB [CharZero K] {d : K} (hd : d ≠ 0) :
    DominantRigid d (-d) 0 d := by
  refine dominantRigid_of_faceP_point ![1, 0, -1, 0, 1, 0, -1] ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have h : -d ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hd); convert h using 1; ring
  · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have h : d ^ 2 ≠ 0 := pow_ne_zero 2 hd; convert h using 1; ring
  · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have h : -d ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hd); convert h using 1; ring
  · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have h : d ^ 3 ≠ 0 := pow_ne_zero 3 hd; convert h using 1; ring
  · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have h : 2 * d ≠ 0 := mul_ne_zero (by norm_num) hd; convert h using 1; ring
  · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have h : -d ≠ 0 := neg_ne_zero.mpr hd; convert h using 1; ring
  · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have h : -d ≠ 0 := neg_ne_zero.mpr hd; convert h using 1; ring

private theorem dominantRigid_locusA_ne [CharZero K] {b c : K}
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c) :
    DominantRigid (-c) b c 0 := by
  have hsub : b - c ≠ 0 := sub_ne_zero.mpr hbc
  by_cases h2 : -2 * b + c = 0
  · have hsum : b + c ≠ 0 := by
      intro hsum
      have : (3 : K) * b = 0 := by linear_combination hsum - h2
      exact hb ((mul_eq_zero.mp this).resolve_left (by norm_num))
    refine dominantRigid_of_faceP_point ![1, 0, 2, 0, 1, 0, 2] ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : -2 * b * (b - c) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hb) hsub
      convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : 2 * (b - c) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hsub)
      convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : 2 * c * (b - c) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc) hsub
      convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : -4 * b * c * (b - c) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) hc) hsub
      convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : -c ≠ 0 := neg_ne_zero.mpr hc; convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : -b ≠ 0 := neg_ne_zero.mpr hb; convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      convert hsum using 1; ring
  · refine dominantRigid_of_faceP_point ![1, 0, -1, 0, 1, 0, -1] ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : b * (b - c) ≠ 0 := mul_ne_zero hb hsub; convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : -(b - c) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hsub)
      convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : -c * (b - c) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) hsub
      convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : -b * c * (b - c) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hc) hsub
      convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : -c ≠ 0 := neg_ne_zero.mpr hc; convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h : 2 * b ≠ 0 := mul_ne_zero (by norm_num) hb; convert h using 1; ring
    · simp only [dN, facePPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      convert h2 using 1; ring

/-! ## 6. The three `PairFactor` planes and the `Chart1` open locus -/

private theorem dominantRigid_pair1 [CharZero K] {b d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) (hbd : b + d ≠ 0) :
    DominantRigid 0 b 0 d := by
  refine dominantRigid_of_quadKernel ![1, 0, 0, 0, 0, 1, 1, 0, -1, 0]
    fun p0 q0 r0 p1 q1 su1 p2 r2 su2 q3 r3 su3 hq ↦ ?_
  have hf : b * p1 = 0 := by
    have := hq.hf; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hg : b * (q1 - r2) = 0 := by
    have := hq.hg; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hh : -b * p0 = 0 := by
    have := hq.hh; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hi : -b * q0 = 0 := by
    have := hq.hi; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hj : -b * r0 = 0 := by
    have := hq.hj; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hp1 : p1 = 0 := (mul_eq_zero.mp hf).resolve_left hb
  have hp0 : p0 = 0 := (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hb)
  have hq0 : q0 = 0 := (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr hb)
  have hr0 : r0 = 0 := (mul_eq_zero.mp hj).resolve_left (neg_ne_zero.mpr hb)
  have hs31 : d * su1 = 0 := by
    have := hq.hs3_01; simp only [dN, hp0, hp1, hr0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hsu1 : su1 = 0 := (mul_eq_zero.mp hs31).resolve_left hd
  have hs41 : 2 * (b + d) * q1 = 0 := by
    have := hq.hs4_01; simp only [dN, hq0, hr0, hsu1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hq1 : q1 = 0 := (mul_eq_zero.mp hs41).resolve_left (mul_ne_zero (by norm_num) hbd)
  have hr2 : r2 = 0 := by
    have : q1 - r2 = 0 := (mul_eq_zero.mp hg).resolve_left hb
    linear_combination hq1 - this
  have hs12 : -b * p2 = 0 := by
    have := hq.hs1_12; simp only [dN, hp1, hq1, hr2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hp2 : p2 = 0 := (mul_eq_zero.mp hs12).resolve_left (neg_ne_zero.mpr hb)
  have hs22 : b * su2 = 0 := by
    have := hq.hs2_02; simp only [dN, hp0, hq0, hp2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hsu2 : su2 = 0 := (mul_eq_zero.mp hs22).resolve_left hb
  have hs33 : d * (-r3 + su3) = 0 := by
    have := hq.hs3_03; simp only [dN, hp0, hr0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hs13 : b * (-2 * q3 - r3) = 0 := by
    have := hq.hs1_13; simp only [dN, hp1, hq1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hs23 : b * su3 - 2 * d * q3 = 0 := by
    have := hq.hs2_03; simp only [dN, hp0, hq0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hr3_eq : r3 = su3 := by
    have := (mul_eq_zero.mp hs33).resolve_left hd; linear_combination -this
  have hr3_q3 : r3 = -2 * q3 := by
    have := (mul_eq_zero.mp hs13).resolve_left hb; linear_combination -this
  have hq3_mul : -2 * (b + d) * q3 = 0 := by linear_combination hs23 + b * (hr3_eq - hr3_q3)
  have hq3 : q3 = 0 := (mul_eq_zero.mp hq3_mul).resolve_left (mul_ne_zero (by norm_num) hbd)
  have hr3 : r3 = 0 := by rw [hr3_q3, hq3]; ring
  have hsu3 : su3 = 0 := by rw [← hr3_eq, hr3]
  exact ⟨hp0, hq0, hr0, hp1, hq1, hsu1, hp2, hr2, hsu2, hq3, hr3, hsu3⟩

private theorem dominantRigid_pair2 [CharZero K] {a c : K}
    (ha : a ≠ 0) (hc : c ≠ 0) (hac : a + c ≠ 0) :
    DominantRigid a 0 c 0 := by
  refine dominantRigid_of_quadKernel ![1, 0, 0, 0, 0, 1, 0, 1, -1, 0]
    fun p0 q0 r0 p1 q1 su1 p2 r2 su2 q3 r3 su3 hq ↦ ?_
  have he : a * (p2 - q3) = 0 := by
    have := hq.he; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hf : -a * r3 = 0 := by
    have := hq.hf; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hh : -a * p0 = 0 := by
    have := hq.hh; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hi : -a * q0 = 0 := by
    have := hq.hi; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hj : -a * r0 = 0 := by
    have := hq.hj; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hr3 : r3 = 0 := (mul_eq_zero.mp hf).resolve_left (neg_ne_zero.mpr ha)
  have hp0 : p0 = 0 := (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr ha)
  have hq0 : q0 = 0 := (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr ha)
  have hr0 : r0 = 0 := (mul_eq_zero.mp hj).resolve_left (neg_ne_zero.mpr ha)
  have hs33 : -c * su3 = 0 := by
    have := hq.hs3_03; simp only [dN, hp0, hr0, hr3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hsu3 : su3 = 0 := (mul_eq_zero.mp hs33).resolve_left (neg_ne_zero.mpr hc)
  have hs23 : -c * q3 = 0 := by
    have := hq.hs2_03; simp only [dN, hp0, hq0, hsu3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hq3 : q3 = 0 := (mul_eq_zero.mp hs23).resolve_left (neg_ne_zero.mpr hc)
  have hp2 : p2 = 0 := by
    have := (mul_eq_zero.mp he).resolve_left ha; linear_combination this + hq3
  have hs22 : -a * su2 = 0 := by
    have := hq.hs2_02; simp only [dN, hp0, hq0, hp2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hsu2 : su2 = 0 := (mul_eq_zero.mp hs22).resolve_left (neg_ne_zero.mpr ha)
  have hs42 : (a + c) * r2 = 0 := by
    have := hq.hs4_02; simp only [dN, hq0, hr0, hsu2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hr2 : r2 = 0 := (mul_eq_zero.mp hs42).resolve_left hac
  have hs12 : -a * (p1 - q1) = 0 := by
    have := hq.hs1_12; simp only [dN, hp2, hr2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hs41 : (a + c) * (q1 + su1) = 0 := by
    have := hq.hs4_01; simp only [dN, hq0, hr0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hs31 : -(a + c) * p1 - c * su1 = 0 := by
    have := hq.hs3_01; simp only [dN, hp0, hr0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hp1_eq : p1 = q1 := by
    have := (mul_eq_zero.mp hs12).resolve_left (neg_ne_zero.mpr ha); linear_combination this
  have hsu1_eq : su1 = -q1 := by
    have := (mul_eq_zero.mp hs41).resolve_left hac; linear_combination this
  have hq1_mul : -a * q1 = 0 := by
    linear_combination hs31 + (a + c) * hp1_eq + c * hsu1_eq
  have hq1 : q1 = 0 := (mul_eq_zero.mp hq1_mul).resolve_left (neg_ne_zero.mpr ha)
  have hp1 : p1 = 0 := by rw [hp1_eq, hq1]
  have hsu1 : su1 = 0 := by rw [hsu1_eq, hq1, neg_zero]
  exact ⟨hp0, hq0, hr0, hp1, hq1, hsu1, hp2, hr2, hsu2, hq3, hr3, hsu3⟩

private theorem dominantRigid_pair3 [CharZero K] {b d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) (hbd : b + d ≠ 0) :
    DominantRigid (-b) b (-d) d := by
  refine dominantRigid_of_quadKernel ![1, 1, 0, 0, 1, 0, -1, 1, 0, 0]
    fun p0 q0 r0 p1 q1 su1 p2 r2 su2 q3 r3 su3 hq ↦ ?_
  have he : -(b + d) * (p2 - q3) = 0 := by
    have := hq.he; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hf : (b + d) * p1 + b * r3 = 0 := by
    have := hq.hf; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hg : (b + d) * q1 - b * r2 = 0 := by
    have := hq.hg; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hh : b * su3 = 0 := by
    have := hq.hh; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hi : -b * su2 = 0 := by
    have := hq.hi; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hsu3 : su3 = 0 := (mul_eq_zero.mp hh).resolve_left hb
  have hsu2 : su2 = 0 := (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr hb)
  have hp2_eq : p2 = q3 := by
    have := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hbd); linear_combination this
  have hs22 : -d * (p0 - p2 + 2 * q0) = 0 := by
    have := hq.hs2_02; simp only [dN, hsu2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hs23 : -d * (p0 + 2 * q0 - 2 * q3) = 0 := by
    have := hq.hs2_03; simp only [dN, hsu3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hq3 : q3 = 0 := by
    have h1 := (mul_eq_zero.mp hs22).resolve_left (neg_ne_zero.mpr hd)
    have h2 := (mul_eq_zero.mp hs23).resolve_left (neg_ne_zero.mpr hd)
    linear_combination h1 - h2 + hp2_eq
  have hp2 : p2 = 0 := by rw [hp2_eq, hq3]
  have hp0_eq : p0 = -2 * q0 := by
    have h1 := (mul_eq_zero.mp hs22).resolve_left (neg_ne_zero.mpr hd)
    linear_combination h1 + hp2
  have hs12 : -b * (p1 + 2 * q1 - r2) = 0 := by
    have := hq.hs1_12; simp only [dN, hp2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hs13 : -b * (p1 + 2 * q1 - r3) = 0 := by
    have := hq.hs1_13; simp only [dN, hq3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hr2_rel : p1 + 2 * q1 - r2 = 0 := (mul_eq_zero.mp hs12).resolve_left (neg_ne_zero.mpr hb)
  have hr3_rel : p1 + 2 * q1 - r3 = 0 := (mul_eq_zero.mp hs13).resolve_left (neg_ne_zero.mpr hb)
  have hr3_eq : r3 = r2 := by linear_combination hr2_rel - hr3_rel
  have hp1_eq : p1 = -q1 := by
    have hsum : (b + d) * (p1 + q1) = 0 := by linear_combination hf + hg - b * hr3_eq
    have := (mul_eq_zero.mp hsum).resolve_left hbd
    linear_combination this
  have hr2_q1 : r2 = q1 := by linear_combination -hr2_rel + hp1_eq
  have hq1_mul : d * q1 = 0 := by linear_combination hg + b * hr2_q1
  have hq1 : q1 = 0 := (mul_eq_zero.mp hq1_mul).resolve_left hd
  have hp1 : p1 = 0 := by rw [hp1_eq, hq1, neg_zero]
  have hr2 : r2 = 0 := by rw [hr2_q1, hq1]
  have hr3 : r3 = 0 := by rw [hr3_eq, hr2]
  have hs42 : (b + d) * (2 * q0 + r0) = 0 := by
    have := hq.hs4_02; simp only [dN, hr2, hsu2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hs41 : (b + d) * (2 * q0 + r0 - su1) = 0 := by
    have := hq.hs4_01; simp only [dN, hq1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hr0_eq : r0 = -2 * q0 := by
    have := (mul_eq_zero.mp hs42).resolve_left hbd; linear_combination this
  have hsu1 : su1 = 0 := by
    have h1 := (mul_eq_zero.mp hs42).resolve_left hbd
    have h2 := (mul_eq_zero.mp hs41).resolve_left hbd
    linear_combination h1 - h2
  have hs33 : (b + d) * p0 - d * r0 = 0 := by
    have := hq.hs3_03; simp only [dN, hr3, hsu3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hq0_mul : -2 * b * q0 = 0 := by
    linear_combination hs33 - (b + d) * hp0_eq + d * hr0_eq
  have hq0 : q0 = 0 := (mul_eq_zero.mp hq0_mul).resolve_left (mul_ne_zero (by norm_num) hb)
  have hp0 : p0 = 0 := by rw [hp0_eq, hq0]; ring
  have hr0 : r0 = 0 := by rw [hr0_eq, hq0]; ring
  exact ⟨hp0, hq0, hr0, hp1, hq1, hsu1, hp2, hr2, hsu2, hq3, hr3, hsu3⟩

/-- Direct proof on the open `Chart1` locus `a * b * (a + b) * (a + c) ≠ 0`, replacing
`O2ResidualCovectorsChart1.dominant_and_rigid`. -/
theorem dominant_and_rigid_of_chart1 [CharZero K] {a b c d : K}
    (h : a * b * (a + b) * (a + c) ≠ 0) : DominantRigid a b c d := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hab : a + b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hac : a + c ≠ 0 := right_ne_zero_of_mul h
  refine dominantRigid_of_quadKernel ![0, 1, 1, 1, 0, 1, 0, 1, 0, 0]
    fun p0 q0 r0 p1 q1 su1 p2 r2 su2 q3 r3 su3 hq ↦ ?_
  have he : -a * (p2 - q3) = 0 := by
    have := hq.he; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hg : -b * (q1 - r2) = 0 := by
    have := hq.hg; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hh : (a + b) * p0 = 0 := by
    have := hq.hh; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hi : (a + b) * q0 = 0 := by
    have := hq.hi; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hj : (a + b) * r0 = 0 := by
    have := hq.hj; simp only [dN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hp0 : p0 = 0 := (mul_eq_zero.mp hh).resolve_left hab
  have hq0 : q0 = 0 := (mul_eq_zero.mp hi).resolve_left hab
  have hr0 : r0 = 0 := (mul_eq_zero.mp hj).resolve_left hab
  have hs41 : (a + c) * su1 = 0 := by
    have := hq.hs4_01; simp only [dN, hr0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hsu1 : su1 = 0 := (mul_eq_zero.mp hs41).resolve_left hac
  have hs23 : -a * su3 = 0 := by
    have := hq.hs2_03; simp only [dN, hp0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hsu3 : su3 = 0 := (mul_eq_zero.mp hs23).resolve_left (neg_ne_zero.mpr ha)
  have hs31 : -(a + c) * p1 = 0 := by
    have := hq.hs3_01; simp only [dN, hp0, hr0, hsu1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hp1 : p1 = 0 := (mul_eq_zero.mp hs31).resolve_left (neg_ne_zero.mpr hac)
  have hs13 : -a * r3 = 0 := by
    have := hq.hs1_13; simp only [dN, hp1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hr3 : r3 = 0 := (mul_eq_zero.mp hs13).resolve_left (neg_ne_zero.mpr ha)
  have hs12 : -a * (-p2 + r2) = 0 := by
    have := hq.hs1_12; simp only [dN, hp1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hs22 : -a * su2 + c * p2 = 0 := by
    have := hq.hs2_02; simp only [dN, hp0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hs42 : (a + c) * (r2 + su2) = 0 := by
    have := hq.hs4_02; simp only [dN, hr0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte] at this; linear_combination this
  have hr2_eq : r2 = p2 := by
    have := (mul_eq_zero.mp hs12).resolve_left (neg_ne_zero.mpr ha); linear_combination this
  have hsu2_eq : su2 = -r2 := by
    have := (mul_eq_zero.mp hs42).resolve_left hac; linear_combination this
  have hp2_mul : (a + c) * p2 = 0 := by
    linear_combination hs22 + a * hsu2_eq - a * hr2_eq
  have hp2 : p2 = 0 := (mul_eq_zero.mp hp2_mul).resolve_left hac
  have hr2 : r2 = 0 := by rw [hr2_eq, hp2]
  have hsu2 : su2 = 0 := by rw [hsu2_eq, hr2, neg_zero]
  have hq3 : q3 = 0 := by
    have := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr ha); linear_combination hp2 - this
  have hq1 : q1 = 0 := by
    have := (mul_eq_zero.mp hg).resolve_left (neg_ne_zero.mpr hb); linear_combination this + hr2
  exact ⟨hp0, hq0, hr0, hp1, hq1, hsu1, hp2, hr2, hsu2, hq3, hr3, hsu3⟩

/-! ## 7. The one-dimensional `J` cocycle line `(-b, b, b, 0)` -/

private theorem dominantRigid_cocycleJ [CharZero K] {b : K} (hb : b ≠ 0) :
    DominantRigid (-b) b b 0 := by
  have hJ : DominantRigid (-1 : K) 1 1 0 :=
    ⟨hessianJ_dominant, hessianJ_commonRatInvariantRigidFrac⟩
  simpa using dominantRigid_mul hb hJ

/-! ## 8. Main universal theorem -/

/-- **Universal dominance and common rational invariant rigidity** outside the three
singleton-factor planes `SingletonFactor a b c d`. Drop-in replacement for
`O2ResidualCovectorsUniversal.dominant_and_rigid`. -/
theorem dominant_and_rigid [CharZero K] {a b c d : K} (hn : ¬ SingletonFactor a b c d) :
    DominantRigid a b c d := by
  by_cases hp1 : a = 0 ∧ c = 0
  · rcases hp1 with ⟨rfl, rfl⟩
    have hb : b ≠ 0 := fun h ↦ hn (Or.inl ⟨rfl, h⟩)
    have hd : d ≠ 0 := fun h ↦ hn (Or.inr (Or.inl ⟨rfl, h⟩))
    have hbd : b + d ≠ 0 := fun h ↦ hn (Or.inr (Or.inr ⟨by simp, h⟩))
    exact dominantRigid_pair1 hb hd hbd
  by_cases hp2 : b = 0 ∧ d = 0
  · rcases hp2 with ⟨rfl, rfl⟩
    have ha : a ≠ 0 := fun h ↦ hn (Or.inl ⟨h, rfl⟩)
    have hc : c ≠ 0 := fun h ↦ hn (Or.inr (Or.inl ⟨h, rfl⟩))
    have hac : a + c ≠ 0 := fun h ↦ hn (Or.inr (Or.inr ⟨h, by simp⟩))
    exact dominantRigid_pair2 ha hc hac
  by_cases hp3 : a + b = 0 ∧ c + d = 0
  · have ha : a = -b := by linear_combination hp3.1
    have hc : c = -d := by linear_combination hp3.2
    subst ha; subst hc
    have hb : b ≠ 0 := fun h ↦ hn (Or.inl ⟨by simp [h], h⟩)
    have hd : d ≠ 0 := fun h ↦ hn (Or.inr (Or.inl ⟨by simp [h], h⟩))
    have hbd : b + d ≠ 0 := fun h ↦ hn (Or.inr (Or.inr ⟨by linear_combination -h, h⟩))
    exact dominantRigid_pair3 hb hd hbd
  by_cases hA : a + c = 0 ∧ d = 0
  · have ha : a = -c := by linear_combination hA.1
    rcases hA with ⟨_, rfl⟩
    subst ha
    have hc : c ≠ 0 := fun h ↦ hn (Or.inr (Or.inl ⟨h, rfl⟩))
    have hb : b ≠ 0 := fun h ↦ hn (Or.inr (Or.inr ⟨by ring, by simp [h]⟩))
    by_cases hbc : b = c
    · subst hbc
      exact dominantRigid_cocycleJ hb
    · exact dominantRigid_locusA_ne hb hc hbc
  by_cases hB : a = d ∧ b = -d ∧ c = 0
  · rcases hB with ⟨rfl, rfl, rfl⟩
    have hd : a ≠ 0 := fun h ↦ hn (Or.inr (Or.inl ⟨rfl, h⟩))
    exact dominantRigid_locusB hd
  exact dominantRigid_faceS_generic hn hp1 hp2 hp3 hA hB

end

end IntegrableSystems.CubeType.O2ResidualCovectorsDirect
