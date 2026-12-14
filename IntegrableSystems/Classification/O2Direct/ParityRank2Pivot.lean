module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# O2-PAR2 Rank & Pivot Infrastructure (`ParityRank2Pivot`)

Purely algebraic proofs (over `[Field K] [CharZero K]`) of:
1. **Jacobian algebraic independence criterion (`aeval_injective_of_jac_det_ne_zero`)**:
   if `v : Fin m → RatF (Fin n) K` has an `m × m` Jacobian submatrix with nonzero determinant,
   then `MvPolynomial.aeval v : MvPolynomial (Fin m) K → RatF (Fin n) K` is injective, hence
   extends to a field embedding `RatF (Fin m) K →+* RatF (Fin n) K`.
2. **Algebraic independence of odd coordinates `O = (x₁..x₄, w₄..w₁)`** under `IsLowerRank4 d`.
3. **Algebraic independence of even coordinates `E = (x₀, x₁₂..x₃₄, T)`** whenever `T` depends
   on some `x_j` (`j ∈ {1, 2, 3, 4}`).
4. **Lemma 2.4 (`exists_pderiv_top_ne_zero`)**: if `IsLowerRank4 d` and `IsLowerRank4 d.revData`,
   then `T = solCoord P 15` depends on at least one of `x₁, x₂, x₃, x₄` (zero `log`/integration!).
5. **Theorem 2.1(a) (`finrank_ker_evenJac_eq_three`)**: under `IsLowerRank4 d` and
   `IsLowerRank4 d.revData`, the `8 × 8` parity-split Jacobian `J_F` over `RatF (Fin 8) K` has
   kernel of dimension `3` (rank `5`).
6. **Pivot Lemma (`exists_pivot_space`)**: `D' = π(ker J_F)` has a 3-element basis independent
   of `x₀` and `T`, and `Ω^{(0)}(p_ℓ) · π_ℓ v' = κ_x(v')` is independent of `ℓ : Fin 4`.

Zero dependency on `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`, `CubeTypeO2Residual*`, or
`CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil CornerReversal

noncomputable section

variable {K : Type*} [Field K]

/-! ## 1. Jacobian criterion for algebraic independence in characteristic 0 -/

/-- Chain rule for `pderivFrac u (aeval v Q)` for any polynomial `Q : MvPolynomial (Fin m) K`
and tuple `v : Fin m → RatF (Fin n) K`. -/
theorem pderivFrac_aeval_mv {m n : ℕ} (v : Fin m → RatF (Fin n) K) (u : Fin n)
    (Q : MvPolynomial (Fin m) K) :
    pderivFrac u (aeval v Q) =
      ∑ i : Fin m, aeval v (pderiv i Q) * pderivFrac u (v i) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact pderivFrac_C u a
  | add p q hp hq =>
    simp only [map_add, pderivFrac_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j ih =>
    simp only [map_mul, aeval_X, pderivFrac_mul, ih, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply, mul_ite, mul_one, mul_zero, map_add, apply_ite (aeval v), map_zero,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ j (fun i ↦ aeval v p * pderivFrac u (v i)),
      ite_eq_left_iff.mpr (fun h ↦ absurd (mem_univ j) h)]
    have hmul : ∀ i : Fin m, v j * aeval v (pderiv i p) * pderivFrac u (v i) =
        aeval v (pderiv i p) * pderivFrac u (v i) * v j := fun i ↦ by ring
    simp only [hmul]
    ring

/-- **Jacobian criterion for algebraic independence** (in characteristic `0`): if `v : Fin m → RatF (Fin n) K`
and `cols : Fin m → Fin n` satisfy `det (fun i j ↦ pderivFrac (cols j) (v i)) ≠ 0`, then
`aeval v : MvPolynomial (Fin m) K → RatF (Fin n) K` is injective. -/
theorem aeval_injective_of_jac_det_ne_zero [CharZero K] {m n : ℕ}
    (v : Fin m → RatF (Fin n) K) (cols : Fin m → Fin n)
    (hdet : (Matrix.of fun i j : Fin m ↦ pderivFrac (cols j) (v i)).det ≠ 0) :
    Function.Injective (aeval v : MvPolynomial (Fin m) K → RatF (Fin n) K) := by
  -- Equivalent to `aeval v Q = 0 → Q = 0`; induct on `Q.totalDegree`!
  suffices hker : ∀ d : ℕ, ∀ Q : MvPolynomial (Fin m) K, Q.totalDegree ≤ d → aeval v Q = 0 → Q = 0 by
    intro Q₁ Q₂ heq
    apply sub_eq_zero.mp
    exact hker (Q₁ - Q₂).totalDegree (Q₁ - Q₂) le_rfl (by rw [map_sub, heq, sub_self])
  intro d
  induction d with
  | zero =>
    intro Q hdeg h0
    have hvars : Q.vars = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]
      intro hi
      have hpos : 1 ≤ Q.degreeOf i := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)
      have hle : Q.degreeOf i ≤ Q.totalDegree := degreeOf_le_totalDegree Q i
      omega
    have hQeq : Q = C (Q.coeff 0) := by
      ext e
      rw [coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · rw [ite_eq_right (Ne.symm he)]
        by_contra hne
        have ⟨i, hi⟩ : ∃ i : Fin m, e i ≠ 0 := by
          by_contra hall; push Not at hall; exact he (Finsupp.ext hall)
        have hmem : i ∈ Q.vars := (mem_vars_iff_mem_support i).mpr
          ⟨e, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hi⟩
        rw [hvars] at hmem; exact Finset.notMem_empty _ hmem
    rw [hQeq] at h0 ⊢
    rw [aeval_C] at h0
    have hc : Q.coeff 0 = 0 := (algebraMap K (RatF (Fin n) K)).injective (by rw [h0, map_zero])
    rw [hc, map_zero]
  | succ d ih =>
    intro Q hdeg h0
    -- For every `j : Fin m`, `∑ i, aeval v (pderiv i Q) * pderivFrac (cols j) (v i) = 0`.
    let M : Matrix (Fin m) (Fin m) (RatF (Fin n) K) :=
      Matrix.of fun i j ↦ pderivFrac (cols j) (v i)
    let g : Fin m → RatF (Fin n) K := fun i ↦ aeval v (pderiv i Q)
    have hmul : g ᵥ* M = 0 := by
      ext j
      simp only [vecMul, dotProduct, M, g, of_apply, Pi.zero_apply]
      rw [← pderivFrac_aeval_mv v (cols j) Q, h0, pderivFrac_zero]
    have hdetT : M.transpose.det ≠ 0 := by rwa [det_transpose]
    have hg0 : g = 0 := by
      have h1 : M.transpose *ᵥ g = 0 := by
        ext j
        have hj := congrFun hmul j
        simp only [vecMul, mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hj ⊢
        simpa [mul_comm] using hj
      have h2 := congrArg (M.transpose⁻¹ *ᵥ ·) h1
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT), one_mulVec,
        mulVec_zero] at h2
      exact h2
    -- Hence `aeval v (pderiv i Q) = 0` for all `i`, and `(pderiv i Q).totalDegree ≤ d`, so `pderiv i Q = 0`!
    have hpd0 : ∀ i : Fin m, pderiv i Q = 0 := by
      intro i
      refine ih (pderiv i Q) ?_ (congrFun hg0 i)
      by_cases hp : pderiv i Q = 0
      · rw [hp, totalDegree_zero]; exact Nat.zero_le d
      · have hne : (pderiv i Q).support.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hp)
        obtain ⟨μ, hμ, hmax⟩ := Finset.exists_mem_eq_sup (pderiv i Q).support hne
          (fun e : Fin m →₀ ℕ ↦ e.sum fun _ c ↦ c)
        rw [totalDegree, hmax]
        rw [mem_support_iff, coeff_pderiv] at hμ
        have hnz : Q.coeff (μ + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hμ
        have hle := Finset.le_sup (f := fun e : Fin m →₀ ℕ ↦ e.sum fun _ c ↦ c)
          (mem_support_iff.mpr hnz)
        have hsum : (μ + Finsupp.single i 1 : Fin m →₀ ℕ).sum (fun _ c ↦ c) =
            (μ.sum fun _ c ↦ c) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
        change (μ + Finsupp.single i 1 : Fin m →₀ ℕ).sum (fun _ c ↦ c) ≤ Q.totalDegree at hle
        omega
    -- Every variable has `pderiv i Q = 0` in `CharZero`, so `Q.vars = ∅`, hence `Q = C (Q.coeff 0) = 0`!
    have hvars : Q.vars = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]
      exact notMem_vars_of_pderiv_eq_zero (hpd0 i)
    have hQeq : Q = C (Q.coeff 0) := by
      ext e
      rw [coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · rw [ite_eq_right (Ne.symm he)]
        by_contra hne
        have ⟨i, hi⟩ : ∃ i : Fin m, e i ≠ 0 := by
          by_contra hall; push Not at hall; exact he (Finsupp.ext hall)
        have hmem : i ∈ Q.vars := (mem_vars_iff_mem_support i).mpr
          ⟨e, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hi⟩
        rw [hvars] at hmem; exact Finset.notMem_empty _ hmem
    rw [hQeq] at h0 ⊢
    rw [aeval_C] at h0
    have hc : Q.coeff 0 = 0 := (algebraMap K (RatF (Fin n) K)).injective (by rw [h0, map_zero])
    rw [hc, map_zero]

/-- Lift an injective `aeval v : MvPolynomial (Fin m) K →+* RatF (Fin n) K` to a field embedding
`RatF (Fin m) K →+* RatF (Fin n) K`. -/
def liftRatEmb {m n : ℕ} (v : Fin m → RatF (Fin n) K)
    (hinj : Function.Injective (aeval v : MvPolynomial (Fin m) K → RatF (Fin n) K)) :
    RatF (Fin m) K →+* RatF (Fin n) K :=
  IsFractionRing.lift (g := (aeval v : MvPolynomial (Fin m) K →ₐ[K] RatF (Fin n) K).toRingHom)
    (show Function.Injective (aeval v : MvPolynomial (Fin m) K →ₐ[K] RatF (Fin n) K).toRingHom from hinj)

@[simp]
theorem liftRatEmb_toRat {m n : ℕ} (v : Fin m → RatF (Fin n) K)
    (hinj : Function.Injective (aeval v : MvPolynomial (Fin m) K → RatF (Fin n) K))
    (Q : MvPolynomial (Fin m) K) :
    liftRatEmb v hinj (toRat Q) = aeval v Q :=
  IsFractionRing.lift_algebraMap (K := RatF (Fin m) K)
    (g := (aeval v : MvPolynomial (Fin m) K →ₐ[K] RatF (Fin n) K).toRingHom)
    (show Function.Injective (aeval v : MvPolynomial (Fin m) K →ₐ[K] RatF (Fin n) K).toRingHom from hinj) Q

/-- `pderivFrac` chain rule for `liftRatEmb v hinj f` on ANY rational function `f ∈ RatF (Fin m) K`! -/
theorem pderivFrac_liftRatEmb {m n : ℕ} (v : Fin m → RatF (Fin n) K)
    (hinj : Function.Injective (aeval v : MvPolynomial (Fin m) K → RatF (Fin n) K))
    (u : Fin n) (f : RatF (Fin m) K) :
    pderivFrac u (liftRatEmb v hinj f) =
      ∑ i : Fin m, liftRatEmb v hinj (pderivFrac i f) * pderivFrac u (v i) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin m) K) f
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hvb : aeval v b ≠ 0 := fun h0 ↦ hb0 (hinj (by rw [h0, map_zero]))
  change pderivFrac u (liftRatEmb v hinj (toRat a / toRat b)) =
    ∑ i : Fin m, liftRatEmb v hinj (pderivFrac i (toRat a / toRat b)) * pderivFrac u (v i)
  simp only [map_div₀, liftRatEmb_toRat, pderivFrac_div, pderivFrac_toRat, map_sub, map_mul,
    map_pow, liftRatEmb_toRat]
  rw [pderivFrac_aeval_mv v u a, pderivFrac_aeval_mv v u b]
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, sub_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ## 2. Even and odd 8-tuples on the 4-cube -/

/-- The 8 even vertices on the 4-cube: `![x₀, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄, T]`. -/
def evenTuple (P : MvPolynomial (Fin 8) K) : Fin 8 → RatF (Fin 11) K :=
  ![toRat (X 0), toRat (X 5), toRat (X 6), toRat (X 7),
    toRat (X 8), toRat (X 9), toRat (X 10), solCoord P 15]

/-- The 8 odd vertices on the 4-cube: `![x₁, x₂, x₃, x₄, w₄, w₃, w₂, w₁]`. -/
def oddTuple (P : MvPolynomial (Fin 8) K) : Fin 8 → RatF (Fin 11) K :=
  ![toRat (X 1), toRat (X 2), toRat (X 3), toRat (X 4),
    solCoord P 11, solCoord P 12, solCoord P 13, solCoord P 14]

/-- If `T = solCoord P 15` has `pderivFrac (1 + j) T ≠ 0` for some `j : Fin 4`, then
`evenTuple P` is algebraically independent over `K`! -/
theorem aeval_evenTuple_injective [CharZero K] {P : MvPolynomial (Fin 8) K}
    {j : Fin 4} (hj : pderivFrac ⟨1 + j.val, by omega⟩ (solCoord P 15) ≠ 0) :
    Function.Injective (aeval (evenTuple P) : MvPolynomial (Fin 8) K → RatF (Fin 11) K) := by
  let cols : Fin 8 → Fin 11 := ![0, 5, 6, 7, 8, 9, 10, ⟨1 + j.val, by omega⟩]
  refine aeval_injective_of_jac_det_ne_zero (evenTuple P) cols ?_
  -- The `8 × 8` matrix is lower-triangular with diagonal `![1, 1, 1, 1, 1, 1, 1, ∂_{1+j} T]`!
  let M : Matrix (Fin 8) (Fin 8) (RatF (Fin 11) K) :=
    Matrix.of fun r c ↦ pderivFrac (cols c) (evenTuple P r)
  have htri : M.transpose.BlockTriangular id := by
    intro c r hlt
    change pderivFrac (cols c) (evenTuple P r) = 0
    have hlt' : r.val < c.val := hlt
    have hr7 : r.val < 7 := by omega
    have hcols_val : ∀ k : Fin 8, (cols k).val =
        if k.val = 0 then 0 else if k.val < 7 then k.val + 4 else 1 + j.val := by
      intro k; fin_cases k <;> rfl
    have hne : cols c ≠ cols r := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [hcols_val c, hcols_val r] at hv
      have hj4 : j.val < 4 := j.isLt
      split_ifs at hv <;> omega
    have hcols_r : evenTuple P r = toRat (X (cols r)) := by
      fin_cases r <;> first | rfl | (exfalso; simp at hr7)
    rw [hcols_r, pderivFrac_toRat, pderiv_X, Pi.single_apply,
      ite_eq_right (Ne.symm hne), toRat_zero]
  rw [← det_transpose, Matrix.det_of_isUpperTriangular htri]
  have hprod : ∏ i : Fin 8, M.transpose i i = pderivFrac ⟨1 + j.val, by omega⟩ (solCoord P 15) := by
    rw [Fin.prod_univ_eight]
    have h0 : M.transpose 0 0 = 1 := by simp [M, cols, evenTuple, pderivFrac_toRat, pderiv_X]
    have h1 : M.transpose 1 1 = 1 := by simp [M, cols, evenTuple, pderivFrac_toRat, pderiv_X]
    have h2 : M.transpose 2 2 = 1 := by simp [M, cols, evenTuple, pderivFrac_toRat, pderiv_X]
    have h3 : M.transpose 3 3 = 1 := by simp [M, cols, evenTuple, pderivFrac_toRat, pderiv_X]
    have h4 : M.transpose 4 4 = 1 := by simp [M, cols, evenTuple, pderivFrac_toRat, pderiv_X]
    have h5 : M.transpose 5 5 = 1 := by simp [M, cols, evenTuple, pderivFrac_toRat, pderiv_X]
    have h6 : M.transpose 6 6 = 1 := by simp [M, cols, evenTuple, pderivFrac_toRat, pderiv_X]
    have h7 : M.transpose 7 7 = pderivFrac ⟨1 + j.val, by omega⟩ (solCoord P 15) := rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7]; ring
  rwa [hprod]

/-- Linear independence of `4` rows of a `4 × 7` matrix over a field gives a `4 × 4` submatrix
with nonzero determinant! -/
theorem exists_submatrix_det_ne_zero_of_row_indep {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F)
    (hind : ∀ lam : Fin m → F, (∀ j : Fin n, ∑ i : Fin m, lam i * M i j = 0) → lam = 0) :
    ∃ cols : Fin m → Fin n, (M.submatrix id cols).det ≠ 0 := by
  classical
  -- `M.transpose.mulVecLin` is injective because the rows of `M` are linearly independent!
  have hinjT : Function.Injective M.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro lam hlam
    apply hind lam
    intro j
    have hj := congrFun hlam j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using hj
  -- Therefore `M.rank = M.transpose.rank = m`, so `range M.mulVecLin = ⊤`!
  have hrankT : M.transpose.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinjT, Module.finrank_fin_fun]
  have hrank : M.rank = m := by rwa [← Matrix.rank_transpose]
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank, hrank, Module.finrank_fin_fun]
  -- Columns of `M` span `Fin m → F`:
  let colVec : Fin n → (Fin m → F) := fun j i ↦ M i j
  have hspan : Submodule.span F (Set.range colVec) = ⊤ := by
    rw [← htop]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, colVec, Pi.single_apply]
    · rintro _ ⟨v, rfl⟩
      have hv : M.mulVecLin v = ∑ j : Fin n, v j • colVec j := by
        ext i
        simp [Matrix.mulVec, dotProduct, colVec, Finset.sum_apply, mul_comm]
      rw [hv]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Extract a basis of `Fin m → F` from `Set.range colVec`!
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range colVec)
  rw [hspan] at hs_span
  have hfin : s.Finite := (Set.finite_range colVec).subset hs_sub
  let _ : Fintype s := hfin.fintype
  have hcard : Fintype.card s = m := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  -- Choose column index `cols k : Fin n` with `colVec (cols k) = (e k).1`.
  have hcol_ex : ∀ k : Fin m, ∃ j : Fin n, colVec j = (e k).1 := fun k ↦ hs_sub (e k).2
  let cols : Fin m → Fin n := fun k ↦ (hcol_ex k).choose
  have hcols_eq : ∀ k : Fin m, colVec (cols k) = (e k).1 := fun k ↦ (hcol_ex k).choose_spec
  refine ⟨cols, ?_⟩
  -- The columns of `M.submatrix id cols` are linearly independent, so its determinant is nonzero!
  have hli_cols : LinearIndependent F (fun k : Fin m ↦ colVec (cols k)) := by
    have hcomp : (fun k : Fin m ↦ colVec (cols k)) = (fun x : s ↦ (x : Fin m → F)) ∘ e := by
      funext k; exact hcols_eq k
    rw [hcomp]
    exact hs_li.comp e e.injective
  intro hdet0
  have hdetT0 : (M.submatrix id cols).transpose.det = 0 := by rw [det_transpose, hdet0]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
  -- Wait: `(M.submatrix id cols) *ᵥ v = 0` gives a nontrivial linear dependence of the columns!
  obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  apply hw_ne
  ext k
  rw [Fintype.linearIndependent_iff] at hli_cols
  exact hli_cols w (by
    ext i
    have hi := congrFun hw0 i
    simpa [Matrix.mulVec, dotProduct, colVec, Finset.sum_apply, mul_comm] using hi) k

/-- A `3`-dimensional subspace `D'` of `F⁶` given simultaneously as `ker M_lo` (with `∂_7 M_lo = 0`)
and `ker M_up` (with `∂_0 M_up = 0`) has a basis of 3 vectors `U : Fin 3 → Fin 6 → RatF (Fin 8) K`
satisfying `pderivFrac 0 (U a k) = 0` and `pderivFrac 7 (U a k) = 0`! -/
theorem exists_const_basis_of_double_ker
    {p q : ℕ}
    (M_lo : Matrix (Fin p) (Fin 6) (RatF (Fin 8) K))
    (M_up : Matrix (Fin q) (Fin 6) (RatF (Fin 8) K))
    (hlo7 : ∀ r k, pderivFrac 7 (M_lo r k) = 0)
    (hup0 : ∀ r k, pderivFrac 0 (M_up r k) = 0)
    (heq_ker : LinearMap.ker M_lo.mulVecLin = LinearMap.ker M_up.mulVecLin)
    (hdim : Module.finrank (RatF (Fin 8) K) (LinearMap.ker M_lo.mulVecLin) = 3) :
    ∃ U : Fin 3 → Fin 6 → RatF (Fin 8) K,
      LinearIndependent (RatF (Fin 8) K) U ∧
      Submodule.span (RatF (Fin 8) K) (Set.range U) = LinearMap.ker M_lo.mulVecLin ∧
      (∀ a k, pderivFrac 0 (U a k) = 0) ∧
      (∀ a k, pderivFrac 7 (U a k) = 0) := by
  classical
  let D' := LinearMap.ker M_lo.mulVecLin
  let b : Module.Basis (Fin 3) (RatF (Fin 8) K) D' :=
    (Module.finBasis (RatF (Fin 8) K) D').reindex (Fintype.equivFinOfCardEq (by simp [D', hdim]))
  let R : Matrix (Fin 3) (Fin 6) (RatF (Fin 8) K) := Matrix.of fun a k ↦ (b a).1 k
  have hR_ind : ∀ lam : Fin 3 → RatF (Fin 8) K, (∀ k : Fin 6, ∑ a : Fin 3, lam a * R a k = 0) →
      lam = 0 := by
    intro lam hsum
    have hli : LinearIndependent (RatF (Fin 8) K) (fun a : Fin 3 ↦ (b a).1) :=
      b.linearIndependent.map' D'.subtype (Submodule.ker_subtype D')
    rw [Fintype.linearIndependent_iff] at hli
    ext a
    exact hli lam (by
      ext k; simpa [Finset.sum_apply, R, smul_eq_mul] using hsum k) a
  obtain ⟨cols, hdet⟩ := exists_submatrix_det_ne_zero_of_row_indep R hR_ind
  let B : Matrix (Fin 3) (Fin 3) (RatF (Fin 8) K) := R.submatrix id cols
  let Umat : Matrix (Fin 3) (Fin 6) (RatF (Fin 8) K) := B⁻¹ * R
  let U : Fin 3 → Fin 6 → RatF (Fin 8) K := fun a k ↦ Umat a k
  have hU_piv : ∀ a c : Fin 3, U a (cols c) = if a = c then 1 else 0 := fun a c ↦ by
    have hmul : (B⁻¹ * B) a c = (1 : Matrix (Fin 3) (Fin 3) (RatF (Fin 8) K)) a c := by
      rw [nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet)]
    simpa [U, Umat, B, Matrix.mul_apply, Matrix.one_apply] using hmul
  have hU_mem : ∀ a : Fin 3, U a ∈ D' := fun a ↦ by
    have hvec : U a = ∑ c : Fin 3, B⁻¹ a c • (b c).1 := by
      ext k; simp [U, Umat, R, Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hvec]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (b c).2
  have hU_li : LinearIndependent (RatF (Fin 8) K) U := by
    rw [Fintype.linearIndependent_iff]
    intro lam hsum c
    have hc := congrFun hsum (cols c)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hU_piv,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hc
    exact hc
  have hU_span : Submodule.span (RatF (Fin 8) K) (Set.range U) = D' := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact hU_mem a
    · rw [finrank_span_eq_card hU_li, Fintype.card_fin, hdim]
  -- Any `w ∈ D'` with `w (cols c) = 0` for all `c : Fin 3` is `0`!
  have hzero_of_piv : ∀ w : Fin 6 → RatF (Fin 8) K, w ∈ D' → (∀ c : Fin 3, w (cols c) = 0) → w = 0 := by
    intro w hw hpiv
    rw [← hU_span, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨lam, rfl⟩ := hw
    have hlam0 : ∀ c : Fin 3, lam c = 0 := fun c ↦ by
      have hc := hpiv c
      simpa [Finset.sum_apply, hU_piv, mul_ite, mul_one, mul_zero] using hc
    ext k; simp [Finset.sum_apply, hlam0]
  -- Differentiating `M_up *ᵥ U a = 0` wrt `0` and `M_lo *ᵥ U a = 0` wrt `7`:
  have hU0 : ∀ a k, pderivFrac 0 (U a k) = 0 := fun a ↦ by
    have hmem : (fun k ↦ pderivFrac 0 (U a k)) ∈ D' := by
      rw [show D' = LinearMap.ker M_up.mulVecLin from heq_ker, LinearMap.mem_ker]
      ext r
      have hr : (M_up *ᵥ U a) r = 0 := by
        have hmem_up : U a ∈ LinearMap.ker M_up.mulVecLin := heq_ker ▸ hU_mem a
        exact congrFun hmem_up r
      have hd := congrArg (pderivFrac 0) hr
      rw [pderivFrac_zero] at hd
      simp only [Matrix.mulVec, dotProduct, pderivFrac_sum, pderivFrac_mul, hup0, zero_mul,
        zero_add] at hd
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hd
    have hpiv : ∀ c : Fin 3, pderivFrac 0 (U a (cols c)) = 0 := fun c ↦ by
      rw [hU_piv a c]; split_ifs
      · exact pderivFrac_one 0
      · exact pderivFrac_zero 0
    exact congrFun (hzero_of_piv _ hmem hpiv)
  have hU7 : ∀ a k, pderivFrac 7 (U a k) = 0 := fun a ↦ by
    have hmem : (fun k ↦ pderivFrac 7 (U a k)) ∈ D' := by
      rw [LinearMap.mem_ker]
      ext r
      have hr : (M_lo *ᵥ U a) r = 0 := congrFun (hU_mem a) r
      have hd := congrArg (pderivFrac 7) hr
      rw [pderivFrac_zero] at hd
      simp only [Matrix.mulVec, dotProduct, pderivFrac_sum, pderivFrac_mul, hlo7, zero_mul,
        zero_add] at hd
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hd
    have hpiv : ∀ c : Fin 3, pderivFrac 7 (U a (cols c)) = 0 := fun c ↦ by
      rw [hU_piv a c]; split_ifs
      · exact pderivFrac_one 7
      · exact pderivFrac_zero 7
    exact congrFun (hzero_of_piv _ hmem hpiv)
  exact ⟨U, hU_li, hU_span, hU0, hU7⟩

/-! ## 3. Chain rule on `phiCube` / `psiCube` and algebraic independence of `oddTuple` -/

/-- Partial derivative of `d.phiCube c = A(c) / B(c)` wrt `u : Fin 11`. -/
theorem pderivFrac_phiCube_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) (u : Fin 11) :
    pderivFrac u (d.phiCube c) =
      ∑ s ∈ evenSlots,
        (aeval (cubeRestrict P c) (d.B * pderiv s d.A - d.A * pderiv s d.B) /
          aeval (cubeRestrict P c) d.B ^ 2) * pderivFrac u (cubeRestrict P c s) := by
  have _ := d.aeval_B_cubeRestrict_ne_zero hirr hMA hvars hGA c
  rw [ParityPencilData.phiCube, pderivFrac_div u,
    pderivFrac_aeval_mv (cubeRestrict P c) u d.A,
    pderivFrac_aeval_mv (cubeRestrict P c) u d.B]
  have hrest : ∀ s : Fin 8, s ∉ evenSlots →
      aeval (cubeRestrict P c) (d.B * pderiv s d.A - d.A * pderiv s d.B) = 0 := fun s hs ↦ by
    have hA0 : pderiv s d.A = 0 := pderiv_eq_zero_of_notMem_vars fun h ↦ hs (d.hA_vars h)
    have hB0 : pderiv s d.B = 0 := pderiv_eq_zero_of_notMem_vars fun h ↦ hs (d.hB_vars h)
    simp [hA0, hB0]
  rw [show (∑ s ∈ evenSlots, (aeval (cubeRestrict P c) (d.B * pderiv s d.A - d.A * pderiv s d.B) /
        aeval (cubeRestrict P c) d.B ^ 2) * pderivFrac u (cubeRestrict P c s)) =
      ∑ s : Fin 8, (aeval (cubeRestrict P c) (d.B * pderiv s d.A - d.A * pderiv s d.B) /
        aeval (cubeRestrict P c) d.B ^ 2) * pderivFrac u (cubeRestrict P c s) from
    Finset.sum_subset (Finset.subset_univ evenSlots) (fun s _ hs ↦ by rw [hrest s hs, zero_div, zero_mul])]
  simp only [map_sub, map_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, sub_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Partial derivative of `d.psiCube c = D(c) / C(c)` wrt `u : Fin 11`. -/
theorem pderivFrac_psiCube_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) (u : Fin 11) :
    pderivFrac u (d.psiCube c) =
      ∑ s ∈ oddSlots,
        (aeval (cubeRestrict P c) (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p) /
          aeval (cubeRestrict P c) d.C_p ^ 2) * pderivFrac u (cubeRestrict P c s) := by
  have _ := d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA c
  rw [ParityPencilData.psiCube, pderivFrac_div u,
    pderivFrac_aeval_mv (cubeRestrict P c) u d.D,
    pderivFrac_aeval_mv (cubeRestrict P c) u d.C_p]
  have hrest : ∀ s : Fin 8, s ∉ oddSlots →
      aeval (cubeRestrict P c) (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p) = 0 := fun s hs ↦ by
    have hC0 : pderiv s d.C_p = 0 := pderiv_eq_zero_of_notMem_vars fun h ↦ hs (d.hC_vars h)
    have hD0 : pderiv s d.D = 0 := pderiv_eq_zero_of_notMem_vars fun h ↦ hs (d.hD_vars h)
    simp [hC0, hD0]
  rw [show (∑ s ∈ oddSlots, (aeval (cubeRestrict P c) (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p) /
        aeval (cubeRestrict P c) d.C_p ^ 2) * pderivFrac u (cubeRestrict P c s)) =
      ∑ s : Fin 8, (aeval (cubeRestrict P c) (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p) /
        aeval (cubeRestrict P c) d.C_p ^ 2) * pderivFrac u (cubeRestrict P c s) from
    Finset.sum_subset (Finset.subset_univ oddSlots) (fun s _ hs ↦ by rw [hrest s hs, zero_div, zero_mul])]
  simp only [map_sub, map_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, sub_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- The slot-7 odd Wronskian `C * D_7 - D * C_7` is nonzero on every cube `c : Fin 8`. -/
theorem aeval_wronskian_odd_seven_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (c : Fin 8) :
    aeval (cubeRestrict P c) (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p) ≠ 0 := by
  have hW_ne : d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p ≠ 0 :=
    d.wronskian_odd_ne_zero hirr hvars (by decide)
  have hW7 : (7 : Fin 8) ∉ (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p).vars := by
    have hW_eq : d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p =
        evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p := by
      have hC := eq_pderiv_mul_X_add_of_deg_le_one (d.hC_MA 7)
      have hD := eq_pderiv_mul_X_add_of_deg_le_one (d.hD_MA 7)
      calc d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p
          = (pderiv 7 d.C_p * X 7 + evalVarZero 7 d.C_p) * pderiv 7 d.D -
            (pderiv 7 d.D * X 7 + evalVarZero 7 d.D) * pderiv 7 d.C_p := by rw [← hC, ← hD]
        _ = evalVarZero 7 d.C_p * pderiv 7 d.D - evalVarZero 7 d.D * pderiv 7 d.C_p := by ring
    rw [hW_eq]
    intro h7
    classical
    rcases mem_union.mp (vars_sub_subset _ h7) with h | h
    · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
      · exact notMem_vars_evalVarZero 7 d.C_p h1
      · exact notMem_vars_pderiv_of_deg_le_one (d.hD_MA 7) h1
    · rcases mem_union.mp (vars_mul _ _ h) with h1 | h1
      · exact notMem_vars_evalVarZero 7 d.D h1
      · exact notMem_vars_pderiv_of_deg_le_one (d.hC_MA 7) h1
  exact ParityPencilData.aeval_cubeRestrict_ne_zero_of_notMem_seven hirr hMA hvars hGA c hW_ne hW7

/-- On lower cube `ℓ`, differentiating `Φ(lo_ℓ) = Ψ(lo_ℓ)` wrt an even coordinate `evenCoord7 j`
yields `lowerJac ℓ j = Ψ_7(lo_ℓ) * ∂_{evenCoord7 j} w_ℓ`. -/
theorem lowerJac_eq_psiDeriv7_mul [Infinite K] {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (ℓ : Fin 4) (j : Fin 7) :
    d.lowerJac ℓ j =
      (aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p) /
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.C_p ^ 2) *
        pderivFrac (ParityPencilData.evenCoord7 j) (solCoord P ⟨11 + ℓ.val, by omega⟩) := by
  rw [ParityPencilData.lowerJac, ParityPencilData.lowerPhi,
    d.phiCube_eq_psiCube hirr hMA hvars hGA ⟨ℓ.val, by omega⟩,
    pderivFrac_psiCube_eq d hirr hMA hvars hGA ⟨ℓ.val, by omega⟩ (ParityPencilData.evenCoord7 j)]
  rw [Finset.sum_eq_single (7 : Fin 8)]
  · congr 1
    fin_cases ℓ <;> rfl
  · intro s hs hs7
    have hzero : pderivFrac (ParityPencilData.evenCoord7 j) (cubeRestrict P ⟨ℓ.val, by omega⟩ s) = 0 := by
      rw [cubeRestrict_lower_ne_seven P ℓ hs7, pderivFrac_toRat, pderiv_X, Pi.single_apply]
      have hne : faceMap ℓ s ≠ ParityPencilData.evenCoord7 j := by
        have hso : s = 1 ∨ s = 2 ∨ s = 3 := by
          have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl | rfl <;> tauto
        have hfm : (faceMap ℓ s).val ∈ ({1, 2, 3, 4} : Finset ℕ) := by
          rcases hso with rfl | rfl | rfl <;> fin_cases ℓ <;> decide
        have hev : (ParityPencilData.evenCoord7 j).val ∉ ({1, 2, 3, 4} : Finset ℕ) := by
          fin_cases j <;> decide
        intro heq; exact hev (heq ▸ hfm)
      rw [ite_eq_right hne, toRat_zero]
    rw [hzero, mul_zero]
  · intro h; exact absurd (by decide : (7 : Fin 8) ∈ oddSlots) h

private theorem det_block_lower_fin8 {F : Type*} [Field F]
    (M : Matrix (Fin 8) (Fin 8) F)
    (h11 : ∀ i j : Fin 4, M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = if i = j then 1 else 0)
    (h12 : ∀ i j : Fin 4, M ⟨i.val, by omega⟩ ⟨4 + j.val, by omega⟩ = 0) :
    M.det = (Matrix.of fun i j : Fin 4 ↦ M ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩).det := by
  let e : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  have hdet : M.det = (M.submatrix e e).det := by
    have h1 := Matrix.det_reindex_self e.symm M
    simp []
  rw [hdet]
  have hblocks : M.submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) F) 0
        (fun i j ↦ M (e (Sum.inr i)) (e (Sum.inl j)))
        (Matrix.of fun i j : Fin 4 ↦ M ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩) := by
    have hl : ∀ i : Fin 4, e (Sum.inl i) = ⟨i.val, by omega⟩ := fun i ↦ rfl
    have hr : ∀ i : Fin 4, e (Sum.inr i) = ⟨4 + i.val, by omega⟩ := fun i ↦ by fin_cases i <;> rfl
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · simp only [Matrix.submatrix_apply, hl]
      exact h11 r c
    · simp only [Matrix.submatrix_apply, hl, hr]
      exact h12 r c
    · rfl
    · simp only [Matrix.submatrix_apply, hr]; rfl
  rw [hblocks]
  simpa using Matrix.det_fromBlocks_zero₁₂ (1 : Matrix (Fin 4) (Fin 4) F)
    (fun i j ↦ M (e (Sum.inr i)) (e (Sum.inl j)))
    (Matrix.of fun i j : Fin 4 ↦ M ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩)

/-- **Algebraic independence of `oddTuple` under `IsLowerRank4 d`**: if the 4 lower-cube
gradients are linearly independent, then `(x₁, x₂, x₃, x₄, w₄, w₃, w₂, w₁)` are algebraically
independent over `K`! -/
theorem aeval_oddTuple_injective_of_isLowerRank4 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4) :
    Function.Injective (aeval (oddTuple P) : MvPolynomial (Fin 8) K → RatF (Fin 11) K) := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let Wmat : Matrix (Fin 4) (Fin 7) (RatF (Fin 11) K) :=
    fun ℓ j ↦ pderivFrac (ParityPencilData.evenCoord7 j) (solCoord P ⟨11 + ℓ.val, by omega⟩)
  let psi7 : Fin 4 → RatF (Fin 11) K := fun ℓ ↦
    aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p) /
      aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.C_p ^ 2
  have hpsi7_ne : ∀ ℓ : Fin 4, psi7 ℓ ≠ 0 := fun ℓ ↦
    div_ne_zero (aeval_wronskian_odd_seven_ne_zero d hirr hMA hvars hGA ⟨ℓ.val, by omega⟩)
      (pow_ne_zero 2 (d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA ⟨ℓ.val, by omega⟩))
  have hW_ind : ∀ lam : Fin 4 → RatF (Fin 11) K,
      (∀ j : Fin 7, ∑ ℓ : Fin 4, lam ℓ * Wmat ℓ j = 0) → lam = 0 := by
    intro lam hsum
    by_contra hne
    have hex : ∃ ℓ : Fin 4, lam ℓ / psi7 ℓ ≠ 0 := by
      have : ∃ ℓ : Fin 4, lam ℓ ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨ℓ, hℓ⟩ := this
      exact ⟨ℓ, div_ne_zero hℓ (hpsi7_ne ℓ)⟩
    apply hr4
    refine ⟨fun ℓ ↦ lam ℓ / psi7 ℓ, hex, fun j ↦ ?_⟩
    have hlj : ∀ ℓ : Fin 4, (lam ℓ / psi7 ℓ) * d.lowerJac ℓ j = lam ℓ * Wmat ℓ j := fun ℓ ↦ by
      rw [lowerJac_eq_psiDeriv7_mul d hirr hMA hvars hGA ℓ j]
      change (lam ℓ / psi7 ℓ) * (psi7 ℓ * Wmat ℓ j) = lam ℓ * Wmat ℓ j
      have hp := hpsi7_ne ℓ
      field_simp
    simp_rw [hlj]
    exact hsum j
  obtain ⟨cols4, hdet4⟩ := exists_submatrix_det_ne_zero_of_row_indep Wmat hW_ind
  let cols : Fin 8 → Fin 11 := fun k ↦
    if h : k.val < 4 then ⟨1 + k.val, by omega⟩ else ParityPencilData.evenCoord7 (cols4 ⟨k.val - 4, by omega⟩)
  refine aeval_injective_of_jac_det_ne_zero (oddTuple P) cols ?_
  have hev_not : ∀ (r : Fin 4) (j : Fin 7),
      (⟨1 + r.val, by omega⟩ : Fin 11) ≠ ParityPencilData.evenCoord7 j := by decide
  have hodd_lo : ∀ r : Fin 4, oddTuple P ⟨r.val, by omega⟩ = toRat (X ⟨1 + r.val, by omega⟩) := by
    intro r; fin_cases r <;> rfl
  have hodd_hi : ∀ r : Fin 4, oddTuple P ⟨4 + r.val, by omega⟩ = solCoord P ⟨11 + r.val, by omega⟩ := by
    intro r; fin_cases r <;> rfl
  have hcol_lo : ∀ c : Fin 4, cols ⟨c.val, by omega⟩ = ⟨1 + c.val, by omega⟩ := fun c ↦ by
    simp only [cols]
    split_ifs with h
    · rfl
    · exact absurd c.isLt h
  have hcol_hi : ∀ c : Fin 4, cols ⟨4 + c.val, by omega⟩ = ParityPencilData.evenCoord7 (cols4 c) := fun c ↦ by
    simp only [cols]
    split_ifs with h
    · omega
    · congr 2; ext; simp
  rw [det_block_lower_fin8]
  · have hsub : (Matrix.of fun i j : Fin 4 ↦
        (Matrix.of fun r c : Fin 8 ↦ pderivFrac (cols c) (oddTuple P r))
          ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩) = Wmat.submatrix id cols4 := by
      ext i j; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, hodd_hi, hcol_hi]; rfl
    rwa [hsub]
  · intro i j
    simp only [Matrix.of_apply, hodd_lo, hcol_lo, pderivFrac_toRat, pderiv_X, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨1 + i.val, by omega⟩ : Fin 11) ≠ ⟨1 + j.val, by omega⟩ := fun h ↦ by
        apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right hne, ite_eq_right hij,
        toRat_zero]
  · intro i j
    simp only [Matrix.of_apply, hodd_lo, hcol_hi, pderivFrac_toRat, pderiv_X, Pi.single_apply]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hev_not i (cols4 j))), toRat_zero]

/-! ## 4. Theorem 2.1(a): `finrank (ker evenJac) = 3` -/

/-- A field homomorphism `f : F →+* L` preserves matrix rank `(M.map f).rank = M.rank`. -/
theorem rank_map_eq_of_ringHom {F L : Type*} [Field F] [Field L] {m n : ℕ}
    (f : F →+* L) (M : Matrix (Fin m) (Fin n) F) :
    (M.map f).rank = M.rank := by
  classical
  -- Step 1: `M.rank ≤ (M.map f).rank` by extracting an `r × r` invertible submatrix of `M`.
  let r := M.rank
  have hle1 : r ≤ (M.map f).rank := by
    -- Choose `r` linearly independent rows of `M` (from `range M.transpose.mulVecLin`).
    let rowVec : Fin m → (Fin n → F) := fun i j ↦ M i j
    have hspan_row : Submodule.span F (Set.range rowVec) = LinearMap.range M.transpose.mulVecLin := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        ext j; simp [rowVec]
      · rintro _ ⟨v, rfl⟩
        have hv : M.transpose.mulVecLin v = ∑ i : Fin m, v i • rowVec i := by
          ext j; simp [Matrix.vecMul, dotProduct, rowVec, Finset.sum_apply, mul_comm]
        rw [hv]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range rowVec)
    have hfin : s.Finite := (Set.finite_range rowVec).subset hs_sub
    let _ : Fintype s := hfin.fintype
    have hcard : Fintype.card s = r := by
      have h1 := finrank_span_eq_card hs_li
      rw [Subtype.range_coe, hs_span, hspan_row] at h1
      change M.transpose.rank = Fintype.card s at h1
      rw [Matrix.rank_transpose] at h1
      exact h1.symm
    let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    have hrow_ex : ∀ a : Fin r, ∃ i : Fin m, rowVec i = (e a).1 := fun a ↦ hs_sub (e a).2
    let rows : Fin r → Fin m := fun a ↦ (hrow_ex a).choose
    have hrows_eq : ∀ a : Fin r, rowVec (rows a) = (e a).1 := fun a ↦ (hrow_ex a).choose_spec
    let Msub : Matrix (Fin r) (Fin n) F := M.submatrix rows id
    have hMsub_ind : ∀ lam : Fin r → F, (∀ j : Fin n, ∑ a : Fin r, lam a * Msub a j = 0) → lam = 0 := by
      intro lam hsum
      have hli : LinearIndependent F (fun a : Fin r ↦ rowVec (rows a)) := by
        have hc : (fun a : Fin r ↦ rowVec (rows a)) = (fun x : s ↦ (x : Fin n → F)) ∘ e :=
          funext hrows_eq
        rw [hc]; exact hs_li.comp e e.injective
      rw [Fintype.linearIndependent_iff] at hli
      ext a
      exact hli lam (by ext j; simpa [Finset.sum_apply, Msub, rowVec, smul_eq_mul] using hsum j) a
    obtain ⟨cols, hdet⟩ := exists_submatrix_det_ne_zero_of_row_indep Msub hMsub_ind
    have hdetL : (((M.map f).submatrix rows cols)).det ≠ 0 := by
      have hm : (M.map f).submatrix rows cols = f.mapMatrix (Msub.submatrix id cols) := by
        ext a b; rfl
      rw [hm, ← RingHom.map_det]
      exact (map_ne_zero_iff f f.injective).mpr hdet
    -- Now the `r` columns `cols` of `M.map f` are linearly independent in `range (M.map f).mulVecLin`!
    let vL : Fin r → (Fin m → L) := fun b i ↦ (M.map f) i (cols b)
    have hvL_li : LinearIndependent L vL := by
      rw [Fintype.linearIndependent_iff]
      intro lam hsum
      have hmul : ((M.map f).submatrix rows cols) *ᵥ lam = 0 := by
        ext a
        have ha := congrFun hsum (rows a)
        simpa [Matrix.mulVec, dotProduct, vL, Finset.sum_apply, mul_comm] using ha
      have h0 : lam = 0 := by
        have h2 := congrArg (((M.map f).submatrix rows cols)⁻¹ *ᵥ ·) hmul
        rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetL), one_mulVec,
          mulVec_zero] at h2
        exact h2
      exact fun b ↦ congrFun h0 b
    have hvL_sub : Submodule.span L (Set.range vL) ≤ LinearMap.range (M.map f).mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩
      refine ⟨Pi.single (cols b) 1, ?_⟩
      ext i; simp [Matrix.mulVec, dotProduct, vL, Pi.single_apply]
    calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = Module.finrank L (Submodule.span L (Set.range vL)) := (finrank_span_eq_card hvL_li).symm
      _ ≤ (M.map f).rank := Submodule.finrank_mono hvL_sub
  -- Step 2: `(M.map f).rank ≤ M.rank`, i.e., `finrank (ker M) ≤ finrank (ker (M.map f))`!
  have hle2 : (M.map f).rank ≤ r := by
    let K_F := LinearMap.ker M.mulVecLin
    let K_L := LinearMap.ker (M.map f).mulVecLin
    let k := Module.finrank F K_F
    let b : Module.Basis (Fin k) F K_F := Module.finBasis F K_F
    -- Extract a `k × k` invertible submatrix of `b` to show `f ∘ b` is `L`-linearly independent!
    let R : Matrix (Fin k) (Fin n) F := Matrix.of fun a j ↦ (b a).1 j
    have hR_ind : ∀ lam : Fin k → F, (∀ j : Fin n, ∑ a : Fin k, lam a * R a j = 0) → lam = 0 := by
      intro lam hsum
      have hli : LinearIndependent F (fun a : Fin k ↦ (b a).1) :=
        b.linearIndependent.map' K_F.subtype (Submodule.ker_subtype K_F)
      rw [Fintype.linearIndependent_iff] at hli
      ext a; exact hli lam (by ext j; simpa [Finset.sum_apply, R, smul_eq_mul] using hsum j) a
    obtain ⟨cols, hdet⟩ := exists_submatrix_det_ne_zero_of_row_indep R hR_ind
    let vL : Fin k → (Fin n → L) := fun a j ↦ f ((b a).1 j)
    have hvL_mem : ∀ a : Fin k, vL a ∈ K_L := fun a ↦ by
      rw [LinearMap.mem_ker]
      ext i
      have hi : (M *ᵥ (b a).1) i = 0 := congrFun (b a).2 i
      have hmap := congrArg f hi
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero] at hmap
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, vL] using hmap
    have hvL_li : LinearIndependent L vL := by
      rw [Fintype.linearIndependent_iff]
      intro lam hsum
      have hdetL : ((R.submatrix id cols).map f).transpose.det ≠ 0 := by
        rw [det_transpose, show (R.submatrix id cols).map f = f.mapMatrix (R.submatrix id cols) from rfl,
          ← RingHom.map_det]
        exact (map_ne_zero_iff f f.injective).mpr hdet
      have hmul : ((R.submatrix id cols).map f).transpose *ᵥ lam = 0 := by
        ext c
        have hc := congrFun hsum (cols c)
        simpa [Matrix.mulVec, dotProduct, vL, R, Finset.sum_apply, mul_comm] using hc
      have h0 : lam = 0 := by
        have h2 := congrArg (((R.submatrix id cols).map f).transpose⁻¹ *ᵥ ·) hmul
        rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetL), one_mulVec,
          mulVec_zero] at h2
        exact h2
      exact fun a ↦ congrFun h0 a
    have hk_le : k ≤ Module.finrank L K_L := by
      calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
        _ = Module.finrank L (Submodule.span L (Set.range vL)) := (finrank_span_eq_card hvL_li).symm
        _ ≤ Module.finrank L K_L := Submodule.finrank_mono (by
            rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact hvL_mem a)
    have hrkF := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hrkL := LinearMap.finrank_range_add_finrank_ker (M.map f).mulVecLin
    rw [Module.finrank_fin_fun] at hrkF hrkL
    change r + k = n at hrkF
    change (M.map f).rank + Module.finrank L K_L = n at hrkL
    omega
  exact le_antisymm hle2 hle1

/-- The 4 even-vertex indices (in `Fin 8` ordering `x₀, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄, T`)
appearing on cube `c : Fin 8`. -/
def evenCubeSlot : Fin 8 → Fin 4 → Fin 8 :=
  ![![0, 1, 2, 4], ![0, 1, 3, 5], ![0, 2, 3, 6], ![0, 4, 5, 6],
    ![1, 2, 3, 7], ![1, 4, 5, 7], ![2, 4, 6, 7], ![3, 5, 6, 7]]

/-- The 4 odd-vertex indices (in `Fin 8` ordering `x₁, x₂, x₃, x₄, w₄, w₃, w₂, w₁`)
appearing on cube `c : Fin 8`. -/
def oddCubeSlot : Fin 8 → Fin 4 → Fin 8 :=
  ![![0, 1, 2, 4], ![0, 1, 3, 5], ![0, 2, 3, 6], ![1, 2, 3, 7],
    ![0, 4, 5, 6], ![1, 4, 5, 7], ![2, 4, 6, 7], ![3, 5, 6, 7]]

/-- Variable-renaming map embedding the 4 even slots (for `c < 4`) or 4 odd slots (for `c ≥ 4`)
into the 8 even vertices `Fin 8`. -/
def evenCubeMap (c : Fin 8) : Fin 8 → Fin 8 :=
  if c.val < 4 then
    fun s ↦ if s = 0 then evenCubeSlot c 0 else if s = 4 then evenCubeSlot c 1
      else if s = 5 then evenCubeSlot c 2 else if s = 6 then evenCubeSlot c 3 else 0
  else
    fun s ↦ if s = 1 then evenCubeSlot c 0 else if s = 2 then evenCubeSlot c 1
      else if s = 3 then evenCubeSlot c 2 else if s = 7 then evenCubeSlot c 3 else 0

/-- Variable-renaming map embedding the 4 odd slots (for `c < 4`) or 4 even slots (for `c ≥ 4`)
into the 8 odd vertices `Fin 8`. -/
def oddCubeMap (c : Fin 8) : Fin 8 → Fin 8 :=
  if c.val < 4 then
    fun s ↦ if s = 1 then oddCubeSlot c 0 else if s = 2 then oddCubeSlot c 1
      else if s = 3 then oddCubeSlot c 2 else if s = 7 then oddCubeSlot c 3 else 0
  else
    fun s ↦ if s = 0 then oddCubeSlot c 0 else if s = 4 then oddCubeSlot c 1
      else if s = 5 then oddCubeSlot c 2 else if s = 6 then oddCubeSlot c 3 else 0

/-- The 8 parity-split rational functions `F_c ∈ RatF (Fin 8) K` in the 8 even coordinates. -/
def evenCubeFun {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) (c : Fin 8) : RatF (Fin 8) K :=
  if c.val < 4 then
    toRat (rename (evenCubeMap c) d.A) / toRat (rename (evenCubeMap c) d.B)
  else
    toRat (rename (evenCubeMap c) d.D) / toRat (rename (evenCubeMap c) d.C_p)

/-- The 8 parity-split rational functions `G_c ∈ RatF (Fin 8) K` in the 8 odd coordinates. -/
def oddCubeFun {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) (c : Fin 8) : RatF (Fin 8) K :=
  if c.val < 4 then
    toRat (rename (oddCubeMap c) d.D) / toRat (rename (oddCubeMap c) d.C_p)
  else
    toRat (rename (oddCubeMap c) d.A) / toRat (rename (oddCubeMap c) d.B)

/-- The `8 × 8` parity-split Jacobian `J_F` of `evenCubeFun d` over `RatF (Fin 8) K`. -/
def evenJac {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) :
    Matrix (Fin 8) (Fin 8) (RatF (Fin 8) K) :=
  fun c j ↦ pderivFrac j (evenCubeFun d c)

private theorem evenCubeMap_lo_ne_seven :
    ∀ (ℓ : Fin 4) (s : Fin 8), s ∈ evenSlots → evenCubeMap ⟨ℓ.val, by omega⟩ s ≠ 7 := by
  decide

private theorem evenCoord7_ne_odd4 :
    ∀ (j : Fin 7) (j0 : Fin 4), ParityPencilData.evenCoord7 j ≠ ⟨1 + j0.val, by omega⟩ := by
  decide

private theorem evenCoord7_injective : Function.Injective ParityPencilData.evenCoord7 := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

set_option maxHeartbeats 600000 in
/-- **Theorem 2.1(a)**: if `IsLowerRank4 d` and `T = solCoord P 15` depends on some `x_j`
(`j : Fin 4`), then the `8 × 8` parity-split Jacobian `evenJac d` over `RatF (Fin 8) K` has
`finrank (ker evenJac) = 3` (equivalently `rank = 5`)! -/
theorem finrank_ker_evenJac_eq_three [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    {j0 : Fin 4} (hj0 : pderivFrac ⟨1 + j0.val, by omega⟩ (solCoord P 15) ≠ 0) :
    Module.finrank (RatF (Fin 8) K) (LinearMap.ker (evenJac d).mulVecLin) = 3 := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hinjE := aeval_evenTuple_injective hj0
  have hinjO := aeval_oddTuple_injective_of_isLowerRank4 d hirr hMA hvars hGA hr4
  let embE := liftRatEmb (evenTuple P) hinjE
  let embO := liftRatEmb (oddTuple P) hinjO
  -- Verify `embE (evenCubeFun d c) = embO (oddCubeFun d c)` for all `c : Fin 8`!
  have heven_eq : ∀ c : Fin 8, embE (evenCubeFun d c) = if c.val < 4 then d.phiCube c else d.psiCube c := by
    intro c
    have hmatch_lo : c.val < 4 → ∀ s ∈ evenSlots, evenTuple P (evenCubeMap c s) = cubeRestrict P c s := by
      intro hc s hs
      fin_cases c <;> first
        | (have : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
              have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
           rcases this with rfl | rfl | rfl | rfl <;> rfl)
        | (exfalso; simp at hc)
    have hmatch_up : ¬ c.val < 4 → ∀ s ∈ oddSlots, evenTuple P (evenCubeMap c s) = cubeRestrict P c s := by
      intro hc s hs
      fin_cases c <;> first
        | (exfalso; exact hc (by decide))
        | (have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by
              have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hs; simp at this; tauto
           rcases this with rfl | rfl | rfl | rfl <;> rfl)
    unfold evenCubeFun
    split_ifs with hc
    · simp only [embE, map_div₀, liftRatEmb_toRat, aeval_rename, ParityPencilData.phiCube]
      congr 1
      · exact aeval_congr_vars fun s hs ↦ hmatch_lo hc s (d.hA_vars hs)
      · exact aeval_congr_vars fun s hs ↦ hmatch_lo hc s (d.hB_vars hs)
    · simp only [embE, map_div₀, liftRatEmb_toRat, aeval_rename, ParityPencilData.psiCube]
      congr 1
      · exact aeval_congr_vars fun s hs ↦ hmatch_up hc s (d.hD_vars hs)
      · exact aeval_congr_vars fun s hs ↦ hmatch_up hc s (d.hC_vars hs)
  have hodd_eq : ∀ c : Fin 8, embO (oddCubeFun d c) = if c.val < 4 then d.psiCube c else d.phiCube c := by
    intro c
    have hmatch_lo : c.val < 4 → ∀ s ∈ oddSlots, oddTuple P (oddCubeMap c s) = cubeRestrict P c s := by
      intro hc s hs
      fin_cases c <;> first
        | (have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by
              have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hs; simp at this; tauto
           rcases this with rfl | rfl | rfl | rfl <;> rfl)
        | (exfalso; simp at hc)
    have hmatch_up : ¬ c.val < 4 → ∀ s ∈ evenSlots, oddTuple P (oddCubeMap c s) = cubeRestrict P c s := by
      intro hc s hs
      fin_cases c <;> first
        | (exfalso; exact hc (by decide))
        | (have : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
              have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
           rcases this with rfl | rfl | rfl | rfl <;> rfl)
    unfold oddCubeFun
    split_ifs with hc
    · simp only [embO, map_div₀, liftRatEmb_toRat, aeval_rename, ParityPencilData.psiCube]
      congr 1
      · exact aeval_congr_vars fun s hs ↦ hmatch_lo hc s (d.hD_vars hs)
      · exact aeval_congr_vars fun s hs ↦ hmatch_lo hc s (d.hC_vars hs)
    · simp only [embO, map_div₀, liftRatEmb_toRat, aeval_rename, ParityPencilData.phiCube]
      congr 1
      · exact aeval_congr_vars fun s hs ↦ hmatch_up hc s (d.hA_vars hs)
      · exact aeval_congr_vars fun s hs ↦ hmatch_up hc s (d.hB_vars hs)
  have hFG : ∀ c : Fin 8, embE (evenCubeFun d c) = embO (oddCubeFun d c) := fun c ↦ by
    rw [heven_eq c, hodd_eq c]
    split_ifs
    · exact d.phiCube_eq_psiCube hirr hMA hvars hGA c
    · exact (d.phiCube_eq_psiCube hirr hMA hvars hGA c).symm
  -- Differentiating `hFG` gives `JFe * DE = JGe * DO`!
  let JFe : Matrix (Fin 8) (Fin 8) (RatF (Fin 11) K) := (evenJac d).map embE
  let JGe : Matrix (Fin 8) (Fin 8) (RatF (Fin 11) K) :=
    Matrix.of fun c j ↦ embO (pderivFrac j (oddCubeFun d c))
  let DE : Matrix (Fin 8) (Fin 11) (RatF (Fin 11) K) :=
    Matrix.of fun i u ↦ pderivFrac u (evenTuple P i)
  let DO : Matrix (Fin 8) (Fin 11) (RatF (Fin 11) K) :=
    Matrix.of fun i u ↦ pderivFrac u (oddTuple P i)
  have hchain : JFe * DE = JGe * DO := by
    ext c u
    simp only [Matrix.mul_apply, JFe, JGe, DE, DO, Matrix.map_apply, evenJac, Matrix.of_apply]
    have h1 := congrArg (pderivFrac u) (hFG c)
    rw [pderivFrac_liftRatEmb, pderivFrac_liftRatEmb] at h1
    exact h1
  -- Step 1: `finrank (ker DO) = 3` (since `DO` has rank `8`, from `aeval_oddTuple_injective` / `lowerJac`).
  -- Even simpler: `DO.rank = 8` because its rows are linearly independent!
  have hDO_rank : DO.rank = 8 := by
    have hDO_ind : ∀ lam : Fin 8 → RatF (Fin 11) K,
        (∀ u : Fin 11, ∑ i : Fin 8, lam i * DO i u = 0) → lam = 0 := by
      intro lam hsum
      have hev_not : ∀ (r : Fin 4) (j : Fin 7),
          (⟨1 + r.val, by omega⟩ : Fin 11) ≠ ParityPencilData.evenCoord7 j := by decide
      let psi7 : Fin 4 → RatF (Fin 11) K := fun ℓ ↦
        aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p) /
          aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.C_p ^ 2
      have hpsi7_ne : ∀ ℓ : Fin 4, psi7 ℓ ≠ 0 := fun ℓ ↦
        div_ne_zero (aeval_wronskian_odd_seven_ne_zero d hirr hMA hvars hGA ⟨ℓ.val, by omega⟩)
          (pow_ne_zero 2 (d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA ⟨ℓ.val, by omega⟩))
      have hlam_hi : ∀ ℓ : Fin 4, lam ⟨4 + ℓ.val, by omega⟩ = 0 := by
        by_contra hne; push Not at hne
        obtain ⟨ℓ0, hℓ0⟩ := hne
        apply hr4
        refine ⟨fun ℓ ↦ lam ⟨4 + ℓ.val, by omega⟩ / psi7 ℓ, ⟨ℓ0, div_ne_zero hℓ0 (hpsi7_ne ℓ0)⟩, fun j ↦ ?_⟩
        have hj := hsum (ParityPencilData.evenCoord7 j)
        rw [Fin.sum_univ_eight] at hj
        have hz0 : DO 0 (ParityPencilData.evenCoord7 j) = 0 := by
          change pderivFrac (ParityPencilData.evenCoord7 j) (toRat (X 1 : MvPolynomial (Fin 11) K)) = 0
          rw [pderivFrac_toRat, pderiv_X, Pi.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (show (1 : Fin 11) ≠ ParityPencilData.evenCoord7 j from hev_not 0 j)), toRat_zero]
        have hz1 : DO 1 (ParityPencilData.evenCoord7 j) = 0 := by
          change pderivFrac (ParityPencilData.evenCoord7 j) (toRat (X 2 : MvPolynomial (Fin 11) K)) = 0
          rw [pderivFrac_toRat, pderiv_X, Pi.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (show (2 : Fin 11) ≠ ParityPencilData.evenCoord7 j from hev_not 1 j)), toRat_zero]
        have hz2 : DO 2 (ParityPencilData.evenCoord7 j) = 0 := by
          change pderivFrac (ParityPencilData.evenCoord7 j) (toRat (X 3 : MvPolynomial (Fin 11) K)) = 0
          rw [pderivFrac_toRat, pderiv_X, Pi.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (show (3 : Fin 11) ≠ ParityPencilData.evenCoord7 j from hev_not 2 j)), toRat_zero]
        have hz3 : DO 3 (ParityPencilData.evenCoord7 j) = 0 := by
          change pderivFrac (ParityPencilData.evenCoord7 j) (toRat (X 4 : MvPolynomial (Fin 11) K)) = 0
          rw [pderivFrac_toRat, pderiv_X, Pi.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (show (4 : Fin 11) ≠ ParityPencilData.evenCoord7 j from hev_not 3 j)), toRat_zero]
        rw [hz0, hz1, hz2, hz3] at hj
        simp only [mul_zero, zero_add] at hj
        have hlj : ∀ ℓ : Fin 4, (lam ⟨4 + ℓ.val, by omega⟩ / psi7 ℓ) * d.lowerJac ℓ j =
            lam ⟨4 + ℓ.val, by omega⟩ * DO ⟨4 + ℓ.val, by omega⟩ (ParityPencilData.evenCoord7 j) := fun ℓ ↦ by
          rw [lowerJac_eq_psiDeriv7_mul d hirr hMA hvars hGA ℓ j]
          have hDO_eq : DO ⟨4 + ℓ.val, by omega⟩ (ParityPencilData.evenCoord7 j) =
              pderivFrac (ParityPencilData.evenCoord7 j) (solCoord P ⟨11 + ℓ.val, by omega⟩) := by
            fin_cases ℓ <;> rfl
          rw [hDO_eq]
          change (lam ⟨4 + ℓ.val, by omega⟩ / psi7 ℓ) * (psi7 ℓ * _) = _
          have hp := hpsi7_ne ℓ
          field_simp
        rw [Fin.sum_univ_four]
        simp_rw [hlj]
        exact hj
      have hlam_lo : ∀ r : Fin 4, lam ⟨r.val, by omega⟩ = 0 := fun r ↦ by
        have hr := hsum ⟨1 + r.val, by omega⟩
        rw [Fin.sum_univ_eight] at hr
        have h4 := hlam_hi 0; have h5 := hlam_hi 1; have h6 := hlam_hi 2; have h7 := hlam_hi 3
        change lam 0 * DO 0 _ + lam 1 * DO 1 _ + lam 2 * DO 2 _ + lam 3 * DO 3 _ +
          lam ⟨4 + (0 : Fin 4).val, by omega⟩ * DO 4 _ + lam ⟨4 + (1 : Fin 4).val, by omega⟩ * DO 5 _ +
          lam ⟨4 + (2 : Fin 4).val, by omega⟩ * DO 6 _ + lam ⟨4 + (3 : Fin 4).val, by omega⟩ * DO 7 _ = 0 at hr
        rw [h4, h5, h6, h7] at hr
        simp only [zero_mul, add_zero] at hr
        have hDO_unit : ∀ s : Fin 4, DO ⟨s.val, by omega⟩ ⟨1 + r.val, by omega⟩ = if s = r then 1 else 0 := fun s ↦ by
          have hs : oddTuple P ⟨s.val, by omega⟩ = toRat (X ⟨1 + s.val, by omega⟩) := by
            fin_cases s <;> rfl
          change pderivFrac ⟨1 + r.val, by omega⟩ (oddTuple P ⟨s.val, by omega⟩) = _
          rw [hs, pderivFrac_toRat, pderiv_X, Pi.single_apply]
          by_cases hsr : s = r
          · subst hsr; simp
          · have hne : (⟨1 + s.val, by omega⟩ : Fin 11) ≠ ⟨1 + r.val, by omega⟩ := fun h ↦
              hsr (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            rw [ite_eq_right hne, ite_eq_right hsr,
              toRat_zero]
        have h0 := hDO_unit 0; have h1 := hDO_unit 1; have h2 := hDO_unit 2; have h3 := hDO_unit 3
        fin_cases r <;> simp_all
      ext i; fin_cases i
      · exact hlam_lo 0
      · exact hlam_lo 1
      · exact hlam_lo 2
      · exact hlam_lo 3
      · exact hlam_hi 0
      · exact hlam_hi 1
      · exact hlam_hi 2
      · exact hlam_hi 3
    have hinjT : Function.Injective DO.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro lam hlam; apply hDO_ind lam; intro u
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using congrFun hlam u
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinjT,
      Module.finrank_fin_fun]
  have hkerDO : Module.finrank (RatF (Fin 11) K) (LinearMap.ker DO.mulVecLin) = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker DO.mulVecLin
    rw [Module.finrank_fin_fun] at h
    change DO.rank + Module.finrank (RatF (Fin 11) K) (LinearMap.ker DO.mulVecLin) = 11 at h
    omega
  -- Step 2: `ker DO ⊓ ker DE = ⊥`, so `DE` embeds `ker DO` into `ker JFe`, giving `3 ≤ finrank (ker JFe)`!
  have hdisj : LinearMap.ker DO.mulVecLin ⊓ LinearMap.ker DE.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w ⟨hwO, hwE⟩
    ext u
    have hE_eq : ∀ i : Fin 7, w (ParityPencilData.evenCoord7 i) = 0 := fun i ↦ by
      have hi := congrFun hwE ⟨i.val, by omega⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, DE, Matrix.of_apply,
        Pi.zero_apply] at hi
      have hev : evenTuple P ⟨i.val, by omega⟩ = toRat (X (ParityPencilData.evenCoord7 i)) := by
        fin_cases i <;> rfl
      rw [hev] at hi
      have hsum : ∑ x : Fin 11, pderivFrac x (toRat (X (ParityPencilData.evenCoord7 i) : MvPolynomial (Fin 11) K)) * w x =
          w (ParityPencilData.evenCoord7 i) := by
        rw [Finset.sum_eq_single (ParityPencilData.evenCoord7 i)]
        · simp [pderivFrac_toRat, pderiv_X]
        · intro x _ hx
          rw [pderivFrac_toRat, pderiv_X, Pi.single_apply, ite_eq_right (Ne.symm hx),
            toRat_zero, zero_mul]
        · intro h; exact absurd (mem_univ _) h
      rwa [hsum] at hi
    have hO_eq : ∀ r : Fin 4, w ⟨1 + r.val, by omega⟩ = 0 := fun r ↦ by
      have hr := congrFun hwO ⟨r.val, by omega⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, DO, Matrix.of_apply,
        Pi.zero_apply] at hr
      have hod : oddTuple P ⟨r.val, by omega⟩ = toRat (X ⟨1 + r.val, by omega⟩) := by
        fin_cases r <;> rfl
      rw [hod] at hr
      have hsum : ∑ x : Fin 11, pderivFrac x (toRat (X (⟨1 + r.val, by omega⟩ : Fin 11) : MvPolynomial (Fin 11) K)) * w x =
          w ⟨1 + r.val, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨1 + r.val, by omega⟩]
        · simp [pderivFrac_toRat, pderiv_X]
        · intro x _ hx
          rw [pderivFrac_toRat, pderiv_X, Pi.single_apply, ite_eq_right (Ne.symm hx),
            toRat_zero, zero_mul]
        · intro h; exact absurd (mem_univ _) h
      rwa [hsum] at hr
    fin_cases u
    · exact hE_eq 0
    · exact hO_eq 0
    · exact hO_eq 1
    · exact hO_eq 2
    · exact hO_eq 3
    · exact hE_eq 1
    · exact hE_eq 2
    · exact hE_eq 3
    · exact hE_eq 4
    · exact hE_eq 5
    · exact hE_eq 6
  have hge3 : 3 ≤ Module.finrank (RatF (Fin 11) K) (LinearMap.ker JFe.mulVecLin) := by
    let f : LinearMap.ker DO.mulVecLin →ₗ[RatF (Fin 11) K] LinearMap.ker JFe.mulVecLin :=
      { toFun := fun w ↦ ⟨DE.mulVecLin w.1, by
          rw [LinearMap.mem_ker]
          change JFe *ᵥ (DE *ᵥ w.1) = 0
          rw [mulVec_mulVec, hchain, ← mulVec_mulVec]
          have hw : DO *ᵥ w.1 = 0 := w.2
          rw [hw, mulVec_zero]⟩
        map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add DE x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul DE c x.1) }
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      have hwE : w.1 ∈ LinearMap.ker DE.mulVecLin := by
        rw [LinearMap.mem_ker]; exact congrArg Subtype.val hw
      have hw0 : w.1 ∈ (⊥ : Submodule (RatF (Fin 11) K) (Fin 11 → RatF (Fin 11) K)) :=
        hdisj ▸ ⟨w.2, hwE⟩
      exact Subtype.ext ((Submodule.mem_bot (RatF (Fin 11) K)).mp hw0)
    rw [← hkerDO]
    exact LinearMap.finrank_le_finrank_of_injective hf_inj
  -- Step 3: `5 ≤ JFe.rank` (rows `0, 1, 2, 3, 4` of `JFe` are linearly independent!).
  have hge5 : 5 ≤ JFe.rank := by
    let J5 : Matrix (Fin 5) (Fin 8) (RatF (Fin 11) K) :=
      Matrix.of fun r j ↦ JFe ⟨r.val, by omega⟩ j
    have hJ5_ind : ∀ lam : Fin 5 → RatF (Fin 11) K,
        (∀ j : Fin 8, ∑ r : Fin 5, lam r * J5 r j = 0) → lam = 0 := by
      intro lam hsum
      -- First, col `7` of `JFe` is `0` on rows `0..3` and nonzero on row `4` (`Ψ_7(up_0) ≠ 0`), so `lam 4 = 0`!
      have hcol7_lo : ∀ ℓ : Fin 4, JFe ⟨ℓ.val, by omega⟩ 7 = 0 := fun ℓ ↦ by
        simp only [JFe, Matrix.map_apply, evenJac, evenCubeFun]
        rw [ite_eq_left ℓ.isLt]
        have h7A : (7 : Fin 8) ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.A).vars := by
          intro h7; obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h7)
          exact evenCubeMap_lo_ne_seven ℓ s (d.hA_vars hs) heq
        have h7B : (7 : Fin 8) ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.B).vars := by
          intro h7; obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h7)
          exact evenCubeMap_lo_ne_seven ℓ s (d.hB_vars hs) heq
        rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat,
          pderiv_eq_zero_of_notMem_vars h7A, pderiv_eq_zero_of_notMem_vars h7B,
          toRat_zero, zero_mul, mul_zero, sub_self, zero_div, map_zero]
      have hcol7_4 : JFe 4 7 ≠ 0 := by
        -- Differentiate `heven_eq 4 : embE (evenCubeFun d 4) = d.psiCube 4` wrt `u = 1 + j0`!
        let u0 : Fin 11 := ⟨1 + j0.val, by omega⟩
        have h1 := congrArg (pderivFrac u0) (heven_eq 4)
        rw [ite_eq_right_iff.mpr (fun h ↦ by simp at h), pderivFrac_liftRatEmb,
          pderivFrac_psiCube_eq d hirr hMA hvars hGA 4 u0] at h1
        have hev_not0 : ∀ j : Fin 7, ParityPencilData.evenCoord7 j ≠ u0 := fun j ↦
          evenCoord7_ne_odd4 j j0
        have heven_lo0 : ∀ k : Fin 7, evenTuple P ⟨k.val, by omega⟩ = toRat (X (ParityPencilData.evenCoord7 k)) := by
          intro k; fin_cases k <;> rfl
        have hlhs : ∑ i : Fin 8, embE (pderivFrac i (evenCubeFun d 4)) * pderivFrac u0 (evenTuple P i) =
            JFe 4 7 * pderivFrac u0 (solCoord P 15) := by
          rw [Finset.sum_eq_single (7 : Fin 8)]
          · rfl
          · intro i _ hi7
            have hi_lt : i.val < 7 := by omega
            have hi_eq : i = ⟨(⟨i.val, hi_lt⟩ : Fin 7).val, by omega⟩ := Fin.ext rfl
            rw [hi_eq, heven_lo0 ⟨i.val, hi_lt⟩, pderivFrac_toRat, pderiv_X, Pi.single_apply,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (hev_not0 ⟨i.val, hi_lt⟩)), toRat_zero, mul_zero]
          · intro h; exact absurd (mem_univ 7) h
        have hrhs : ∑ s ∈ oddSlots,
            (aeval (cubeRestrict P 4) (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p) /
              aeval (cubeRestrict P 4) d.C_p ^ 2) * pderivFrac u0 (cubeRestrict P 4 s) =
            (aeval (cubeRestrict P 4) (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p) /
              aeval (cubeRestrict P 4) d.C_p ^ 2) * pderivFrac u0 (solCoord P 15) := by
          rw [Finset.sum_eq_single (7 : Fin 8)]
          · rfl
          · intro s hs hs7
            have hso : s = 1 ∨ s = 2 ∨ s = 3 := by
              have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hs
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl <;> tauto
            have hz : pderivFrac u0 (cubeRestrict P 4 s) = 0 := by
              rcases hso with rfl | rfl | rfl
              · change pderivFrac u0 (toRat (X (ParityPencilData.evenCoord7 1))) = 0
                rw [pderivFrac_toRat, pderiv_X, Pi.single_apply,
                  ite_eq_right_iff.mpr (fun h ↦ absurd h (hev_not0 1)), toRat_zero]
              · change pderivFrac u0 (toRat (X (ParityPencilData.evenCoord7 2))) = 0
                rw [pderivFrac_toRat, pderiv_X, Pi.single_apply,
                  ite_eq_right_iff.mpr (fun h ↦ absurd h (hev_not0 2)), toRat_zero]
              · change pderivFrac u0 (toRat (X (ParityPencilData.evenCoord7 3))) = 0
                rw [pderivFrac_toRat, pderiv_X, Pi.single_apply,
                  ite_eq_right_iff.mpr (fun h ↦ absurd h (hev_not0 3)), toRat_zero]
            rw [hz, mul_zero]
          · intro h; exact absurd (by decide : (7 : Fin 8) ∈ oddSlots) h
        rw [hlhs, hrhs] at h1
        have hJ47 := mul_right_cancel₀ hj0 h1
        rw [hJ47]
        exact div_ne_zero (aeval_wronskian_odd_seven_ne_zero d hirr hMA hvars hGA 4)
          (pow_ne_zero 2 (d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA 4))
      have hlam4 : lam 4 = 0 := by
        have h7 := hsum 7
        rw [Fin.sum_univ_five] at h7
        simp only [J5, Matrix.of_apply] at h7
        have h0 : JFe 0 7 = 0 := hcol7_lo 0
        have h1 : JFe 1 7 = 0 := hcol7_lo 1
        have h2 : JFe 2 7 = 0 := hcol7_lo 2
        have h3 : JFe 3 7 = 0 := hcol7_lo 3
        change lam 0 * JFe 0 7 + lam 1 * JFe 1 7 + lam 2 * JFe 2 7 +
          lam 3 * JFe 3 7 + lam 4 * JFe 4 7 = 0 at h7
        rw [h0, h1, h2, h3] at h7
        simp only [mul_zero, add_zero, zero_add] at h7
        exact (mul_eq_zero.mp h7).resolve_right hcol7_4
      -- Next, for `j < 7`, `JFe ℓ j = d.lowerJac ℓ j` (so `IsLowerRank4 d` forces `lam 0..3 = 0`)!
      have heven_lo : ∀ k : Fin 7, evenTuple P ⟨k.val, by omega⟩ = toRat (X (ParityPencilData.evenCoord7 k)) := by
        intro k; fin_cases k <;> rfl
      have hlo_eq : ∀ (ℓ : Fin 4) (j : Fin 7), JFe ⟨ℓ.val, by omega⟩ ⟨j.val, by omega⟩ = d.lowerJac ℓ j := by
        intro ℓ j
        have h1 := congrArg (pderivFrac (ParityPencilData.evenCoord7 j)) (heven_eq ⟨ℓ.val, by omega⟩)
        rw [ite_eq_left ℓ.isLt] at h1
        rw [pderivFrac_liftRatEmb] at h1
        have hsumE : ∑ i : Fin 8, embE (pderivFrac i (evenCubeFun d ⟨ℓ.val, by omega⟩)) *
            pderivFrac (ParityPencilData.evenCoord7 j) (evenTuple P i) =
            JFe ⟨ℓ.val, by omega⟩ ⟨j.val, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
          · rw [heven_lo j, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one]; rfl
          · intro i _ hi
            by_cases hi7 : i.val < 7
            · have hi_eq : i = ⟨(⟨i.val, hi7⟩ : Fin 7).val, by omega⟩ := Fin.ext rfl
              have hne : ParityPencilData.evenCoord7 ⟨i.val, hi7⟩ ≠ ParityPencilData.evenCoord7 j := by
                intro heq
                have hv : i.val = j.val := congrArg Fin.val (evenCoord7_injective heq)
                exact hi (Fin.ext hv)
              rw [hi_eq, heven_lo ⟨i.val, hi7⟩, pderivFrac_toRat, pderiv_X, Pi.single_apply,
                ite_eq_right hne, toRat_zero, mul_zero]
            · have hi7eq : i = 7 := Fin.ext (by omega)
              subst hi7eq
              have hz : embE (pderivFrac 7 (evenCubeFun d ⟨ℓ.val, by omega⟩)) = 0 := hcol7_lo ℓ
              rw [hz, zero_mul]
          · intro h; exact absurd (mem_univ _) h
        rw [← hsumE, h1]; rfl
      have hlam_lo : ∀ ℓ : Fin 4, lam ⟨ℓ.val, by omega⟩ = 0 := by
        by_contra hne
        push Not at hne
        apply hr4
        refine ⟨fun ℓ ↦ lam ⟨ℓ.val, by omega⟩, hne, fun j ↦ ?_⟩
        have hj := hsum ⟨j.val, by omega⟩
        rw [Fin.sum_univ_five] at hj
        simp only [J5, Matrix.of_apply, hlam4, zero_mul, add_zero] at hj
        rw [Fin.sum_univ_four]
        simp only [← hlo_eq]
        exact hj
      ext r; fin_cases r
      · exact hlam_lo 0
      · exact hlam_lo 1
      · exact hlam_lo 2
      · exact hlam_lo 3
      · exact hlam4
    -- `5` linearly independent rows of `JFe` give `5 ≤ JFe.rank`!
    let r5 : Fin 5 → (Fin 8 → RatF (Fin 11) K) := fun r j ↦ J5 r j
    have hr5_li : LinearIndependent (RatF (Fin 11) K) r5 := by
      rw [Fintype.linearIndependent_iff]
      intro lam hsum r
      exact congrFun (hJ5_ind lam fun j ↦ by
        simpa [Finset.sum_apply, r5, smul_eq_mul] using congrFun hsum j) r
    have hr5_le : Submodule.span (RatF (Fin 11) K) (Set.range r5) ≤ LinearMap.range JFe.transpose.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      refine ⟨Pi.single ⟨r.val, by omega⟩ 1, ?_⟩
      ext j; simp [r5, J5]
    calc 5 = Fintype.card (Fin 5) := (Fintype.card_fin 5).symm
      _ = Module.finrank (RatF (Fin 11) K) (Submodule.span (RatF (Fin 11) K) (Set.range r5)) :=
          (finrank_span_eq_card hr5_li).symm
      _ ≤ JFe.transpose.rank := Submodule.finrank_mono hr5_le
      _ = JFe.rank := Matrix.rank_transpose JFe
  -- Combine `rank_map_eq_of_ringHom`, `3 ≤ finrank (ker JFe)`, and `5 ≤ JFe.rank`!
  have hrkL := LinearMap.finrank_range_add_finrank_ker JFe.mulVecLin
  rw [Module.finrank_fin_fun] at hrkL
  change JFe.rank + Module.finrank (RatF (Fin 11) K) (LinearMap.ker JFe.mulVecLin) = 8 at hrkL
  have hrank5 : (evenJac d).rank = 5 := by
    rw [← rank_map_eq_of_ringHom embE (evenJac d)]
    change JFe.rank = 5
    omega
  have hrkF := LinearMap.finrank_range_add_finrank_ker (evenJac d).mulVecLin
  rw [Module.finrank_fin_fun] at hrkF
  change (evenJac d).rank + Module.finrank (RatF (Fin 8) K) (LinearMap.ker (evenJac d).mulVecLin) = 8 at hrkF
  omega

/-! ## 5. The Pivot Lemma (`exists_pivot_space`) -/

/-- If `c₀, c₁, c₂ ∈ RatF (Fin 8) K` do not depend on variable `v` (`pderivFrac v = 0`) and
`c₀ + c₁ X_v + c₂ X_v² = 0` in characteristic `0`, then `c₀ = c₁ = c₂ = 0`. -/
theorem poly_deg2_eq_zero_of_pderivFrac [CharZero K] (v : Fin 8)
    {c0 c1 c2 : RatF (Fin 8) K}
    (h0 : pderivFrac v c0 = 0) (h1 : pderivFrac v c1 = 0) (h2 : pderivFrac v c2 = 0)
    (heq : c0 + c1 * toRat (X v) + c2 * toRat (X v) ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hx : pderivFrac v (toRat (X v : MvPolynomial (Fin 8) K)) = 1 := by
    rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]
  have hx2 : pderivFrac v (toRat (X v : MvPolynomial (Fin 8) K) ^ 2) = 2 * toRat (X v) := by
    rw [sq, pderivFrac_mul, hx]; ring
  have hd1 := congrArg (pderivFrac v) heq
  rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, h0, pderivFrac_mul, h1, hx,
    pderivFrac_mul, h2, hx2] at hd1
  simp only [zero_add, zero_mul, mul_one] at hd1
  have hd2 := congrArg (pderivFrac v) hd1
  rw [pderivFrac_zero, pderivFrac_add, h1, zero_add,
    show c2 * (2 * toRat (X v : MvPolynomial (Fin 8) K)) =
      (algebraMap K (RatF (Fin 8) K) 2 * c2) * toRat (X v) by
        simp only [map_ofNat]; ring,
    pderivFrac_mul, pderivFrac_mul, pderivFrac_C, h2, hx] at hd2
  simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one, map_ofNat] at hd2
  have hc2 : c2 = 0 := (mul_eq_zero.mp hd2).resolve_left (by norm_num)
  rw [hc2, zero_mul, add_zero] at hd1
  rw [hc2, hd1] at heq
  simp only [zero_mul, add_zero] at heq
  exact ⟨heq, hd1, hc2⟩

/-- The 3 edge indices (in `Fin 6` corresponding to `x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄`) of lower face `ℓ`. -/
def edgeSlot : Fin 4 → Fin 3 → Fin 6 :=
  ![![0, 1, 3], ![0, 2, 4], ![1, 2, 5], ![3, 4, 5]]

/-- The 3 edge indices (in `Fin 6` corresponding to `x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄`) of upper star `u`. -/
def starSlot : Fin 4 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![0, 3, 4], ![1, 3, 5], ![2, 4, 5]]

/-- The slot-0 Möbius differential matrix `Ω^{(0)}` evaluated at the 3 edges of lower face `ℓ`
inside `RatF (Fin 8) K`. -/
def omega0At {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) (ℓ : Fin 4) :
    Matrix (Fin 3) (Fin 3) (RatF (Fin 8) K) :=
  fun r k ↦
    -toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) (d.wronskCoeff r k)) /
      toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.delta0)

private theorem evenCubeMap_lo_ne_zero_of_even3 :
    ∀ (ℓ : Fin 4) (s : Fin 8), s ∈ ({4, 5, 6} : Finset (Fin 8)) →
      evenCubeMap ⟨ℓ.val, by omega⟩ s ≠ 0 := by decide

private theorem evenCubeMap_up_ne_zero :
    ∀ (u : Fin 4) (s : Fin 8), s ∈ oddSlots →
      evenCubeMap ⟨4 + u.val, by omega⟩ s ≠ 0 := by decide

private theorem evenCubeMap_lo_inj_on_even :
    ∀ (ℓ : Fin 4) (a b : Fin 8), a ∈ evenSlots → b ∈ evenSlots →
      evenCubeMap ⟨ℓ.val, by omega⟩ a = evenCubeMap ⟨ℓ.val, by omega⟩ b → a = b := by decide

private theorem evenCubeMap_up_inj_on_odd :
    ∀ (u : Fin 4) (a b : Fin 8), a ∈ oddSlots → b ∈ oddSlots →
      evenCubeMap ⟨4 + u.val, by omega⟩ a = evenCubeMap ⟨4 + u.val, by omega⟩ b → a = b := by decide

/-- Helper: `pderivFrac` of a renamed polynomial `Q` whose variables lie in a subset `S` on which
`f` is injective equals the renamed `pderiv` (or `0` outside `f(S)`). -/
theorem pderiv_rename_of_injOn {f : Fin 8 → Fin 8} {S : Finset (Fin 8)}
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    {Q : MvPolynomial (Fin 8) K} (hQ : Q.vars ⊆ S) (j : Fin 8) :
    pderiv j (rename f Q) =
      ∑ s ∈ S, if f s = j then rename f (pderiv s Q) else 0 := by
  have _ := hinj
  classical
  -- Prove by checking `coeff` on every monomial (clean, avoids induction on `Q.vars ⊆ S`)!
  -- Actually, use `as_sum Q`: every monomial `m ∈ Q.support` has `m.support ⊆ S`!
  rw [as_sum Q, map_sum, map_sum]
  simp_rw [map_sum]
  have hswap : ∑ s ∈ S, (if f s = j then ∑ x ∈ Q.support, rename f ((pderiv s) (monomial x (Q.coeff x))) else 0) =
      ∑ x ∈ Q.support, ∑ s ∈ S, if f s = j then rename f ((pderiv s) (monomial x (Q.coeff x))) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : f s = j <;> simp [hs]
  rw [hswap]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmS : ∀ v : Fin 8, m v ≠ 0 → v ∈ S := fun v hv ↦
    hQ ((mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hv⟩)
  -- Expand `monomial m c = C c * ∏ v ∈ S, X v ^ m v`!
  have hmon : monomial m (Q.coeff m) = C (Q.coeff m) * ∏ v ∈ S, X v ^ m v := by
    rw [monomial_eq, Finsupp.prod_of_support_subset _ (fun v hv ↦ hmS v (Finsupp.mem_support_iff.mp hv))
      _ (fun _ _ ↦ pow_zero _)]
  rw [hmon, map_mul, rename_C, map_prod]
  simp only [Derivation.leibniz, smul_eq_mul, pderiv_C]
  -- Now differentiate `∏ v ∈ S, X (f v) ^ m v` wrt `j`:
  have hprod_deriv : ∀ T : Finset (Fin 8), (∀ v ∈ T, v ∈ S) →
      pderiv j (∏ v ∈ T, (X (f v) : MvPolynomial (Fin 8) K) ^ m v) =
        ∑ s ∈ T, if f s = j then
          rename f (pderiv s (∏ v ∈ T, (X v : MvPolynomial (Fin 8) K) ^ m v)) else 0 := by
    intro T hTS
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      have haS : a ∈ S := hTS a (mem_insert_self a T)
      have hTS' : ∀ v ∈ T, v ∈ S := fun v hv ↦ hTS v (mem_insert_of_mem hv)
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, ih hTS',
        Finset.sum_insert ha]
      have ha_deriv : pderiv j ((X (f a) : MvPolynomial (Fin 8) K) ^ m a) =
          if f a = j then rename f (pderiv a ((X a : MvPolynomial (Fin 8) K) ^ m a)) else 0 := by
        rw [Derivation.leibniz_pow, smul_eq_mul, pderiv_X, Pi.single_apply]
        split_ifs with hfa
        · rw [Derivation.leibniz_pow, smul_eq_mul, pderiv_X, Pi.single_eq_same, mul_one, mul_one,
            map_nsmul, map_pow, rename_X]
        · simp
      have hterm_a : rename f (pderiv a ((X a : MvPolynomial (Fin 8) K) ^ m a * ∏ v ∈ T, X v ^ m v)) =
          rename f (pderiv a ((X a : MvPolynomial (Fin 8) K) ^ m a)) * ∏ v ∈ T, X (f v) ^ m v := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have hz : pderiv a (∏ v ∈ T, (X v : MvPolynomial (Fin 8) K) ^ m v) = 0 := by
          apply pderiv_eq_zero_of_notMem_vars
          intro hmem
          have hsub : (∏ v ∈ T, (X v : MvPolynomial (Fin 8) K) ^ m v).vars ⊆ T := by
            clear * -; induction T using Finset.induction_on with
            | empty => simp
            | insert x T hx ihT =>
              rw [Finset.prod_insert hx]
              refine (vars_mul _ _).trans (union_subset ?_ (ihT.trans (Finset.subset_insert x T)))
              exact (vars_pow _ _).trans (by simp [vars_X])
          exact ha (hsub hmem)
        rw [hz, mul_zero, zero_add, map_mul, map_prod]
        simp only [map_pow, rename_X]; ring
      have hterm_T : ∀ s ∈ T, rename f (pderiv s ((X a : MvPolynomial (Fin 8) K) ^ m a * ∏ v ∈ T, X v ^ m v)) =
          X (f a) ^ m a * rename f (pderiv s (∏ v ∈ T, X v ^ m v)) := fun s hs ↦ by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have hsa : s ≠ a := fun h ↦ ha (h ▸ hs)
        have hz : pderiv s ((X a : MvPolynomial (Fin 8) K) ^ m a) = 0 := by
          simp [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne hsa.symm]
        rw [hz, mul_zero, add_zero, map_mul, map_pow, rename_X]
      rw [ha_deriv, hterm_a, Finset.mul_sum]
      have hsum_eq : ∑ x ∈ T, (X (f a) : MvPolynomial (Fin 8) K) ^ m a *
            (if f x = j then rename f (pderiv x (∏ v ∈ T, X v ^ m v)) else 0) =
          ∑ x ∈ T, if f x = j then rename f (pderiv x (X a ^ m a * ∏ v ∈ T, X v ^ m v)) else 0 := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        split_ifs
        · rw [hterm_T s hs]
        · rw [mul_zero]
      rw [hsum_eq]
      split_ifs <;> ring
  have hren_prod : ∀ v ∈ S, rename f ((X v : MvPolynomial (Fin 8) K) ^ m v) = X (f v) ^ m v := fun v _ ↦ by
    rw [map_pow, rename_X]
  rw [Finset.prod_congr rfl hren_prod, hprod_deriv S (fun _ hv ↦ hv)]
  simp only [mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp [map_mul]

private theorem wronskCoeff_vars_subset {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (r k : Fin 3) :
    (d.wronskCoeff r k).vars ⊆ {4, 5, 6} := by
  have hsub : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → (0 : Fin 8) ∉ Q.vars →
      Q.vars ⊆ {4, 5, 6} := fun Q hQ h0 v hv ↦ by
    have hve := hQ hv; have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
    have hfin8 : ∀ w : Fin 8, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by decide
    rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hv0 | exact absurd hve (by decide) | decide
  have ha1 : d.a1.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_pderiv_subset 0 d.A).trans d.hA_vars) (notMem_vars_pderiv_of_deg_le_one (d.hA_MA 0))
  have ha0 : d.a0.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_evalVarZero_subset 0 d.A).trans d.hA_vars) (notMem_vars_evalVarZero 0 d.A)
  have hb1 : d.b1.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_pderiv_subset 0 d.B).trans d.hB_vars) (notMem_vars_pderiv_of_deg_le_one (d.hB_MA 0))
  have hb0 : d.b0.vars ⊆ {4, 5, 6} :=
    hsub _ ((vars_evalVarZero_subset 0 d.B).trans d.hB_vars) (notMem_vars_evalVarZero 0 d.B)
  classical
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hfin3 r with rfl | rfl | rfl <;> simp only [ParityPencilData.wronskCoeff]
  · exact (vars_sub_subset _).trans (union_subset
      ((vars_mul _ _).trans (union_subset hb0 ((vars_pderiv_subset _ _).trans ha0)))
      ((vars_mul _ _).trans (union_subset ha0 ((vars_pderiv_subset _ _).trans hb0))))
  · exact (vars_sub_subset _).trans (union_subset
      ((vars_sub_subset _).trans (union_subset
        ((vars_add_subset _ _).trans (union_subset
          ((vars_mul _ _).trans (union_subset hb1 ((vars_pderiv_subset _ _).trans ha0)))
          ((vars_mul _ _).trans (union_subset hb0 ((vars_pderiv_subset _ _).trans ha1)))))
        ((vars_mul _ _).trans (union_subset ha1 ((vars_pderiv_subset _ _).trans hb0)))))
      ((vars_mul _ _).trans (union_subset ha0 ((vars_pderiv_subset _ _).trans hb1))))
  · exact (vars_sub_subset _).trans (union_subset
      ((vars_mul _ _).trans (union_subset hb1 ((vars_pderiv_subset _ _).trans ha1)))
      ((vars_mul _ _).trans (union_subset ha1 ((vars_pderiv_subset _ _).trans hb1))))

private theorem evenCubeMap_rev_match :
    ∀ (ℓ : Fin 4) (s : Fin 8), s ∈ oddSlots →
      Fin.rev (evenCubeMap ⟨ℓ.val, by omega⟩ (Fin.rev s)) =
        evenCubeMap ⟨7 - ℓ.val, by omega⟩ s := by decide

private theorem evenCubeMap_lo_edgeSlot :
    ∀ (ℓ : Fin 4) (k : Fin 3),
      evenCubeMap ⟨ℓ.val, by omega⟩ (ParityPencilData.evenSlot3 k) =
        ⟨1 + (edgeSlot ℓ k).val, by omega⟩ := by decide

private theorem evenCubeMap_up_starSlot :
    ∀ (u : Fin 4) (k : Fin 3),
      evenCubeMap ⟨4 + u.val, by omega⟩ ⟨1 + k.val, by omega⟩ =
        ⟨1 + (starSlot u k).val, by omega⟩ := by decide

private theorem evenCubeMap_lo_ne_edge_off :
    ∀ (ℓ : Fin 4) (m : Fin 6), (∀ k : Fin 3, edgeSlot ℓ k ≠ m) →
      ∀ s ∈ evenSlots, evenCubeMap ⟨ℓ.val, by omega⟩ s ≠ ⟨1 + m.val, by omega⟩ := by decide

private theorem evenCubeMap_up_ne_star_off :
    ∀ (u : Fin 4) (m : Fin 6), (∀ k : Fin 3, starSlot u k ≠ m) →
      ∀ s ∈ oddSlots, evenCubeMap ⟨4 + u.val, by omega⟩ s ≠ ⟨1 + m.val, by omega⟩ := by decide

private theorem edgeSlot_injective (ℓ : Fin 4) : Function.Injective (edgeSlot ℓ) := by
  intro a b h; fin_cases ℓ <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private theorem starSlot_injective (u : Fin 4) : Function.Injective (starSlot u) := by
  intro a b h; fin_cases u <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private def loEmbMap : Fin 8 → Fin 11 := ![0, 5, 6, 7, 8, 9, 10, 1]

private theorem loEmbMap_injective : Function.Injective loEmbMap := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private theorem loEmbMap_lo (k : Fin 7) : loEmbMap ⟨k.val, by omega⟩ = ParityPencilData.evenCoord7 k := by
  fin_cases k <;> rfl

/-- The 4 lower rows `0..3` of `evenJac d` are linearly independent over `RatF (Fin 8) K`
whenever `d.IsLowerRank4`. (Does not require `hj0` or `GenericAgree`!) -/
theorem lowerRows_evenJac_indep [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hr4 : d.IsLowerRank4) :
    ∀ lam : Fin 4 → RatF (Fin 8) K,
      (∀ j : Fin 8, ∑ ℓ : Fin 4, lam ℓ * evenJac d ⟨ℓ.val, by omega⟩ j = 0) → lam = 0 := by
  have hinj : Function.Injective (MvPolynomial.aeval (R := K) (fun i : Fin 8 ↦ (toRat (X (loEmbMap i)) : RatF (Fin 11) K))) := by
    intro p q hpq
    have hpq' : toRat (rename loEmbMap p) = toRat (rename loEmbMap q) := by
      simpa only [toRat_rename] using hpq
    exact rename_injective loEmbMap loEmbMap_injective (toRat_injective hpq')
  let embL := liftRatEmb (fun i : Fin 8 ↦ (toRat (X (loEmbMap i)) : RatF (Fin 11) K)) hinj
  intro lam hsum
  by_contra hne
  have hex : ∃ ℓ : Fin 4, embL (lam ℓ) ≠ 0 := by
    have : ∃ ℓ : Fin 4, lam ℓ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨ℓ, hℓ⟩ := this
    exact ⟨ℓ, (map_ne_zero_iff embL embL.injective).mpr hℓ⟩
  apply hr4
  refine ⟨fun ℓ ↦ embL (lam ℓ), hex, fun j ↦ ?_⟩
  have hmatch : ∀ ℓ : Fin 4, embL (evenJac d ⟨ℓ.val, by omega⟩ ⟨j.val, by omega⟩) = d.lowerJac ℓ j := by
    intro ℓ
    have hev_lo : embL (evenCubeFun d ⟨ℓ.val, by omega⟩) = d.lowerPhi ℓ := by
      simp only [evenCubeFun, ite_eq_left ℓ.isLt, embL, map_div₀,
        liftRatEmb_toRat, aeval_rename, ParityPencilData.lowerPhi, ParityPencilData.phiCube]
      have hm : ∀ s ∈ evenSlots, toRat (X (loEmbMap (evenCubeMap ⟨ℓ.val, by omega⟩ s))) =
          cubeRestrict P ⟨ℓ.val, by omega⟩ s := fun s hs ↦ by
        have hso : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
          have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
        rcases hso with rfl | rfl | rfl | rfl <;> fin_cases ℓ <;> rfl
      congr 1
      · exact aeval_congr_vars fun s hs ↦ hm s (d.hA_vars hs)
      · exact aeval_congr_vars fun s hs ↦ hm s (d.hB_vars hs)
    have h1 := congrArg (pderivFrac (ParityPencilData.evenCoord7 j)) hev_lo
    rw [pderivFrac_liftRatEmb] at h1
    rw [Finset.sum_eq_single ⟨j.val, by omega⟩] at h1
    · rw [loEmbMap_lo j, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one] at h1
      exact h1
    · intro i _ hi
      have hne : loEmbMap i ≠ ParityPencilData.evenCoord7 j := by
        rw [← loEmbMap_lo j]
        exact fun h ↦ hi (loEmbMap_injective h)
      rw [pderivFrac_toRat, pderiv_X, Pi.single_apply,
        ite_eq_right hne, toRat_zero, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have hmap := congrArg embL (hsum ⟨j.val, by omega⟩)
  rw [map_sum, map_zero] at hmap
  simp_rw [map_mul, hmatch] at hmap
  exact hmap

set_option maxHeartbeats 600000 in
/-- **The Pivot Lemma (`exists_pivot_space`)**: under `IsLowerRank4 d`, `IsLowerRank4 d.revData`,
and `∂_{1+j₀} T ≠ 0` (for both `P` and `revPoly P`), there exists a `3`-element basis
`U : Fin 3 → Fin 6 → RatF (Fin 8) K` of the edge kernel `D'` which is independent of `X₀` and `X₇`,
and satisfies the lower pivot identity `Ω^{(0)}(lo_ℓ) *ᵥ π_ℓ(U a) = Ω^{(0)}(lo_0) *ᵥ π_0(U a)` for
all `ℓ : Fin 4` AND the upper compatibility identity for all `u : Fin 4`! -/
theorem exists_pivot_space [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    {j0 : Fin 4} (hj0 : pderivFrac ⟨1 + j0.val, by omega⟩ (solCoord P 15) ≠ 0)
    (hup_ind : ∀ lam : Fin 4 → RatF (Fin 8) K,
      (∀ j : Fin 8, ∑ u : Fin 4, lam u * evenJac d ⟨4 + u.val, by omega⟩ j = 0) → lam = 0) :
    ∃ U : Fin 3 → Fin 6 → RatF (Fin 8) K,
      LinearIndependent (RatF (Fin 8) K) U ∧
      (∀ a k, pderivFrac 0 (U a k) = 0) ∧
      (∀ a k, pderivFrac 7 (U a k) = 0) ∧
      (∀ (a : Fin 3) (ℓ : Fin 4) (r : Fin 3),
        (omega0At d ℓ *ᵥ (fun k ↦ U a (edgeSlot ℓ k))) r =
        (omega0At d 0 *ᵥ (fun k ↦ U a (edgeSlot 0 k))) r) ∧
      (∀ (a : Fin 3) (u : Fin 4),
        ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
          evenJac d ⟨4 + u.val, by omega⟩ 7) * U a (starSlot u k) =
        ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
          evenJac d 4 7) * U a (starSlot 0 k)) := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hdim3 := finrank_ker_evenJac_eq_three d hirr hMA hvars hGA hr4 hj0
  -- Step 1: Nonvanishing of `evenJac d ℓ 0` (`ℓ < 4`) and `evenJac d (4+u) 7` (`u < 4`), and vanishing of opposite corner cols!
  have hcol7_lo : ∀ ℓ : Fin 4, evenJac d ⟨ℓ.val, by omega⟩ 7 = 0 := fun ℓ ↦ by
    simp only [evenJac, evenCubeFun, ite_eq_left ℓ.isLt]
    have h7A : (7 : Fin 8) ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.A).vars := fun h7 ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h7)
      exact evenCubeMap_lo_ne_seven ℓ s (d.hA_vars hs) heq
    have h7B : (7 : Fin 8) ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.B).vars := fun h7 ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h7)
      exact evenCubeMap_lo_ne_seven ℓ s (d.hB_vars hs) heq
    rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat,
      pderiv_eq_zero_of_notMem_vars h7A, pderiv_eq_zero_of_notMem_vars h7B,
      toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
  have hcol0_up : ∀ u : Fin 4, evenJac d ⟨4 + u.val, by omega⟩ 0 = 0 := fun u ↦ by
    have hnotlt : ¬ (4 + u.val < 4) := by omega
    simp only [evenJac, evenCubeFun, hnotlt, ↓reduceIte]
    have h0D : (0 : Fin 8) ∉ (rename (evenCubeMap ⟨4 + u.val, by omega⟩) d.D).vars := fun h0 ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h0)
      exact evenCubeMap_up_ne_zero u s (d.hD_vars hs) heq
    have h0C : (0 : Fin 8) ∉ (rename (evenCubeMap ⟨4 + u.val, by omega⟩) d.C_p).vars := fun h0 ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h0)
      exact evenCubeMap_up_ne_zero u s (d.hC_vars hs) heq
    rw [pderivFrac_div, pderivFrac_toRat, pderivFrac_toRat,
      pderiv_eq_zero_of_notMem_vars h0D, pderiv_eq_zero_of_notMem_vars h0C,
      toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
  have hlo_pderiv : ∀ (ℓ : Fin 4) (s : Fin 8), s ∈ evenSlots →
      evenJac d ⟨ℓ.val, by omega⟩ (evenCubeMap ⟨ℓ.val, by omega⟩ s) =
        toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) (d.B * pderiv s d.A - d.A * pderiv s d.B)) /
          toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.B) ^ 2 := fun ℓ s hs ↦ by
    simp only [evenJac, evenCubeFun, ℓ.isLt, ↓reduceIte, pderivFrac_div, pderivFrac_toRat]
    rw [pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_lo_inj_on_even ℓ a b ha hb) d.hA_vars,
      pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_lo_inj_on_even ℓ a b ha hb) d.hB_vars]
    have hsum_s : ∀ Q : MvPolynomial (Fin 8) K,
        ∑ t ∈ evenSlots, (if evenCubeMap ⟨ℓ.val, by omega⟩ t = evenCubeMap ⟨ℓ.val, by omega⟩ s
            then rename (evenCubeMap ⟨ℓ.val, by omega⟩) (pderiv t Q) else 0) =
          rename (evenCubeMap ⟨ℓ.val, by omega⟩) (pderiv s Q) := fun Q ↦ by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t ht hts
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (evenCubeMap_lo_inj_on_even ℓ t s ht hs h) hts)]
      · intro h; exact absurd hs h
    rw [hsum_s d.A, hsum_s d.B, map_sub, map_mul, map_mul, toRat_sub, toRat_mul, toRat_mul]
    ring
  have hlo_zero_off : ∀ (ℓ : Fin 4) (j : Fin 8),
      (∀ s ∈ evenSlots, evenCubeMap ⟨ℓ.val, by omega⟩ s ≠ j) →
      evenJac d ⟨ℓ.val, by omega⟩ j = 0 := fun ℓ j hne ↦ by
    simp only [evenJac, evenCubeFun, ℓ.isLt, ↓reduceIte, pderivFrac_div, pderivFrac_toRat]
    rw [pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_lo_inj_on_even ℓ a b ha hb) d.hA_vars,
      pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_lo_inj_on_even ℓ a b ha hb) d.hB_vars]
    have hz : ∀ Q : MvPolynomial (Fin 8) K,
        ∑ t ∈ evenSlots, (if evenCubeMap ⟨ℓ.val, by omega⟩ t = j
            then rename (evenCubeMap ⟨ℓ.val, by omega⟩) (pderiv t Q) else 0) = 0 := fun Q ↦
      Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (hne t ht))
    rw [hz d.A, hz d.B, toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
  have hup_pderiv : ∀ (u : Fin 4) (s : Fin 8), s ∈ oddSlots →
      evenJac d ⟨4 + u.val, by omega⟩ (evenCubeMap ⟨4 + u.val, by omega⟩ s) =
        toRat (rename (evenCubeMap ⟨4 + u.val, by omega⟩) (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p)) /
          toRat (rename (evenCubeMap ⟨4 + u.val, by omega⟩) d.C_p) ^ 2 := fun u s hs ↦ by
    have hnotlt : ¬ (4 + u.val < 4) := by omega
    simp only [evenJac, evenCubeFun, hnotlt, ↓reduceIte, pderivFrac_div, pderivFrac_toRat]
    rw [pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_up_inj_on_odd u a b ha hb) d.hD_vars,
      pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_up_inj_on_odd u a b ha hb) d.hC_vars]
    have hsum_s : ∀ Q : MvPolynomial (Fin 8) K,
        ∑ t ∈ oddSlots, (if evenCubeMap ⟨4 + u.val, by omega⟩ t = evenCubeMap ⟨4 + u.val, by omega⟩ s
            then rename (evenCubeMap ⟨4 + u.val, by omega⟩) (pderiv t Q) else 0) =
          rename (evenCubeMap ⟨4 + u.val, by omega⟩) (pderiv s Q) := fun Q ↦ by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t ht hts
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (evenCubeMap_up_inj_on_odd u t s ht hs h) hts)]
      · intro h; exact absurd hs h
    rw [hsum_s d.D, hsum_s d.C_p, map_sub, map_mul, map_mul, toRat_sub, toRat_mul, toRat_mul]
    ring
  have hup_zero_off : ∀ (u : Fin 4) (j : Fin 8),
      (∀ s ∈ oddSlots, evenCubeMap ⟨4 + u.val, by omega⟩ s ≠ j) →
      evenJac d ⟨4 + u.val, by omega⟩ j = 0 := fun u j hne ↦ by
    have hnotlt : ¬ (4 + u.val < 4) := by omega
    simp only [evenJac, evenCubeFun, hnotlt, ↓reduceIte, pderivFrac_div, pderivFrac_toRat]
    rw [pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_up_inj_on_odd u a b ha hb) d.hD_vars,
      pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_up_inj_on_odd u a b ha hb) d.hC_vars]
    have hz : ∀ Q : MvPolynomial (Fin 8) K,
        ∑ t ∈ oddSlots, (if evenCubeMap ⟨4 + u.val, by omega⟩ t = j
            then rename (evenCubeMap ⟨4 + u.val, by omega⟩) (pderiv t Q) else 0) = 0 := fun Q ↦
      Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (hne t ht))
    rw [hz d.D, hz d.C_p, toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
  have hren_lo_ne : ∀ (ℓ : Fin 4) (Q : MvPolynomial (Fin 8) K), Q.vars ⊆ evenSlots → Q ≠ 0 →
      rename (evenCubeMap ⟨ℓ.val, by omega⟩) Q ≠ 0 := fun ℓ Q hQ hQ0 h0 ↦ by
    classical
    have hinj := evenCubeMap_lo_inj_on_even ℓ
    let g : Fin 8 → MvPolynomial (Fin 8) K := fun v ↦
      if h : ∃ s ∈ evenSlots, evenCubeMap ⟨ℓ.val, by omega⟩ s = v then X h.choose else 0
    have h1 := congrArg (aeval g) h0
    rw [map_zero, aeval_rename] at h1
    have hid : aeval (g ∘ evenCubeMap ⟨ℓ.val, by omega⟩) Q = Q := by
      conv_rhs => rw [← aeval_X_left_apply Q]
      refine aeval_congr_vars fun s hs ↦ ?_
      have hex : ∃ t ∈ evenSlots, evenCubeMap ⟨ℓ.val, by omega⟩ t = evenCubeMap ⟨ℓ.val, by omega⟩ s :=
        ⟨s, hQ hs, rfl⟩
      simp only [Function.comp_apply, g, hex, ↓reduceDIte]
      exact congrArg X (hinj _ s hex.choose_spec.1 (hQ hs) hex.choose_spec.2)
    exact hQ0 (hid ▸ h1)
  have hren_up_ne : ∀ (u : Fin 4) (Q : MvPolynomial (Fin 8) K), Q.vars ⊆ oddSlots → Q ≠ 0 →
      rename (evenCubeMap ⟨4 + u.val, by omega⟩) Q ≠ 0 := fun u Q hQ hQ0 h0 ↦ by
    classical
    have hinj := evenCubeMap_up_inj_on_odd u
    let g : Fin 8 → MvPolynomial (Fin 8) K := fun v ↦
      if h : ∃ s ∈ oddSlots, evenCubeMap ⟨4 + u.val, by omega⟩ s = v then X h.choose else 0
    have h1 := congrArg (aeval g) h0
    rw [map_zero, aeval_rename] at h1
    have hid : aeval (g ∘ evenCubeMap ⟨4 + u.val, by omega⟩) Q = Q := by
      conv_rhs => rw [← aeval_X_left_apply Q]
      refine aeval_congr_vars fun s hs ↦ ?_
      have hex : ∃ t ∈ oddSlots, evenCubeMap ⟨4 + u.val, by omega⟩ t = evenCubeMap ⟨4 + u.val, by omega⟩ s :=
        ⟨s, hQ hs, rfl⟩
      simp only [Function.comp_apply, g, hex, ↓reduceDIte]
      exact congrArg X (hinj _ s hex.choose_spec.1 (hQ hs) hex.choose_spec.2)
    exact hQ0 (hid ▸ h1)
  have hcol0_lo_ne : ∀ ℓ : Fin 4, evenJac d ⟨ℓ.val, by omega⟩ 0 ≠ 0 := fun ℓ ↦ by
    have h0 : evenCubeMap ⟨ℓ.val, by omega⟩ 0 = 0 := by fin_cases ℓ <;> rfl
    rw [← h0, hlo_pderiv ℓ 0 (by decide), ← d.delta0_eq_wronskian0]
    refine div_ne_zero (toRat_ne_zero_iff.mpr (hren_lo_ne ℓ d.delta0 (d.delta0_vars_subset.trans (by decide))
      (d.delta0_ne_zero hirr hvars))) (pow_ne_zero 2 (toRat_ne_zero_iff.mpr
        (hren_lo_ne ℓ d.B d.hB_vars (d.B_ne_zero hirr hvars))))
  have hcol7_up_ne : ∀ u : Fin 4, evenJac d ⟨4 + u.val, by omega⟩ 7 ≠ 0 := fun u ↦ by
    have h7 : evenCubeMap ⟨4 + u.val, by omega⟩ 7 = 7 := by fin_cases u <;> rfl
    rw [← h7, hup_pderiv u 7 (by decide)]
    have hW_vars : (d.C_p * pderiv 7 d.D - d.D * pderiv 7 d.C_p).vars ⊆ oddSlots := by
      classical
      exact (vars_sub_subset _).trans (union_subset
        ((vars_mul _ _).trans (union_subset d.hC_vars ((vars_pderiv_subset _ _).trans d.hD_vars)))
        ((vars_mul _ _).trans (union_subset d.hD_vars ((vars_pderiv_subset _ _).trans d.hC_vars))))
    refine div_ne_zero (toRat_ne_zero_iff.mpr (hren_up_ne u _ hW_vars
      (d.wronskian_odd_ne_zero hirr hvars (by decide))))
      (pow_ne_zero 2 (toRat_ne_zero_iff.mpr (hren_up_ne u d.C_p d.hC_vars (d.C_ne_zero hirr hvars))))
  -- Step 2: Build `M_lo : Matrix (Fin 3) (Fin 6)` (independent of `7`) and `M_up : Matrix (Fin 3) (Fin 6)` (independent of `0`)!
  let M_lo : Matrix (Fin 3) (Fin 6) (RatF (Fin 8) K) := fun r k ↦
    evenJac d ⟨r.val + 1, by omega⟩ ⟨1 + k.val, by omega⟩ / evenJac d ⟨r.val + 1, by omega⟩ 0 -
    evenJac d 0 ⟨1 + k.val, by omega⟩ / evenJac d 0 0
  let M_up : Matrix (Fin 3) (Fin 6) (RatF (Fin 8) K) := fun r k ↦
    evenJac d ⟨5 + r.val, by omega⟩ ⟨1 + k.val, by omega⟩ / evenJac d ⟨5 + r.val, by omega⟩ 7 -
    evenJac d 4 ⟨1 + k.val, by omega⟩ / evenJac d 4 7
  -- Show `pderivFrac 7 (M_lo r k) = 0` and `pderivFrac 0 (M_up r k) = 0`!
  have hlo7 : ∀ r k, pderivFrac 7 (M_lo r k) = 0 := by
    have h7_lo : ∀ (ℓ : Fin 4) (j : Fin 8), pderivFrac 7 (evenJac d ⟨ℓ.val, by omega⟩ j) = 0 := fun ℓ j ↦ by
      by_cases hex : ∃ s ∈ evenSlots, evenCubeMap ⟨ℓ.val, by omega⟩ s = j
      · obtain ⟨s, hs, rfl⟩ := hex
        rw [hlo_pderiv ℓ s hs]
        have hW_vars : (d.B * pderiv s d.A - d.A * pderiv s d.B).vars ⊆ evenSlots := by
          classical
          exact (vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset d.hB_vars ((vars_pderiv_subset _ _).trans d.hA_vars)))
            ((vars_mul _ _).trans (union_subset d.hA_vars ((vars_pderiv_subset _ _).trans d.hB_vars))))
        have h7W : (7 : Fin 8) ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) (d.B * pderiv s d.A - d.A * pderiv s d.B)).vars := fun h7 ↦ by
          obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h7)
          exact evenCubeMap_lo_ne_seven ℓ t (hW_vars ht) heq
        have h7B : (7 : Fin 8) ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.B).vars := fun h7 ↦ by
          obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h7)
          exact evenCubeMap_lo_ne_seven ℓ t (d.hB_vars ht) heq
        rw [pderivFrac_div, pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars h7W,
          show pderivFrac 7 (toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.B) ^ 2) = 0 by
            rw [sq, pderivFrac_mul, pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars h7B, toRat_zero]; ring,
          toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
      · push Not at hex
        rw [hlo_zero_off ℓ j hex, pderivFrac_zero]
    intro r k
    have h1 := h7_lo ⟨r.val + 1, by omega⟩ ⟨1 + k.val, by omega⟩
    have h2 := h7_lo ⟨r.val + 1, by omega⟩ 0
    have h3 := h7_lo 0 ⟨1 + k.val, by omega⟩
    have h4 := h7_lo 0 0
    change pderivFrac 7 (evenJac d ⟨r.val + 1, by omega⟩ ⟨1 + k.val, by omega⟩) = 0 at h1
    change pderivFrac 7 (evenJac d ⟨r.val + 1, by omega⟩ 0) = 0 at h2
    change pderivFrac 7 (evenJac d 0 ⟨1 + k.val, by omega⟩) = 0 at h3
    change pderivFrac 7 (evenJac d 0 0) = 0 at h4
    simp only [M_lo, pderivFrac_sub, pderivFrac_div, h1, h2, h3, h4, zero_mul, mul_zero,
      sub_self, zero_div]
  have hup0 : ∀ r k, pderivFrac 0 (M_up r k) = 0 := by
    have h0_up : ∀ (u : Fin 4) (j : Fin 8), pderivFrac 0 (evenJac d ⟨4 + u.val, by omega⟩ j) = 0 := fun u j ↦ by
      by_cases hex : ∃ s ∈ oddSlots, evenCubeMap ⟨4 + u.val, by omega⟩ s = j
      · obtain ⟨s, hs, rfl⟩ := hex
        rw [hup_pderiv u s hs]
        have hW_vars : (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p).vars ⊆ oddSlots := by
          classical
          exact (vars_sub_subset _).trans (union_subset
            ((vars_mul _ _).trans (union_subset d.hC_vars ((vars_pderiv_subset _ _).trans d.hD_vars)))
            ((vars_mul _ _).trans (union_subset d.hD_vars ((vars_pderiv_subset _ _).trans d.hC_vars))))
        have h0W : (0 : Fin 8) ∉ (rename (evenCubeMap ⟨4 + u.val, by omega⟩) (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p)).vars := fun h0 ↦ by
          obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h0)
          exact evenCubeMap_up_ne_zero u t (hW_vars ht) heq
        have h0C : (0 : Fin 8) ∉ (rename (evenCubeMap ⟨4 + u.val, by omega⟩) d.C_p).vars := fun h0 ↦ by
          obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h0)
          exact evenCubeMap_up_ne_zero u t (d.hC_vars ht) heq
        rw [pderivFrac_div, pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars h0W,
          show pderivFrac 0 (toRat (rename (evenCubeMap ⟨4 + u.val, by omega⟩) d.C_p) ^ 2) = 0 by
            rw [sq, pderivFrac_mul, pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars h0C, toRat_zero]; ring,
          toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
      · push Not at hex
        rw [hup_zero_off u j hex, pderivFrac_zero]
    intro r k
    have h5r : (⟨5 + r.val, by omega⟩ : Fin 8) = ⟨4 + (⟨r.val + 1, by omega⟩ : Fin 4).val, by omega⟩ :=
      Fin.ext (by simp; omega)
    have h1 : pderivFrac 0 (evenJac d ⟨5 + r.val, by omega⟩ ⟨1 + k.val, by omega⟩) = 0 :=
      h5r ▸ h0_up ⟨r.val + 1, by omega⟩ ⟨1 + k.val, by omega⟩
    have h2 : pderivFrac 0 (evenJac d ⟨5 + r.val, by omega⟩ 7) = 0 :=
      h5r ▸ h0_up ⟨r.val + 1, by omega⟩ 7
    have h3 : pderivFrac 0 (evenJac d 4 ⟨1 + k.val, by omega⟩) = 0 := h0_up 0 ⟨1 + k.val, by omega⟩
    have h4 : pderivFrac 0 (evenJac d 4 7) = 0 := h0_up 0 7
    simp only [M_up, pderivFrac_sub, pderivFrac_div, h1, h2, h3, h4, zero_mul, mul_zero,
      sub_self, zero_div]
  -- Step 3: Show `ker M_lo = ker M_up` of dimension `3`!
  have hlo_ind : ∀ lam : Fin 4 → RatF (Fin 8) K,
      (∀ j : Fin 8, ∑ ℓ : Fin 4, lam ℓ * evenJac d ⟨ℓ.val, by omega⟩ j = 0) → lam = 0 :=
    lowerRows_evenJac_indep d hr4
  have hMlo_rank : M_lo.rank = 3 := by
    have hMlo_ind : ∀ μ : Fin 3 → RatF (Fin 8) K,
        (∀ k : Fin 6, ∑ r : Fin 3, μ r * M_lo r k = 0) → μ = 0 := by
      intro μ hsum
      let lam : Fin 4 → RatF (Fin 8) K := fun ℓ ↦
        if h : ℓ.val = 0 then -(∑ r : Fin 3, μ r) / evenJac d 0 0
        else μ ⟨ℓ.val - 1, by omega⟩ / evenJac d ⟨ℓ.val, by omega⟩ 0
      have hlam0 : lam = 0 := hlo_ind lam fun j ↦ by
        rw [Fin.sum_univ_four]
        by_cases hj0' : j = 0
        · subst hj0'
          simp only [lam, Fin.val_zero, ↓reduceDIte, show (1 : Fin 4).val ≠ 0 by decide,
            show (2 : Fin 4).val ≠ 0 by decide, show (3 : Fin 4).val ≠ 0 by decide, Fin.sum_univ_three]
          have h0 : evenJac d 0 0 ≠ 0 := hcol0_lo_ne 0
          have h1 : evenJac d 1 0 ≠ 0 := hcol0_lo_ne 1
          have h2 : evenJac d 2 0 ≠ 0 := hcol0_lo_ne 2
          have h3 : evenJac d 3 0 ≠ 0 := hcol0_lo_ne 3
          change (-(μ 0 + μ 1 + μ 2) / evenJac d 0 0) * evenJac d 0 0 +
            (μ 0 / evenJac d 1 0) * evenJac d 1 0 + (μ 1 / evenJac d 2 0) * evenJac d 2 0 +
            (μ 2 / evenJac d 3 0) * evenJac d 3 0 = 0
          field_simp; ring
        · by_cases hj7 : j = 7
          · subst hj7
            have h0 : evenJac d 0 7 = 0 := hcol7_lo 0
            have h1 : evenJac d 1 7 = 0 := hcol7_lo 1
            have h2 : evenJac d 2 7 = 0 := hcol7_lo 2
            have h3 : evenJac d 3 7 = 0 := hcol7_lo 3
            change lam 0 * evenJac d 0 7 + lam 1 * evenJac d 1 7 + lam 2 * evenJac d 2 7 +
              lam 3 * evenJac d 3 7 = 0
            rw [h0, h1, h2, h3]; ring
          · let k : Fin 6 := ⟨j.val - 1, by omega⟩
            have hj_eq : j = ⟨1 + k.val, by omega⟩ := Fin.ext (by simp [k]; omega)
            rw [hj_eq]
            have hk := hsum k
            rw [Fin.sum_univ_three] at hk
            simp only [M_lo, Fin.val_zero, Fin.val_one, Fin.val_two] at hk
            simp only [lam, Fin.val_zero, ↓reduceDIte, show (1 : Fin 4).val ≠ 0 by decide,
              show (2 : Fin 4).val ≠ 0 by decide, show (3 : Fin 4).val ≠ 0 by decide, Fin.sum_univ_three]
            have hdiv : ∀ a b c : RatF (Fin 8) K, (a / b) * c = a * (c / b) := fun a b c ↦ by ring
            change μ 0 * (evenJac d 1 ⟨1 + k.val, by omega⟩ / evenJac d 1 0 - evenJac d 0 ⟨1 + k.val, by omega⟩ / evenJac d 0 0) +
              μ 1 * (evenJac d 2 ⟨1 + k.val, by omega⟩ / evenJac d 2 0 - evenJac d 0 ⟨1 + k.val, by omega⟩ / evenJac d 0 0) +
              μ 2 * (evenJac d 3 ⟨1 + k.val, by omega⟩ / evenJac d 3 0 - evenJac d 0 ⟨1 + k.val, by omega⟩ / evenJac d 0 0) = 0 at hk
            change (-(μ 0 + μ 1 + μ 2) / evenJac d 0 0) * evenJac d 0 ⟨1 + k.val, by omega⟩ +
              (μ 0 / evenJac d 1 0) * evenJac d 1 ⟨1 + k.val, by omega⟩ +
              (μ 1 / evenJac d 2 0) * evenJac d 2 ⟨1 + k.val, by omega⟩ +
              (μ 2 / evenJac d 3 0) * evenJac d 3 ⟨1 + k.val, by omega⟩ = 0
            simp only [hdiv]
            linear_combination hk
      ext r
      have hr := congrFun hlam0 ⟨r.val + 1, by omega⟩
      simp only [lam, show (⟨r.val + 1, by omega⟩ : Fin 4).val ≠ 0 by simp, ↓reduceDIte,
        Pi.zero_apply] at hr
      have heq : (⟨r.val + 1 - 1, by omega⟩ : Fin 3) = r := Fin.ext (by simp)
      rw [heq] at hr
      exact (div_eq_zero_iff.mp hr).resolve_right (hcol0_lo_ne ⟨r.val + 1, by omega⟩)
    have hinjT : Function.Injective M_lo.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro μ hμ; apply hMlo_ind μ; intro k
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using congrFun hμ k
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinjT,
      Module.finrank_fin_fun]
  have hMup_rank : M_up.rank = 3 := by
    have hMup_ind : ∀ μ : Fin 3 → RatF (Fin 8) K,
        (∀ k : Fin 6, ∑ r : Fin 3, μ r * M_up r k = 0) → μ = 0 := by
      intro μ hsum
      let lam : Fin 4 → RatF (Fin 8) K := fun u ↦
        if h : u.val = 0 then -(∑ r : Fin 3, μ r) / evenJac d 4 7
        else μ ⟨u.val - 1, by omega⟩ / evenJac d ⟨4 + u.val, by omega⟩ 7
      have hlam0 : lam = 0 := hup_ind lam fun j ↦ by
        rw [Fin.sum_univ_four]
        by_cases hj7 : j = 7
        · subst hj7
          simp only [lam, Fin.val_zero, ↓reduceDIte, show (1 : Fin 4).val ≠ 0 by decide,
            show (2 : Fin 4).val ≠ 0 by decide, show (3 : Fin 4).val ≠ 0 by decide, Fin.sum_univ_three]
          have h0 : evenJac d 4 7 ≠ 0 := hcol7_up_ne 0
          have h1 : evenJac d 5 7 ≠ 0 := hcol7_up_ne 1
          have h2 : evenJac d 6 7 ≠ 0 := hcol7_up_ne 2
          have h3 : evenJac d 7 7 ≠ 0 := hcol7_up_ne 3
          change (-(μ 0 + μ 1 + μ 2) / evenJac d 4 7) * evenJac d 4 7 +
            (μ 0 / evenJac d 5 7) * evenJac d 5 7 + (μ 1 / evenJac d 6 7) * evenJac d 6 7 +
            (μ 2 / evenJac d 7 7) * evenJac d 7 7 = 0
          field_simp; ring
        · by_cases hj0' : j = 0
          · subst hj0'
            have h0 : evenJac d 4 0 = 0 := hcol0_up 0
            have h1 : evenJac d 5 0 = 0 := hcol0_up 1
            have h2 : evenJac d 6 0 = 0 := hcol0_up 2
            have h3 : evenJac d 7 0 = 0 := hcol0_up 3
            change lam 0 * evenJac d 4 0 + lam 1 * evenJac d 5 0 + lam 2 * evenJac d 6 0 +
              lam 3 * evenJac d 7 0 = 0
            rw [h0, h1, h2, h3]; ring
          · let k : Fin 6 := ⟨j.val - 1, by omega⟩
            have hj_eq : j = ⟨1 + k.val, by omega⟩ := Fin.ext (by simp [k]; omega)
            rw [hj_eq]
            have hk := hsum k
            rw [Fin.sum_univ_three] at hk
            simp only [M_up, Fin.val_zero, Fin.val_one, Fin.val_two] at hk
            simp only [lam, Fin.val_zero, ↓reduceDIte, show (1 : Fin 4).val ≠ 0 by decide,
              show (2 : Fin 4).val ≠ 0 by decide, show (3 : Fin 4).val ≠ 0 by decide, Fin.sum_univ_three]
            have hdiv : ∀ a b c : RatF (Fin 8) K, (a / b) * c = a * (c / b) := fun a b c ↦ by ring
            change μ 0 * (evenJac d 5 ⟨1 + k.val, by omega⟩ / evenJac d 5 7 - evenJac d 4 ⟨1 + k.val, by omega⟩ / evenJac d 4 7) +
              μ 1 * (evenJac d 6 ⟨1 + k.val, by omega⟩ / evenJac d 6 7 - evenJac d 4 ⟨1 + k.val, by omega⟩ / evenJac d 4 7) +
              μ 2 * (evenJac d 7 ⟨1 + k.val, by omega⟩ / evenJac d 7 7 - evenJac d 4 ⟨1 + k.val, by omega⟩ / evenJac d 4 7) = 0 at hk
            change (-(μ 0 + μ 1 + μ 2) / evenJac d 4 7) * evenJac d 4 ⟨1 + k.val, by omega⟩ +
              (μ 0 / evenJac d 5 7) * evenJac d 5 ⟨1 + k.val, by omega⟩ +
              (μ 1 / evenJac d 6 7) * evenJac d 6 ⟨1 + k.val, by omega⟩ +
              (μ 2 / evenJac d 7 7) * evenJac d 7 ⟨1 + k.val, by omega⟩ = 0
            simp only [hdiv]
            linear_combination hk
      ext r
      have hr := congrFun hlam0 ⟨r.val + 1, by omega⟩
      simp only [lam, show (⟨r.val + 1, by omega⟩ : Fin 4).val ≠ 0 by simp, ↓reduceDIte,
        Pi.zero_apply] at hr
      have heq : (⟨r.val + 1 - 1, by omega⟩ : Fin 3) = r := Fin.ext (by simp)
      rw [heq] at hr
      exact (div_eq_zero_iff.mp hr).resolve_right (hcol7_up_ne ⟨r.val + 1, by omega⟩)
    have hinjT : Function.Injective M_up.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro μ hμ; apply hMup_ind μ; intro k
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using congrFun hμ k
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinjT,
      Module.finrank_fin_fun]
  have hdim_lo : Module.finrank (RatF (Fin 8) K) (LinearMap.ker M_lo.mulVecLin) = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker M_lo.mulVecLin
    rw [Module.finrank_fin_fun] at h
    change M_lo.rank + Module.finrank (RatF (Fin 8) K) (LinearMap.ker M_lo.mulVecLin) = 6 at h
    omega
  have hdim_up : Module.finrank (RatF (Fin 8) K) (LinearMap.ker M_up.mulVecLin) = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker M_up.mulVecLin
    rw [Module.finrank_fin_fun] at h
    change M_up.rank + Module.finrank (RatF (Fin 8) K) (LinearMap.ker M_up.mulVecLin) = 6 at h
    omega
  -- Projection `π : ker evenJac → (Fin 6 → F)` is injective and lands in `ker M_lo ⊓ ker M_up`!
  let proj : LinearMap.ker (evenJac d).mulVecLin →ₗ[RatF (Fin 8) K] (Fin 6 → RatF (Fin 8) K) :=
    { toFun := fun v k ↦ v.1 ⟨1 + k.val, by omega⟩
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl }
  have hproj_inj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hmid : ∀ k : Fin 6, v.1 ⟨1 + k.val, by omega⟩ = 0 := fun k ↦ congrFun hv k
    have hv1 : v.1 1 = 0 := hmid 0
    have hv2 : v.1 2 = 0 := hmid 1
    have hv3 : v.1 3 = 0 := hmid 2
    have hv4 : v.1 4 = 0 := hmid 3
    have hv5 : v.1 5 = 0 := hmid 4
    have hv6 : v.1 6 = 0 := hmid 5
    have hv0 : v.1 0 = 0 := by
      have h0 := congrFun v.2 0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      rw [Fin.sum_univ_eight] at h0
      have hc07 : evenJac d 0 7 = 0 := hcol7_lo 0
      rw [hv1, hv2, hv3, hv4, hv5, hv6, hc07] at h0
      simp only [mul_zero, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hcol0_lo_ne 0)
    have hv7 : v.1 7 = 0 := by
      have h4 := congrFun v.2 4
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h4
      rw [Fin.sum_univ_eight] at h4
      have hc40 : evenJac d 4 0 = 0 := hcol0_up 0
      rw [hv1, hv2, hv3, hv4, hv5, hv6, hc40] at h4
      simp only [mul_zero, zero_mul, add_zero, zero_add] at h4
      exact (mul_eq_zero.mp h4).resolve_left (hcol7_up_ne 0)
    apply Subtype.ext; ext j; fin_cases j
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hv4
    · exact hv5
    · exact hv6
    · exact hv7
  have hproj_le_lo : LinearMap.range proj ≤ LinearMap.ker M_lo.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]; ext r
    have hr := congrFun v.2 ⟨r.val + 1, by omega⟩
    have h0 := congrFun v.2 0
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hr h0 ⊢
    rw [Fin.sum_univ_eight] at hr h0
    have hcr7 : evenJac d ⟨r.val + 1, by omega⟩ 7 = 0 := hcol7_lo ⟨r.val + 1, by omega⟩
    have hc07 : evenJac d 0 7 = 0 := hcol7_lo 0
    rw [hcr7, zero_mul, add_zero] at hr
    rw [hc07, zero_mul, add_zero] at h0
    have hne_r : evenJac d ⟨r.val + 1, by omega⟩ 0 ≠ 0 := hcol0_lo_ne ⟨r.val + 1, by omega⟩
    have hne_0 : evenJac d 0 0 ≠ 0 := hcol0_lo_ne 0
    rw [Fin.sum_univ_six]
    simp only [M_lo, proj, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
    change (evenJac d ⟨r.val + 1, by omega⟩ 1 / evenJac d ⟨r.val + 1, by omega⟩ 0 - evenJac d 0 1 / evenJac d 0 0) * v.1 1 +
      (evenJac d ⟨r.val + 1, by omega⟩ 2 / evenJac d ⟨r.val + 1, by omega⟩ 0 - evenJac d 0 2 / evenJac d 0 0) * v.1 2 +
      (evenJac d ⟨r.val + 1, by omega⟩ 3 / evenJac d ⟨r.val + 1, by omega⟩ 0 - evenJac d 0 3 / evenJac d 0 0) * v.1 3 +
      (evenJac d ⟨r.val + 1, by omega⟩ 4 / evenJac d ⟨r.val + 1, by omega⟩ 0 - evenJac d 0 4 / evenJac d 0 0) * v.1 4 +
      (evenJac d ⟨r.val + 1, by omega⟩ 5 / evenJac d ⟨r.val + 1, by omega⟩ 0 - evenJac d 0 5 / evenJac d 0 0) * v.1 5 +
      (evenJac d ⟨r.val + 1, by omega⟩ 6 / evenJac d ⟨r.val + 1, by omega⟩ 0 - evenJac d 0 6 / evenJac d 0 0) * v.1 6 = 0
    field_simp
    linear_combination evenJac d 0 0 * hr - evenJac d ⟨r.val + 1, by omega⟩ 0 * h0
  have hproj_le_up : LinearMap.range proj ≤ LinearMap.ker M_up.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]; ext r
    have hr := congrFun v.2 ⟨5 + r.val, by omega⟩
    have h4 := congrFun v.2 4
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hr h4 ⊢
    rw [Fin.sum_univ_eight] at hr h4
    have h5r : (⟨5 + r.val, by omega⟩ : Fin 8) = ⟨4 + (⟨r.val + 1, by omega⟩ : Fin 4).val, by omega⟩ :=
      Fin.ext (by simp; omega)
    have hcr0 : evenJac d ⟨5 + r.val, by omega⟩ 0 = 0 := h5r ▸ hcol0_up ⟨r.val + 1, by omega⟩
    have hc40 : evenJac d 4 0 = 0 := hcol0_up 0
    rw [hcr0, zero_mul, zero_add] at hr
    rw [hc40, zero_mul, zero_add] at h4
    have hne_r : evenJac d ⟨5 + r.val, by omega⟩ 7 ≠ 0 := h5r ▸ hcol7_up_ne ⟨r.val + 1, by omega⟩
    have hne_0 : evenJac d 4 7 ≠ 0 := hcol7_up_ne 0
    rw [Fin.sum_univ_six]
    simp only [M_up, proj, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
    change (evenJac d ⟨5 + r.val, by omega⟩ 1 / evenJac d ⟨5 + r.val, by omega⟩ 7 - evenJac d 4 1 / evenJac d 4 7) * v.1 1 +
      (evenJac d ⟨5 + r.val, by omega⟩ 2 / evenJac d ⟨5 + r.val, by omega⟩ 7 - evenJac d 4 2 / evenJac d 4 7) * v.1 2 +
      (evenJac d ⟨5 + r.val, by omega⟩ 3 / evenJac d ⟨5 + r.val, by omega⟩ 7 - evenJac d 4 3 / evenJac d 4 7) * v.1 3 +
      (evenJac d ⟨5 + r.val, by omega⟩ 4 / evenJac d ⟨5 + r.val, by omega⟩ 7 - evenJac d 4 4 / evenJac d 4 7) * v.1 4 +
      (evenJac d ⟨5 + r.val, by omega⟩ 5 / evenJac d ⟨5 + r.val, by omega⟩ 7 - evenJac d 4 5 / evenJac d 4 7) * v.1 5 +
      (evenJac d ⟨5 + r.val, by omega⟩ 6 / evenJac d ⟨5 + r.val, by omega⟩ 7 - evenJac d 4 6 / evenJac d 4 7) * v.1 6 = 0
    field_simp
    linear_combination evenJac d 4 7 * hr - evenJac d ⟨5 + r.val, by omega⟩ 7 * h4
  have hrange_dim : Module.finrank (RatF (Fin 8) K) (LinearMap.range proj) = 3 := by
    rw [LinearMap.finrank_range_of_inj hproj_inj, hdim3]
  have heq_lo : LinearMap.range proj = LinearMap.ker M_lo.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hproj_le_lo (by rw [hrange_dim, hdim_lo])
  have heq_up : LinearMap.range proj = LinearMap.ker M_up.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hproj_le_up (by rw [hrange_dim, hdim_up])
  have heq_ker : LinearMap.ker M_lo.mulVecLin = LinearMap.ker M_up.mulVecLin :=
    heq_lo.symm.trans heq_up
  -- Step 4: Apply `exists_const_basis_of_double_ker` to get `U` independent of `0` and `7`!
  obtain ⟨U, hU_li, hU_span, hU0, hU7⟩ :=
    exists_const_basis_of_double_ker M_lo M_up hlo7 hup0 heq_ker hdim_lo
  have hU_mem_lo : ∀ a : Fin 3, U a ∈ LinearMap.ker M_lo.mulVecLin := fun a ↦
    hU_span ▸ Submodule.subset_span ⟨a, rfl⟩
  have hU_mem_up : ∀ a : Fin 3, U a ∈ LinearMap.ker M_up.mulVecLin := fun a ↦
    heq_ker ▸ hU_mem_lo a
  -- Step 5: Expand `M_lo *ᵥ U a = 0` in powers of `X₀` via `omega0At` and apply `poly_deg2_eq_zero_of_pderivFrac`!
  have hlo_ratio : ∀ (ℓ : Fin 4) (k : Fin 3),
      -evenJac d ⟨ℓ.val, by omega⟩ ⟨1 + (edgeSlot ℓ k).val, by omega⟩ /
          evenJac d ⟨ℓ.val, by omega⟩ 0 =
        omega0At d ℓ 0 k + omega0At d ℓ 1 k * toRat (X 0) + omega0At d ℓ 2 k * toRat (X 0) ^ 2 := by
    intro ℓ k
    have h0 : evenCubeMap ⟨ℓ.val, by omega⟩ 0 = 0 := by fin_cases ℓ <;> rfl
    have he := evenCubeMap_lo_edgeSlot ℓ k
    rw [← he, hlo_pderiv ℓ (ParityPencilData.evenSlot3 k) (by fin_cases k <;> decide)]
    conv_lhs => rw [← h0, hlo_pderiv ℓ 0 (by decide)]
    rw [← d.delta0_eq_wronskian0, d.wronskian_even_quad k]
    have hB_ne : toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.B) ≠ 0 :=
      toRat_ne_zero_iff.mpr (hren_lo_ne ℓ d.B d.hB_vars (d.B_ne_zero hirr hvars))
    have hD_ne : toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.delta0) ≠ 0 :=
      toRat_ne_zero_iff.mpr (hren_lo_ne ℓ d.delta0 (d.delta0_vars_subset.trans (by decide))
        (d.delta0_ne_zero hirr hvars))
    simp only [map_add, map_mul, map_pow, rename_X, h0, omega0At]
    field_simp
    ring
  have hlo_sum : ∀ (ℓ : Fin 4) (w : Fin 6 → RatF (Fin 8) K),
      ∑ m : Fin 6, (evenJac d ⟨ℓ.val, by omega⟩ ⟨1 + m.val, by omega⟩ / evenJac d ⟨ℓ.val, by omega⟩ 0) * w m =
        -((omega0At d ℓ *ᵥ (fun k ↦ w (edgeSlot ℓ k))) 0 +
          (omega0At d ℓ *ᵥ (fun k ↦ w (edgeSlot ℓ k))) 1 * toRat (X 0) +
          (omega0At d ℓ *ᵥ (fun k ↦ w (edgeSlot ℓ k))) 2 * toRat (X 0) ^ 2) := by
    intro ℓ w
    let S : Finset (Fin 6) := Finset.univ.image (edgeSlot ℓ)
    have hsub : ∑ m : Fin 6, (evenJac d ⟨ℓ.val, by omega⟩ ⟨1 + m.val, by omega⟩ / evenJac d ⟨ℓ.val, by omega⟩ 0) * w m =
        ∑ m ∈ S, (evenJac d ⟨ℓ.val, by omega⟩ ⟨1 + m.val, by omega⟩ / evenJac d ⟨ℓ.val, by omega⟩ 0) * w m := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun m _ hm ↦ ?_
      have hoff : ∀ k : Fin 3, edgeSlot ℓ k ≠ m := fun k hk ↦ hm (Finset.mem_image.mpr ⟨k, mem_univ k, hk⟩)
      rw [hlo_zero_off ℓ ⟨1 + m.val, by omega⟩ (evenCubeMap_lo_ne_edge_off ℓ m hoff), zero_div, zero_mul]
    rw [hsub, Finset.sum_image (fun a _ b _ h ↦ edgeSlot_injective ℓ h)]
    have hneg : ∀ k : Fin 3,
        (evenJac d ⟨ℓ.val, by omega⟩ ⟨1 + (edgeSlot ℓ k).val, by omega⟩ / evenJac d ⟨ℓ.val, by omega⟩ 0) * w (edgeSlot ℓ k) =
        -((omega0At d ℓ 0 k + omega0At d ℓ 1 k * toRat (X 0) + omega0At d ℓ 2 k * toRat (X 0) ^ 2) * w (edgeSlot ℓ k)) := by
      intro k
      have hr := hlo_ratio ℓ k
      rw [neg_div] at hr
      linear_combination -w (edgeSlot ℓ k) * hr
    simp_rw [hneg, Finset.sum_neg_distrib]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hom0_no0 : ∀ (ℓ : Fin 4) (r k : Fin 3), pderivFrac 0 (omega0At d ℓ r k) = 0 := by
    intro ℓ r k
    have h0q : (0 : Fin 8) ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) (d.wronskCoeff r k)).vars := fun h0 ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h0)
      exact evenCubeMap_lo_ne_zero_of_even3 ℓ s (wronskCoeff_vars_subset d r k hs) heq
    have h0d : (0 : Fin 8) ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.delta0).vars := fun h0 ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h0)
      exact evenCubeMap_lo_ne_zero_of_even3 ℓ s (d.delta0_vars_subset hs) heq
    simp only [omega0At, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat,
      pderiv_eq_zero_of_notMem_vars h0q, pderiv_eq_zero_of_notMem_vars h0d, toRat_zero,
      neg_zero, zero_mul, mul_zero, sub_self, zero_div]
  refine ⟨U, hU_li, hU0, hU7, ?_, ?_⟩
  · intro a ℓ r
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0; rfl
    · let row : Fin 3 := ⟨ℓ.val - 1, by omega⟩
      have hℓ_eq : (⟨row.val + 1, by omega⟩ : Fin 8) = ⟨ℓ.val, by omega⟩ := Fin.ext (by simp [row]; omega)
      have hmem : (M_lo *ᵥ U a) row = 0 := congrFun (hU_mem_lo a) row
      have hdiff : ∑ m : Fin 6, (evenJac d ⟨ℓ.val, by omega⟩ ⟨1 + m.val, by omega⟩ / evenJac d ⟨ℓ.val, by omega⟩ 0) * U a m -
          ∑ m : Fin 6, (evenJac d 0 ⟨1 + m.val, by omega⟩ / evenJac d 0 0) * U a m = 0 := by
        rw [← Finset.sum_sub_distrib]
        simpa only [Matrix.mulVec, dotProduct, M_lo, hℓ_eq, sub_mul] using hmem
      have hlo_sum0 := hlo_sum 0 (U a)
      change ∑ m : Fin 6, (evenJac d 0 ⟨1 + m.val, by omega⟩ / evenJac d 0 0) * U a m = _ at hlo_sum0
      rw [hlo_sum ℓ (U a), hlo_sum0] at hdiff
      have hpoly : ((omega0At d ℓ *ᵥ (fun k ↦ U a (edgeSlot ℓ k))) 0 -
            (omega0At d 0 *ᵥ (fun k ↦ U a (edgeSlot 0 k))) 0) +
          ((omega0At d ℓ *ᵥ (fun k ↦ U a (edgeSlot ℓ k))) 1 -
            (omega0At d 0 *ᵥ (fun k ↦ U a (edgeSlot 0 k))) 1) * toRat (X 0) +
          ((omega0At d ℓ *ᵥ (fun k ↦ U a (edgeSlot ℓ k))) 2 -
            (omega0At d 0 *ᵥ (fun k ↦ U a (edgeSlot 0 k))) 2) * toRat (X 0) ^ 2 = 0 := by
        linear_combination -hdiff
      have hc0 : ∀ i : Fin 3, pderivFrac 0
          ((omega0At d ℓ *ᵥ (fun k ↦ U a (edgeSlot ℓ k))) i -
            (omega0At d 0 *ᵥ (fun k ↦ U a (edgeSlot 0 k))) i) = 0 := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, pderivFrac_sub, pderivFrac_sum, pderivFrac_mul,
          hom0_no0, hU0, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, sub_self]
      obtain ⟨h0, h1, h2⟩ := poly_deg2_eq_zero_of_pderivFrac 0 (hc0 0) (hc0 1) (hc0 2) hpoly
      fin_cases r
      · exact sub_eq_zero.mp h0
      · exact sub_eq_zero.mp h1
      · exact sub_eq_zero.mp h2
  · intro a u
    by_cases hu0 : u = 0
    · subst hu0; rfl
    · let row : Fin 3 := ⟨u.val - 1, by omega⟩
      have hu_eq : (⟨5 + row.val, by omega⟩ : Fin 8) = ⟨4 + u.val, by omega⟩ := Fin.ext (by simp [row]; omega)
      have hmem : (M_up *ᵥ U a) row = 0 := congrFun (hU_mem_up a) row
      have hdiff : ∑ m : Fin 6, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + m.val, by omega⟩ / evenJac d ⟨4 + u.val, by omega⟩ 7) * U a m =
          ∑ m : Fin 6, (evenJac d 4 ⟨1 + m.val, by omega⟩ / evenJac d 4 7) * U a m := by
        apply sub_eq_zero.mp
        rw [← Finset.sum_sub_distrib]
        simpa only [Matrix.mulVec, dotProduct, M_up, hu_eq, sub_mul] using hmem
      have hstar_sum : ∀ v : Fin 4,
          ∑ m : Fin 6, (evenJac d ⟨4 + v.val, by omega⟩ ⟨1 + m.val, by omega⟩ / evenJac d ⟨4 + v.val, by omega⟩ 7) * U a m =
          ∑ k : Fin 3, (evenJac d ⟨4 + v.val, by omega⟩ ⟨1 + (starSlot v k).val, by omega⟩ /
            evenJac d ⟨4 + v.val, by omega⟩ 7) * U a (starSlot v k) := fun v ↦ by
        let S : Finset (Fin 6) := Finset.univ.image (starSlot v)
        have hsub : ∑ m : Fin 6, (evenJac d ⟨4 + v.val, by omega⟩ ⟨1 + m.val, by omega⟩ / evenJac d ⟨4 + v.val, by omega⟩ 7) * U a m =
            ∑ m ∈ S, (evenJac d ⟨4 + v.val, by omega⟩ ⟨1 + m.val, by omega⟩ / evenJac d ⟨4 + v.val, by omega⟩ 7) * U a m := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun m _ hm ↦ ?_
          have hoff : ∀ k : Fin 3, starSlot v k ≠ m := fun k hk ↦ hm (Finset.mem_image.mpr ⟨k, mem_univ k, hk⟩)
          rw [hup_zero_off v ⟨1 + m.val, by omega⟩ (evenCubeMap_up_ne_star_off v m hoff), zero_div, zero_mul]
        rw [hsub, Finset.sum_image (fun x _ y _ h ↦ starSlot_injective v h)]
      have hstar0 := hstar_sum 0
      change ∑ m : Fin 6, (evenJac d 4 ⟨1 + m.val, by omega⟩ / evenJac d 4 7) * U a m =
        ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ / evenJac d 4 7) * U a (starSlot 0 k) at hstar0
      rw [hstar_sum u, hstar0] at hdiff
      exact hdiff

/-- The 4 upper rows `4..7` of `evenJac d` are linearly independent over `RatF (Fin 8) K`
whenever `d.revData.IsLowerRank4`. -/
theorem upperRows_evenJac_indep_of_rev [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hr4_rev : d.revData.IsLowerRank4) :
    ∀ lam : Fin 4 → RatF (Fin 8) K,
      (∀ j : Fin 8, ∑ u : Fin 4, lam u * evenJac d ⟨4 + u.val, by omega⟩ j = 0) → lam = 0 := by
  have hinjRev : Function.Injective (MvPolynomial.aeval (R := K) (fun i : Fin 8 ↦ (toRat (X (Fin.rev i)) : RatF (Fin 8) K))) := by
    intro p q hpq
    have hpq' : toRat (rename Fin.rev p) = toRat (rename Fin.rev q) := by
      simpa only [toRat_rename] using hpq
    exact rename_injective Fin.rev Fin.rev_injective (toRat_injective hpq')
  let revRat := liftRatEmb (fun i : Fin 8 ↦ (toRat (X (Fin.rev i)) : RatF (Fin 8) K)) hinjRev
  have hrev_fun : ∀ ℓ : Fin 4,
      revRat (evenCubeFun d ⟨7 - ℓ.val, by omega⟩) = evenCubeFun d.revData ⟨ℓ.val, by omega⟩ := by
    intro ℓ
    have hnotlt : ¬ (7 - ℓ.val < 4) := by omega
    simp only [evenCubeFun, hnotlt, ↓reduceIte, ite_eq_left ℓ.isLt,
      revRat, map_div₀, ParityPencilData.revData, CornerReversal.revPoly]
    rw [liftRatEmb_toRat, liftRatEmb_toRat, aeval_rename, aeval_rename,
      toRat_rename, toRat_rename, aeval_rename, aeval_rename]
    congr 1
    · exact aeval_congr_vars fun s hs ↦ by
        simp only [Function.comp_apply]
        have hm := evenCubeMap_rev_match ℓ s (d.hD_vars hs)
        have hm' : Fin.rev (evenCubeMap ⟨7 - ℓ.val, by omega⟩ s) = evenCubeMap ⟨ℓ.val, by omega⟩ (Fin.rev s) := by
          rw [← hm, Fin.rev_rev]
        rw [hm']
    · exact aeval_congr_vars fun s hs ↦ by
        simp only [Function.comp_apply]
        have hm := evenCubeMap_rev_match ℓ s (d.hC_vars hs)
        have hm' : Fin.rev (evenCubeMap ⟨7 - ℓ.val, by omega⟩ s) = evenCubeMap ⟨ℓ.val, by omega⟩ (Fin.rev s) := by
          rw [← hm, Fin.rev_rev]
        rw [hm']
  have hrev_jac : ∀ (ℓ : Fin 4) (j : Fin 8),
      revRat (evenJac d ⟨7 - ℓ.val, by omega⟩ (Fin.rev j)) = evenJac d.revData ⟨ℓ.val, by omega⟩ j := by
    intro ℓ j
    have h1 := congrArg (pderivFrac j) (hrev_fun ℓ)
    rw [pderivFrac_liftRatEmb] at h1
    rw [Finset.sum_eq_single (Fin.rev j)] at h1
    · rw [Fin.rev_rev, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one] at h1
      exact h1
    · intro i _ hi
      have hne : Fin.rev i ≠ j := fun h ↦ hi (by rw [← h, Fin.rev_rev])
      rw [pderivFrac_toRat, pderiv_X, Pi.single_apply,
        ite_eq_right hne, toRat_zero, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  intro lam hsum
  let lam' : Fin 4 → RatF (Fin 8) K := fun ℓ ↦ revRat (lam ⟨3 - ℓ.val, by omega⟩)
  have hlam'0 : lam' = 0 := lowerRows_evenJac_indep d.revData hr4_rev lam' fun j ↦ by
    have hj := congrArg revRat (hsum (Fin.rev j))
    rw [map_sum, map_zero] at hj
    rw [Fin.sum_univ_four] at hj ⊢
    simp only [map_mul, lam'] at hj ⊢
    have h0 : revRat (evenJac d 7 (Fin.rev j)) = evenJac d.revData 0 j := hrev_jac 0 j
    have h1 : revRat (evenJac d 6 (Fin.rev j)) = evenJac d.revData 1 j := hrev_jac 1 j
    have h2 : revRat (evenJac d 5 (Fin.rev j)) = evenJac d.revData 2 j := hrev_jac 2 j
    have h3 : revRat (evenJac d 4 (Fin.rev j)) = evenJac d.revData 3 j := hrev_jac 3 j
    change revRat (lam 0) * revRat (evenJac d 4 (Fin.rev j)) +
      revRat (lam 1) * revRat (evenJac d 5 (Fin.rev j)) +
      revRat (lam 2) * revRat (evenJac d 6 (Fin.rev j)) +
      revRat (lam 3) * revRat (evenJac d 7 (Fin.rev j)) = 0 at hj
    change revRat (lam 3) * evenJac d.revData 0 j +
      revRat (lam 2) * evenJac d.revData 1 j +
      revRat (lam 1) * evenJac d.revData 2 j +
      revRat (lam 0) * evenJac d.revData 3 j = 0
    rw [← h0, ← h1, ← h2, ← h3]
    linear_combination hj
  ext u
  have hu := congrFun hlam'0 ⟨3 - u.val, by omega⟩
  simp only [lam', Pi.zero_apply] at hu
  have heq : (⟨3 - (3 - u.val), by omega⟩ : Fin 4) = u := Fin.ext (by dsimp; omega)
  rw [heq] at hu
  exact (map_eq_zero_iff revRat revRat.injective).mp hu

/-! ## 6. Lemma 2.4 (`exists_pderiv_top_ne_zero`): top-vertex nondegeneracy -/

private theorem oddCubeMap_lo_val_lt4 :
    ∀ (ℓ : Fin 4) (s : Fin 3), (oddCubeMap ⟨ℓ.val, by omega⟩ ⟨1 + s.val, by omega⟩).val < 4 := by
  decide

private theorem oddCubeMap_lo_inj_on_odd :
    ∀ (ℓ : Fin 4) (a b : Fin 8), a ∈ oddSlots → b ∈ oddSlots →
      oddCubeMap ⟨ℓ.val, by omega⟩ a = oddCubeMap ⟨ℓ.val, by omega⟩ b → a = b := by decide

private theorem oddCubeMap_up_inj_on_even :
    ∀ (u : Fin 4) (a b : Fin 8), a ∈ evenSlots → b ∈ evenSlots →
      oddCubeMap ⟨4 + u.val, by omega⟩ a = oddCubeMap ⟨4 + u.val, by omega⟩ b → a = b := by decide

private theorem oddCubeMap_lo_oddSlots_lt4 :
    ∀ (ℓ : Fin 4) (s : Fin 8), s ∈ oddSlots →
      (oddCubeMap ⟨ℓ.val, by omega⟩ s = ⟨4 + ℓ.val, by omega⟩ ↔ s = 7) := by decide

private theorem oddCubeMap_up_no_j :
    ∀ (u : Fin 4) (j : Fin 4), j ≠ u →
      ∀ s ∈ evenSlots, oddCubeMap ⟨4 + u.val, by omega⟩ s ≠ ⟨j.val, by omega⟩ := by decide

private def wPhiPoly {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) (s : Fin 8) :
    MvPolynomial (Fin 8) K := d.B * pderiv s d.A - d.A * pderiv s d.B

private def wPsiPoly {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) (s : Fin 8) :
    MvPolynomial (Fin 8) K := d.C_p * pderiv s d.D - d.D * pderiv s d.C_p

private def wPhiAt {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) (u : Fin 4) (s : Fin 8) :
    RatF (Fin 8) K :=
  toRat (rename (oddCubeMap ⟨4 + u.val, by omega⟩) (wPhiPoly d s))

private def rAtOdd {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P) (ℓ : Fin 4) (s : Fin 3) :
    RatF (Fin 8) K :=
  toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (wPsiPoly d ⟨1 + s.val, by omega⟩)) /
    toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (wPsiPoly d 7))

private def specZMap : Fin 8 → Fin 8 := fun v ↦ if v.val ≥ 4 then 7 else v

set_option maxHeartbeats 600000 in
private theorem odd_ratios_eight_of_top_indep [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    (hnone : ∀ j0 : Fin 4, pderivFrac ⟨1 + j0.val, by omega⟩ (solCoord P 15) = 0) :
    (wPhiAt d 0 4 / wPhiAt d 0 5 = -rAtOdd d 1 1 / rAtOdd d 0 1) ∧
    (wPhiAt d 0 4 / wPhiAt d 0 6 = -rAtOdd d 2 1 / rAtOdd d 0 2) ∧
    (wPhiAt d 0 5 / wPhiAt d 0 6 = -rAtOdd d 2 2 / rAtOdd d 1 2) ∧
    (wPhiAt d 3 4 / wPhiAt d 3 5 = -rAtOdd d 2 0 / rAtOdd d 1 0) ∧
    (wPhiAt d 3 4 / wPhiAt d 3 6 = -rAtOdd d 3 0 / rAtOdd d 1 1) ∧
    (wPhiAt d 3 5 / wPhiAt d 3 6 = -rAtOdd d 3 1 / rAtOdd d 2 1) ∧
    (wPhiAt d 1 4 / wPhiAt d 1 6 = -rAtOdd d 3 1 / rAtOdd d 0 2) ∧
    (wPhiAt d 1 4 / wPhiAt d 1 5 = -rAtOdd d 1 0 / rAtOdd d 0 0) := by
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hinjO := aeval_oddTuple_injective_of_isLowerRank4 d hirr hMA hvars hGA hr4
  let embO := liftRatEmb (oddTuple P) hinjO
  let WPhiP : Fin 8 → MvPolynomial (Fin 8) K := wPhiPoly d
  let WPsiP : Fin 8 → MvPolynomial (Fin 8) K := wPsiPoly d
  have hWPhi_vars : ∀ s, (WPhiP s).vars ⊆ evenSlots := fun s ↦ by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ ?_)
    · exact (vars_mul _ _).trans (union_subset d.hB_vars ((vars_pderiv_subset s d.A).trans d.hA_vars))
    · exact (vars_mul _ _).trans (union_subset d.hA_vars ((vars_pderiv_subset s d.B).trans d.hB_vars))
  have hWPsi_vars : ∀ s, (WPsiP s).vars ⊆ oddSlots := fun s ↦ by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ ?_)
    · exact (vars_mul _ _).trans (union_subset d.hC_vars ((vars_pderiv_subset s d.D).trans d.hD_vars))
    · exact (vars_mul _ _).trans (union_subset d.hD_vars ((vars_pderiv_subset s d.C_p).trans d.hC_vars))
  have hren_lo_ne : ∀ (ℓ : Fin 4) (Q : MvPolynomial (Fin 8) K),
      Q.vars ⊆ oddSlots → Q ≠ 0 → rename (oddCubeMap ⟨ℓ.val, by omega⟩) Q ≠ 0 := by
    intro ℓ Q hQ hQ0 h0
    apply hQ0
    let f : Fin 8 → Fin 8 := oddCubeMap ⟨ℓ.val, by omega⟩
    let g : Fin 8 → Fin 8 := fun y ↦
      if y = f 1 then 1 else if y = f 2 then 2 else if y = f 3 then 3 else if y = f 7 then 7 else 0
    have hgf : ∀ s ∈ oddSlots, g (f s) = s := by
      have hinj := oddCubeMap_lo_inj_on_odd ℓ
      intro s hs
      have hso : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by
        have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hs; simp at this; tauto
      rcases hso with rfl | rfl | rfl | rfl
      · simp [g]
      · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 2 1 (by decide) (by decide) h) (by decide)), ite_true]
      · simp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 3 1 (by decide) (by decide) h) (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 3 2 (by decide) (by decide) h) (by decide)), ite_true]
      · simp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 7 1 (by decide) (by decide) h) (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 7 2 (by decide) (by decide) h) (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 7 3 (by decide) (by decide) h) (by decide)), ite_true]
    have hcomp := congrArg (rename g) h0
    rw [map_zero, rename_rename] at hcomp
    have hid : rename (g ∘ f) Q = Q := by
      conv_rhs => rw [← aeval_X_left_apply Q]
      rw [rename_eq_aeval]
      exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hQ hs)]
    rwa [hid] at hcomp
  have hren_up_ne : ∀ (u : Fin 4) (Q : MvPolynomial (Fin 8) K),
      Q.vars ⊆ evenSlots → Q ≠ 0 → rename (oddCubeMap ⟨4 + u.val, by omega⟩) Q ≠ 0 := by
    intro u Q hQ hQ0 h0
    apply hQ0
    let f : Fin 8 → Fin 8 := oddCubeMap ⟨4 + u.val, by omega⟩
    let g : Fin 8 → Fin 8 := fun y ↦
      if y = f 0 then 0 else if y = f 4 then 4 else if y = f 5 then 5 else if y = f 6 then 6 else 0
    have hgf : ∀ s ∈ evenSlots, g (f s) = s := by
      have hinj := oddCubeMap_up_inj_on_even u
      intro s hs
      have hso : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
        have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
      rcases hso with rfl | rfl | rfl | rfl
      · simp [g]
      · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 4 0 (by decide) (by decide) h) (by decide)), ite_true]
      · simp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 5 0 (by decide) (by decide) h) (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 5 4 (by decide) (by decide) h) (by decide)), ite_true]
      · simp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 0 (by decide) (by decide) h) (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 4 (by decide) (by decide) h) (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 5 (by decide) (by decide) h) (by decide)), ite_true]
    have hcomp := congrArg (rename g) h0
    rw [map_zero, rename_rename] at hcomp
    have hid : rename (g ∘ f) Q = Q := by
      conv_rhs => rw [← aeval_X_left_apply Q]
      rw [rename_eq_aeval]
      exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hQ hs)]
    rwa [hid] at hcomp
  let WPhi : Fin 4 → Fin 8 → RatF (Fin 8) K := wPhiAt d
  let RAt : Fin 4 → Fin 3 → RatF (Fin 8) K := rAtOdd d
  have hWPhi_ne : ∀ (u : Fin 4) (s : Fin 8), s ∈ evenSlots → WPhi u s ≠ 0 := fun u s hs ↦
    toRat_ne_zero_iff.mpr (hren_up_ne u (WPhiP s) (hWPhi_vars s) (d.wronskian_even_ne_zero hirr hvars hs))
  have hWPsi7_ne : ∀ ℓ : Fin 4, toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (WPsiP 7)) ≠ 0 := fun ℓ ↦
    toRat_ne_zero_iff.mpr (hren_lo_ne ℓ (WPsiP 7) (hWPsi_vars 7) (d.wronskian_odd_ne_zero hirr hvars (by decide)))
  have hRAt_ne : ∀ (ℓ : Fin 4) (s : Fin 3), RAt ℓ s ≠ 0 := fun ℓ s ↦
    div_ne_zero (toRat_ne_zero_iff.mpr (hren_lo_ne ℓ (WPsiP ⟨1 + s.val, by omega⟩)
      (hWPsi_vars _) (d.wronskian_odd_ne_zero hirr hvars (by fin_cases s <;> decide)))) (hWPsi7_ne ℓ)
  -- Step 1: Compute `pderivFrac (1 + j) (oddTuple P (4 + ℓ))` from `d.psiCube ℓ = d.phiCube ℓ`!
  have hmatch_lo : ∀ (ℓ : Fin 4) (Q : MvPolynomial (Fin 8) K), Q.vars ⊆ oddSlots →
      aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) Q = embO (toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) Q)) := by
    intro ℓ Q hQ
    simp only [embO, liftRatEmb_toRat, aeval_rename]
    refine aeval_congr_vars fun s hs ↦ ?_
    have hso : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by
      have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hQ hs; simp at this; tauto
    rcases hso with rfl | rfl | rfl | rfl <;> fin_cases ℓ <;> rfl
  have hmatch_up : ∀ (u : Fin 4) (Q : MvPolynomial (Fin 8) K), Q.vars ⊆ evenSlots →
      aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) Q = embO (toRat (rename (oddCubeMap ⟨4 + u.val, by omega⟩) Q)) := by
    intro u Q hQ
    simp only [embO, liftRatEmb_toRat, aeval_rename]
    refine aeval_congr_vars fun s hs ↦ ?_
    have hso : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
      have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hQ hs; simp at this; tauto
    rcases hso with rfl | rfl | rfl | rfl <;> fin_cases u <;> rfl
  have hdw_eq : ∀ (ℓ : Fin 4) (j : Fin 4),
      pderivFrac ⟨1 + j.val, by omega⟩ (oddTuple P ⟨4 + ℓ.val, by omega⟩) =
        ∑ s : Fin 3, if oddCubeMap ⟨ℓ.val, by omega⟩ ⟨1 + s.val, by omega⟩ = ⟨j.val, by omega⟩ then
          -embO (RAt ℓ s) else 0 := by
    intro ℓ j
    have hphi_z : pderivFrac ⟨1 + j.val, by omega⟩ (d.phiCube ⟨ℓ.val, by omega⟩) = 0 := by
      rw [pderivFrac_phiCube_eq d hirr hMA hvars hGA ⟨ℓ.val, by omega⟩ ⟨1 + j.val, by omega⟩]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hcr : ∃ k : Fin 7, cubeRestrict P ⟨ℓ.val, by omega⟩ s = toRat (X (ParityPencilData.evenCoord7 k)) := by
        have hso : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
          have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
        rcases hso with rfl | rfl | rfl | rfl <;> fin_cases ℓ <;>
          first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
                  exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩
      obtain ⟨k, hk⟩ := hcr
      rw [hk, pderivFrac_toRat, pderiv_X, Pi.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (evenCoord7_ne_odd4 k j)), toRat_zero, mul_zero]
    have hpsi_z : pderivFrac ⟨1 + j.val, by omega⟩ (d.psiCube ⟨ℓ.val, by omega⟩) = 0 := by
      rw [← d.phiCube_eq_psiCube hirr hMA hvars hGA ⟨ℓ.val, by omega⟩]; exact hphi_z
    rw [pderivFrac_psiCube_eq d hirr hMA hvars hGA ⟨ℓ.val, by omega⟩ ⟨1 + j.val, by omega⟩] at hpsi_z
    have hsum_odd : ∑ s ∈ oddSlots, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (WPsiP s) /
          aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.C_p ^ 2 *
          pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨ℓ.val, by omega⟩ s) = 0 := hpsi_z
    have hC_ne : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.C_p ≠ 0 :=
      d.aeval_C_cubeRestrict_ne_zero hirr hMA hvars hGA ⟨ℓ.val, by omega⟩
    have hsum_num : ∑ s ∈ oddSlots, aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (WPsiP s) *
          pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨ℓ.val, by omega⟩ s) = 0 := by
      have h1 := congrArg (· * aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) d.C_p ^ 2) hsum_odd
      rw [zero_mul, Finset.sum_mul] at h1
      refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) h1
      field_simp
    have hodd_exp : (oddSlots : Finset (Fin 8)) = {1, 2, 3, 7} := by decide
    rw [hodd_exp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hsum_num
    have hcr_s : ∀ s : Fin 3, cubeRestrict P ⟨ℓ.val, by omega⟩ ⟨1 + s.val, by omega⟩ =
        toRat (X ⟨1 + (oddCubeMap ⟨ℓ.val, by omega⟩ ⟨1 + s.val, by omega⟩).val,
          by have := oddCubeMap_lo_val_lt4 ℓ s; omega⟩) := fun s ↦ by fin_cases ℓ <;> fin_cases s <;> rfl
    have hcr_7 : cubeRestrict P ⟨ℓ.val, by omega⟩ 7 = oddTuple P ⟨4 + ℓ.val, by omega⟩ := by
      fin_cases ℓ <;> rfl
    have hdp_s : ∀ s : Fin 3, pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨ℓ.val, by omega⟩ ⟨1 + s.val, by omega⟩) =
        if oddCubeMap ⟨ℓ.val, by omega⟩ ⟨1 + s.val, by omega⟩ = ⟨j.val, by omega⟩ then 1 else 0 := fun s ↦ by
      rw [hcr_s s, pderivFrac_toRat, pderiv_X, Pi.single_apply]
      by_cases heq : oddCubeMap ⟨ℓ.val, by omega⟩ ⟨1 + s.val, by omega⟩ = ⟨j.val, by omega⟩
      · have heq11 : (⟨1 + (oddCubeMap ⟨ℓ.val, by omega⟩ ⟨1 + s.val, by omega⟩).val,
            by have := oddCubeMap_lo_val_lt4 ℓ s; omega⟩ : Fin 11) = ⟨1 + j.val, by omega⟩ :=
          Fin.ext (by simp [heq])
        rw [ite_eq_left heq11, ite_eq_left heq, toRat_one]
      · have hne11 : (⟨1 + (oddCubeMap ⟨ℓ.val, by omega⟩ ⟨1 + s.val, by omega⟩).val,
            by have := oddCubeMap_lo_val_lt4 ℓ s; omega⟩ : Fin 11) ≠ ⟨1 + j.val, by omega⟩ := fun h ↦
          heq (Fin.ext (by have := congrArg Fin.val h; simp only at this ⊢; omega))
        rw [ite_eq_right hne11, ite_eq_right heq, toRat_zero]
    have hW7_ne : embO (toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (WPsiP 7))) ≠ 0 :=
      (map_ne_zero_iff embO embO.injective).mpr (hWPsi7_ne ℓ)
    have h0 : pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨ℓ.val, by omega⟩ 1) =
        if oddCubeMap ⟨ℓ.val, by omega⟩ 1 = ⟨j.val, by omega⟩ then 1 else 0 := hdp_s 0
    have h1 : pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨ℓ.val, by omega⟩ 2) =
        if oddCubeMap ⟨ℓ.val, by omega⟩ 2 = ⟨j.val, by omega⟩ then 1 else 0 := hdp_s 1
    have h2 : pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨ℓ.val, by omega⟩ 3) =
        if oddCubeMap ⟨ℓ.val, by omega⟩ 3 = ⟨j.val, by omega⟩ then 1 else 0 := hdp_s 2
    rw [hmatch_lo ℓ (WPsiP 1) (hWPsi_vars 1), hmatch_lo ℓ (WPsiP 2) (hWPsi_vars 2),
      hmatch_lo ℓ (WPsiP 3) (hWPsi_vars 3), hmatch_lo ℓ (WPsiP 7) (hWPsi_vars 7),
      hcr_7] at hsum_num
    change embO (toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (WPsiP 1))) *
        pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨ℓ.val, by omega⟩ 1) +
      (embO (toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (WPsiP 2))) *
        pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨ℓ.val, by omega⟩ 2) +
      (embO (toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (WPsiP 3))) *
        pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨ℓ.val, by omega⟩ 3) +
      embO (toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (WPsiP 7))) *
        pderivFrac ⟨1 + j.val, by omega⟩ (oddTuple P ⟨4 + ℓ.val, by omega⟩))) = 0 at hsum_num
    rw [h0, h1, h2] at hsum_num
    rw [Fin.sum_univ_three]
    simp only [RAt, rAtOdd, map_div₀]
    apply mul_left_cancel₀ hW7_ne
    rw [mul_add, mul_add]
    have hif : ∀ (p : Prop) [Decidable p] (a b : RatF (Fin 11) K),
        b ≠ 0 → b * (if p then -(a / b) else 0) = -(a * (if p then 1 else 0)) := fun p _ a b hb ↦ by
      split_ifs <;> [field_simp; ring]
    rw [hif _ _ _ hW7_ne, hif _ _ _ hW7_ne, hif _ _ _ hW7_ne]
    change embO (toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (WPsiP 7))) *
        pderivFrac ⟨1 + j.val, by omega⟩ (oddTuple P ⟨4 + ℓ.val, by omega⟩) =
      -(embO (toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (WPsiP 1))) *
        if oddCubeMap ⟨ℓ.val, by omega⟩ 1 = ⟨j.val, by omega⟩ then 1 else 0) +
      -(embO (toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (WPsiP 2))) *
        if oddCubeMap ⟨ℓ.val, by omega⟩ 2 = ⟨j.val, by omega⟩ then 1 else 0) +
      -(embO (toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (WPsiP 3))) *
        if oddCubeMap ⟨ℓ.val, by omega⟩ 3 = ⟨j.val, by omega⟩ then 1 else 0)
    linear_combination hsum_num
  -- Step 2: From `pderivFrac (1 + j) (d.phiCube (4 + u)) = 0` (`j ≠ u`), derive all 8 ratio identities!
  have hup_rel : ∀ (u j : Fin 4), j ≠ u →
      ∑ k : Fin 3, WPhi u (ParityPencilData.evenSlot3 k) *
        (∑ s : Fin 3, if oddCubeMap ⟨(upperLow u k).val, by omega⟩ ⟨1 + s.val, by omega⟩ = ⟨j.val, by omega⟩ then
          -RAt (upperLow u k) s else 0) = 0 := by
    intro u j hju
    have hpsi_z : pderivFrac ⟨1 + j.val, by omega⟩ (d.psiCube ⟨4 + u.val, by omega⟩) = 0 := by
      rw [pderivFrac_psiCube_eq d hirr hMA hvars hGA ⟨4 + u.val, by omega⟩ ⟨1 + j.val, by omega⟩]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hso : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by
        have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hs; simp at this; tauto
      rcases hso with rfl | rfl | rfl | rfl
      · have hne : upperRaw u 1 ≠ ⟨1 + j.val, by omega⟩ := by fin_cases u <;> fin_cases j <;> decide
        rw [show cubeRestrict P ⟨4 + u.val, by omega⟩ 1 = toRat (X (upperRaw u 1)) from
            cubeRestrict_upper_raw P u 1, pderivFrac_toRat, pderiv_X, Pi.single_apply,
          ite_eq_right hne, toRat_zero, mul_zero]
      · have hne : upperRaw u 2 ≠ ⟨1 + j.val, by omega⟩ := by fin_cases u <;> fin_cases j <;> decide
        rw [show cubeRestrict P ⟨4 + u.val, by omega⟩ 2 = toRat (X (upperRaw u 2)) from
            cubeRestrict_upper_raw P u 2, pderivFrac_toRat, pderiv_X, Pi.single_apply,
          ite_eq_right hne, toRat_zero, mul_zero]
      · have hne : upperRaw u 3 ≠ ⟨1 + j.val, by omega⟩ := by fin_cases u <;> fin_cases j <;> decide
        rw [show cubeRestrict P ⟨4 + u.val, by omega⟩ 3 = toRat (X (upperRaw u 3)) from
            cubeRestrict_upper_raw P u 3, pderivFrac_toRat, pderiv_X, Pi.single_apply,
          ite_eq_right hne, toRat_zero, mul_zero]
      · rw [cubeRestrict_upper_seven P u, hnone j, mul_zero]
    have hphi_z : pderivFrac ⟨1 + j.val, by omega⟩ (d.phiCube ⟨4 + u.val, by omega⟩) = 0 := by
      rw [d.phiCube_eq_psiCube hirr hMA hvars hGA ⟨4 + u.val, by omega⟩]; exact hpsi_z
    rw [pderivFrac_phiCube_eq d hirr hMA hvars hGA ⟨4 + u.val, by omega⟩ ⟨1 + j.val, by omega⟩] at hphi_z
    have hB_ne : aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) d.B ≠ 0 :=
      d.aeval_B_cubeRestrict_ne_zero hirr hMA hvars hGA ⟨4 + u.val, by omega⟩
    have hsum_num : ∑ s ∈ evenSlots, aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) (WPhiP s) *
        pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨4 + u.val, by omega⟩ s) = 0 := by
      have h1 := congrArg (· * aeval (cubeRestrict P ⟨4 + u.val, by omega⟩) d.B ^ 2) hphi_z
      rw [zero_mul, Finset.sum_mul] at h1
      refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) h1
      dsimp only [WPhiP, wPhiPoly]; field_simp
    have heven_exp : (evenSlots : Finset (Fin 8)) = {0, 4, 5, 6} := by decide
    rw [heven_exp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hsum_num
    have h0z : pderivFrac ⟨1 + j.val, by omega⟩ (cubeRestrict P ⟨4 + u.val, by omega⟩ 0) = 0 := by
      have hcr0 : cubeRestrict P ⟨4 + u.val, by omega⟩ 0 = toRat (X ⟨1 + u.val, by omega⟩) := by
        fin_cases u <;> rfl
      have hne : (⟨1 + u.val, by omega⟩ : Fin 11) ≠ ⟨1 + j.val, by omega⟩ := fun h ↦
        hju (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).symm
      rw [hcr0, pderivFrac_toRat, pderiv_X, Pi.single_apply,
        ite_eq_right hne, toRat_zero]
    rw [h0z, mul_zero, zero_add] at hsum_num
    have hcr_low : ∀ k : Fin 3, cubeRestrict P ⟨4 + u.val, by omega⟩ (ParityPencilData.evenSlot3 k) =
        oddTuple P ⟨4 + (upperLow u k).val, by omega⟩ := fun k ↦ by fin_cases u <;> fin_cases k <;> rfl
    apply embO.injective
    rw [map_zero, map_sum, Fin.sum_univ_three]
    rw [hmatch_up u (WPhiP 4) (hWPhi_vars 4), hmatch_up u (WPhiP 5) (hWPhi_vars 5),
      hmatch_up u (WPhiP 6) (hWPhi_vars 6),
      show (4 : Fin 8) = ParityPencilData.evenSlot3 0 from rfl,
      show (5 : Fin 8) = ParityPencilData.evenSlot3 1 from rfl,
      show (6 : Fin 8) = ParityPencilData.evenSlot3 2 from rfl,
      hcr_low 0, hcr_low 1, hcr_low 2, hdw_eq, hdw_eq, hdw_eq] at hsum_num
    simp only [map_mul, map_sum, apply_ite embO, map_neg, map_zero, WPhi, wPhiAt]
    linear_combination hsum_num
  -- Extract the 8 explicit ratio equations (without unfolding `WPhi`/`RAt`!)!
  have hrel_simp : ∀ (u j : Fin 4) (k1 k2 : Fin 3) (s1 s2 : Fin 3), j ≠ u →
      (∀ k : Fin 3, ∀ s : Fin 3,
        oddCubeMap ⟨(upperLow u k).val, by omega⟩ ⟨1 + s.val, by omega⟩ = ⟨j.val, by omega⟩ ↔
          (k = k1 ∧ s = s1) ∨ (k = k2 ∧ s = s2)) →
      k1 ≠ k2 →
      WPhi u (ParityPencilData.evenSlot3 k1) / WPhi u (ParityPencilData.evenSlot3 k2) =
        -RAt (upperLow u k2) s2 / RAt (upperLow u k1) s1 := by
    intro u j k1 k2 s1 s2 hju hiff hk12
    have h := hup_rel u j hju
    have hinner : ∀ k : Fin 3,
        (∑ s : Fin 3, if oddCubeMap ⟨(upperLow u k).val, by omega⟩ ⟨1 + s.val, by omega⟩ = ⟨j.val, by omega⟩ then
          -RAt (upperLow u k) s else 0) =
        (if k = k1 then -RAt (upperLow u k1) s1 else 0) +
        (if k = k2 then -RAt (upperLow u k2) s2 else 0) := by
      intro k
      by_cases h1 : k = k1
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right hk12, add_zero, Finset.sum_eq_single s1]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff k s1).mpr (Or.inl ⟨rfl, rfl⟩)) h)]
        · intro s _ hs
          rw [ite_eq_right_iff.mpr fun hm ↦ False.elim (by
            rcases (hiff k s).mp hm with ⟨_, rfl⟩ | ⟨hkk, _⟩
            · exact hs rfl
            · exact hk12 hkk)]
        · intro hm; exact absurd (mem_univ _) hm
      · by_cases h2 : k = k2
        · subst h2
          rw [ite_eq_right h1, ite_eq_left rfl, zero_add, Finset.sum_eq_single s2]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff k s2).mpr (Or.inr ⟨rfl, rfl⟩)) h)]
          · intro s _ hs
            rw [ite_eq_right_iff.mpr fun hm ↦ False.elim (by
              rcases (hiff k s).mp hm with ⟨hkk, _⟩ | ⟨_, rfl⟩
              · exact h1 hkk
              · exact hs rfl)]
          · intro hm; exact absurd (mem_univ _) hm
        · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
          refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun hm ↦ False.elim (by
            rcases (hiff k s).mp hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact h1 rfl
            · exact h2 rfl)
    simp_rw [hinner] at h
    have hsum2 : ∑ k : Fin 3, WPhi u (ParityPencilData.evenSlot3 k) *
          ((if k = k1 then -RAt (upperLow u k1) s1 else 0) +
           (if k = k2 then -RAt (upperLow u k2) s2 else 0)) =
        WPhi u (ParityPencilData.evenSlot3 k1) * (-RAt (upperLow u k1) s1) +
        WPhi u (ParityPencilData.evenSlot3 k2) * (-RAt (upperLow u k2) s2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single k1 (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero])
            (fun hm ↦ absurd (mem_univ _) hm),
          Finset.sum_eq_single k2 (fun k _ hk ↦ by rw [ite_eq_right hk, mul_zero])
            (fun hm ↦ absurd (mem_univ _) hm),
          ite_eq_left rfl, ite_eq_left rfl]
    rw [hsum2] at h
    have hne1 : WPhi u (ParityPencilData.evenSlot3 k2) ≠ 0 :=
      hWPhi_ne u (ParityPencilData.evenSlot3 k2) (by fin_cases k2 <;> decide)
    have hne2 : RAt (upperLow u k1) s1 ≠ 0 := hRAt_ne _ _
    rw [div_eq_div_iff hne1 hne2]; linear_combination -h
  exact ⟨hrel_simp 0 1 0 1 1 1 (by decide) (by decide) (by decide),
    hrel_simp 0 2 0 2 2 1 (by decide) (by decide) (by decide),
    hrel_simp 0 3 1 2 2 2 (by decide) (by decide) (by decide),
    hrel_simp 3 0 0 1 0 0 (by decide) (by decide) (by decide),
    hrel_simp 3 1 0 2 1 0 (by decide) (by decide) (by decide),
    hrel_simp 3 2 1 2 1 1 (by decide) (by decide) (by decide),
    hrel_simp 1 2 0 2 2 1 (by decide) (by decide) (by decide),
    hrel_simp 1 0 0 1 0 0 (by decide) (by decide) (by decide)⟩

private theorem rename_oddCubeMap_lo_ne_zero {Q : MvPolynomial (Fin 8) K}
    (ℓ : Fin 4) (hQ : Q.vars ⊆ oddSlots) (hQ0 : Q ≠ 0) :
    rename (oddCubeMap ⟨ℓ.val, by omega⟩) Q ≠ 0 := by
  intro h0; apply hQ0
  let f := oddCubeMap ⟨ℓ.val, by omega⟩
  let g : Fin 8 → Fin 8 := fun y ↦
    if y = f 1 then 1 else if y = f 2 then 2 else if y = f 3 then 3 else if y = f 7 then 7 else 0
  have hgf : ∀ s ∈ oddSlots, g (f s) = s := by
    have hinj := oddCubeMap_lo_inj_on_odd ℓ; intro s hs
    have hso : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by
      have : s ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := hs; simp at this; tauto
    rcases hso with rfl | rfl | rfl | rfl
    · simp [g]
    · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 2 1 (by decide) (by decide) h) (by decide)), ite_true]
    · simp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 3 1 (by decide) (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 3 2 (by decide) (by decide) h) (by decide)), ite_true]
    · simp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 7 1 (by decide) (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 7 2 (by decide) (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 7 3 (by decide) (by decide) h) (by decide)), ite_true]
  have hcomp := congrArg (rename g) h0; rw [map_zero, rename_rename] at hcomp
  have hid : rename (g ∘ f) Q = Q := by
    conv_rhs => rw [← aeval_X_left_apply Q]
    rw [rename_eq_aeval]
    exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hQ hs)]
  rwa [hid] at hcomp

private theorem rename_oddCubeMap_up_ne_zero {Q : MvPolynomial (Fin 8) K}
    (u : Fin 4) (hQ : Q.vars ⊆ evenSlots) (hQ0 : Q ≠ 0) :
    rename (oddCubeMap ⟨4 + u.val, by omega⟩) Q ≠ 0 := by
  intro h0; apply hQ0
  let f := oddCubeMap ⟨4 + u.val, by omega⟩
  let g : Fin 8 → Fin 8 := fun y ↦
    if y = f 0 then 0 else if y = f 4 then 4 else if y = f 5 then 5 else if y = f 6 then 6 else 0
  have hgf : ∀ s ∈ evenSlots, g (f s) = s := by
    have hinj := oddCubeMap_up_inj_on_even u; intro s hs
    have hso : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
      have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
    rcases hso with rfl | rfl | rfl | rfl
    · simp [g]
    · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 4 0 (by decide) (by decide) h) (by decide)), ite_true]
    · simp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 5 0 (by decide) (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 5 4 (by decide) (by decide) h) (by decide)), ite_true]
    · simp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 0 (by decide) (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 4 (by decide) (by decide) h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 5 (by decide) (by decide) h) (by decide)), ite_true]
  have hcomp := congrArg (rename g) h0; rw [map_zero, rename_rename] at hcomp
  have hid : rename (g ∘ f) Q = Q := by
    conv_rhs => rw [← aeval_X_left_apply Q]
    rw [rename_eq_aeval]
    exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hQ hs)]
  rwa [hid] at hcomp

private theorem odd_ratios_two_var_of_top_indep [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    (hnone : ∀ j0 : Fin 4, pderivFrac ⟨1 + j0.val, by omega⟩ (solCoord P 15) = 0) :
    ∃ p0 q0 p1 q1 p2 q2 : MvPolynomial (Fin 8) K,
      p0 ≠ 0 ∧ q0 ≠ 0 ∧ p1 ≠ 0 ∧ q1 ≠ 0 ∧ p2 ≠ 0 ∧ q2 ≠ 0 ∧
      p0.vars ⊆ {1, 7} ∧ q0.vars ⊆ {1, 7} ∧
      p1.vars ⊆ {2, 7} ∧ q1.vars ⊆ {2, 7} ∧
      p2.vars ⊆ {3, 7} ∧ q2.vars ⊆ {3, 7} ∧
      toRat (wPsiPoly d 1) / toRat (wPsiPoly d 7) = toRat p0 / toRat q0 ∧
      toRat (wPsiPoly d 2) / toRat (wPsiPoly d 7) = toRat p1 / toRat q1 ∧
      toRat (wPsiPoly d 3) / toRat (wPsiPoly d 7) = toRat p2 / toRat q2 := by
  obtain ⟨hrel_01, hrel_02, -, hrel_30, hrel_31, -, hrel_12, hrel_10⟩ :=
    odd_ratios_eight_of_top_indep d hirr hMA hvars hGA hr4 hnone
  let R : Fin 3 → RatF (Fin 8) K := fun s ↦
    toRat (wPsiPoly d ⟨1 + s.val, by omega⟩) / toRat (wPsiPoly d 7)
  have hWPhi_vars : ∀ s, (wPhiPoly d s).vars ⊆ evenSlots := fun s ↦ by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ ?_)
    · exact (vars_mul _ _).trans (union_subset d.hB_vars ((vars_pderiv_subset s d.A).trans d.hA_vars))
    · exact (vars_mul _ _).trans (union_subset d.hA_vars ((vars_pderiv_subset s d.B).trans d.hB_vars))
  have hWPsi_vars : ∀ s, (wPsiPoly d s).vars ⊆ oddSlots := fun s ↦ by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ ?_)
    · exact (vars_mul _ _).trans (union_subset d.hC_vars ((vars_pderiv_subset s d.D).trans d.hD_vars))
    · exact (vars_mul _ _).trans (union_subset d.hD_vars ((vars_pderiv_subset s d.C_p).trans d.hC_vars))
  have hWPsi7_ne : ∀ ℓ : Fin 4, toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (wPsiPoly d 7)) ≠ 0 := fun ℓ ↦
    toRat_ne_zero_iff.mpr (rename_oddCubeMap_lo_ne_zero ℓ (hWPsi_vars 7) (d.wronskian_odd_ne_zero hirr hvars (by decide)))
  have hRAt_ne : ∀ (ℓ : Fin 4) (s : Fin 3), rAtOdd d ℓ s ≠ 0 := fun ℓ s ↦
    div_ne_zero (toRat_ne_zero_iff.mpr (rename_oddCubeMap_lo_ne_zero ℓ
      (hWPsi_vars _) (d.wronskian_odd_ne_zero hirr hvars (by fin_cases s <;> decide)))) (hWPsi7_ne ℓ)
  have hWPhi_pderiv0 : ∀ (u : Fin 4) (s v : Fin 8),
      (∀ t ∈ evenSlots, oddCubeMap ⟨4 + u.val, by omega⟩ t ≠ v) →
      pderivFrac v (wPhiAt d u s) = 0 := fun u s v hv ↦ by
    have hv_not : v ∉ (rename (oddCubeMap ⟨4 + u.val, by omega⟩) (wPhiPoly d s)).vars := fun hmem ↦ by
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
      exact hv t (hWPhi_vars s ht) heq
    simp only [wPhiAt]
    rw [pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars hv_not, toRat_zero]
  have hRAt_pderiv0 : ∀ (ℓ : Fin 4) (s : Fin 3) (v : Fin 8),
      (∀ t ∈ oddSlots, oddCubeMap ⟨ℓ.val, by omega⟩ t ≠ v) →
      pderivFrac v (rAtOdd d ℓ s) = 0 := fun ℓ s v hv ↦ by
    have hv1 : v ∉ (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (wPsiPoly d ⟨1 + s.val, by omega⟩)).vars := fun hmem ↦ by
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
      exact hv t (hWPsi_vars _ ht) heq
    have hv2 : v ∉ (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (wPsiPoly d 7)).vars := fun hmem ↦ by
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
      exact hv t (hWPsi_vars _ ht) heq
    simp only [rAtOdd, pderivFrac_div, pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars hv1,
      pderiv_eq_zero_of_notMem_vars hv2, toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
  have hR_pderiv_of_RAt : ∀ (ℓ : Fin 4) (s : Fin 3) (t : Fin 8), t ∈ oddSlots →
      pderivFrac (oddCubeMap ⟨ℓ.val, by omega⟩ t) (rAtOdd d ℓ s) = 0 → pderivFrac t (R s) = 0 := by
    intro ℓ s t ht h0
    have hd1 := pderiv_rename_of_injOn (fun a ha b hb ↦ oddCubeMap_lo_inj_on_odd ℓ a b ha hb)
      (Q := wPsiPoly d ⟨1 + s.val, by omega⟩) (hWPsi_vars ⟨1 + s.val, by omega⟩) (oddCubeMap ⟨ℓ.val, by omega⟩ t)
    have hd2 := pderiv_rename_of_injOn (fun a ha b hb ↦ oddCubeMap_lo_inj_on_odd ℓ a b ha hb)
      (Q := wPsiPoly d 7) (hWPsi_vars 7) (oddCubeMap ⟨ℓ.val, by omega⟩ t)
    rw [Finset.sum_eq_single t (fun x hx hxt ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (oddCubeMap_lo_inj_on_odd ℓ x t hx ht h) hxt])
      (fun h ↦ absurd ht h), ite_eq_left rfl] at hd1 hd2
    simp only [rAtOdd, pderivFrac_div, pderivFrac_toRat, hd1, hd2, div_eq_zero_iff] at h0
    have hnum : toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (pderiv t (wPsiPoly d ⟨1 + s.val, by omega⟩))) *
        toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (wPsiPoly d 7)) -
        toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (wPsiPoly d ⟨1 + s.val, by omega⟩)) *
        toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (pderiv t (wPsiPoly d 7))) = 0 :=
      h0.resolve_right (pow_ne_zero 2 (hWPsi7_ne ℓ))
    have hpol : rename (oddCubeMap ⟨ℓ.val, by omega⟩)
        (pderiv t (wPsiPoly d ⟨1 + s.val, by omega⟩) * wPsiPoly d 7 -
          wPsiPoly d ⟨1 + s.val, by omega⟩ * pderiv t (wPsiPoly d 7)) = 0 := by
      apply toRat_injective
      simpa only [map_sub, map_mul, toRat_zero] using hnum
    have hvars_diff : (pderiv t (wPsiPoly d ⟨1 + s.val, by omega⟩) * wPsiPoly d 7 -
        wPsiPoly d ⟨1 + s.val, by omega⟩ * pderiv t (wPsiPoly d 7)).vars ⊆ oddSlots := by
      classical
      refine (vars_sub_subset _).trans (union_subset ?_ ?_)
      · exact (vars_mul _ _).trans (union_subset ((vars_pderiv_subset _ _).trans (hWPsi_vars _)) (hWPsi_vars 7))
      · exact (vars_mul _ _).trans (union_subset (hWPsi_vars _) ((vars_pderiv_subset _ _).trans (hWPsi_vars 7)))
    have hpol0 : pderiv t (wPsiPoly d ⟨1 + s.val, by omega⟩) * wPsiPoly d 7 -
        wPsiPoly d ⟨1 + s.val, by omega⟩ * pderiv t (wPsiPoly d 7) = 0 := by
      by_contra hne; exact rename_oddCubeMap_lo_ne_zero ℓ hvars_diff hne hpol
    simp only [R, pderivFrac_div, pderivFrac_toRat]
    rw [show toRat (pderiv t (wPsiPoly d ⟨1 + s.val, by omega⟩)) * toRat (wPsiPoly d 7) -
        toRat (wPsiPoly d ⟨1 + s.val, by omega⟩) * toRat (pderiv t (wPsiPoly d 7)) = 0 by
      simpa only [toRat_sub, toRat_mul, toRat_zero] using congrArg toRat hpol0, zero_div]
  have hkill_den : ∀ (v : Fin 8) (a b c d' : RatF (Fin 8) K),
      a / b = -c / d' → c ≠ 0 → d' ≠ 0 →
      pderivFrac v a = 0 → pderivFrac v b = 0 → pderivFrac v c = 0 → pderivFrac v d' = 0 := by
    intro v a b c d' heq hc hd' ha hb hc0
    have h1 := congrArg (pderivFrac v) heq
    rw [pderivFrac_div, pderivFrac_div, pderivFrac_neg, ha, hb, hc0] at h1
    simp only [zero_mul, mul_zero, sub_self, zero_div, neg_zero, zero_sub, neg_mul, neg_neg] at h1
    have hnum := (div_eq_zero_iff.mp h1.symm).resolve_right (pow_ne_zero 2 hd')
    exact (mul_eq_zero.mp hnum).resolve_left hc
  have hno_ev : ∀ (u : Fin 4) (v : Fin 8),
      oddCubeMap ⟨4 + u.val, by omega⟩ 0 ≠ v → oddCubeMap ⟨4 + u.val, by omega⟩ 4 ≠ v →
      oddCubeMap ⟨4 + u.val, by omega⟩ 5 ≠ v → oddCubeMap ⟨4 + u.val, by omega⟩ 6 ≠ v →
      ∀ t ∈ evenSlots, oddCubeMap ⟨4 + u.val, by omega⟩ t ≠ v := by
    intro u v h0 h4 h5 h6 t ht
    have hso : t = 0 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by
      have : t ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := ht; simp at this; tauto
    rcases hso with rfl | rfl | rfl | rfl <;> assumption
  have hno_od : ∀ (ℓ : Fin 4) (v : Fin 8),
      oddCubeMap ⟨ℓ.val, by omega⟩ 1 ≠ v → oddCubeMap ⟨ℓ.val, by omega⟩ 2 ≠ v →
      oddCubeMap ⟨ℓ.val, by omega⟩ 3 ≠ v → oddCubeMap ⟨ℓ.val, by omega⟩ 7 ≠ v →
      ∀ t ∈ oddSlots, oddCubeMap ⟨ℓ.val, by omega⟩ t ≠ v := by
    intro ℓ v h1 h2 h3 h7 t ht
    have hso : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 7 := by
      have : t ∈ ({1, 2, 3, 7} : Finset (Fin 8)) := ht; simp at this; tauto
    rcases hso with rfl | rfl | rfl | rfl <;> assumption
  have hR0_d2 : pderivFrac 2 (R 0) = 0 :=
    hR_pderiv_of_RAt 1 0 2 (by decide) (by
      rw [show oddCubeMap ⟨(1 : Fin 4).val, by omega⟩ 2 = 1 by decide]
      exact hkill_den 1 _ _ _ _ hrel_30 (hRAt_ne 2 0) (hRAt_ne 1 0)
        (hWPhi_pderiv0 3 4 1 (hno_ev 3 1 (by decide) (by decide) (by decide) (by decide)))
        (hWPhi_pderiv0 3 5 1 (hno_ev 3 1 (by decide) (by decide) (by decide) (by decide)))
        (hRAt_pderiv0 2 0 1 (hno_od 2 1 (by decide) (by decide) (by decide) (by decide))))
  have hR0_d3 : pderivFrac 3 (R 0) = 0 :=
    hR_pderiv_of_RAt 0 0 3 (by decide) (by
      rw [show oddCubeMap ⟨(0 : Fin 4).val, by omega⟩ 3 = 2 by decide]
      exact hkill_den 2 _ _ _ _ hrel_10 (hRAt_ne 1 0) (hRAt_ne 0 0)
        (hWPhi_pderiv0 1 4 2 (hno_ev 1 2 (by decide) (by decide) (by decide) (by decide)))
        (hWPhi_pderiv0 1 5 2 (hno_ev 1 2 (by decide) (by decide) (by decide) (by decide)))
        (hRAt_pderiv0 1 0 2 (hno_od 1 2 (by decide) (by decide) (by decide) (by decide))))
  have hR1_d1 : pderivFrac 1 (R 1) = 0 :=
    hR_pderiv_of_RAt 1 1 1 (by decide) (by
      rw [show oddCubeMap ⟨(1 : Fin 4).val, by omega⟩ 1 = 0 by decide]
      exact hkill_den 0 _ _ _ _ hrel_31 (hRAt_ne 3 0) (hRAt_ne 1 1)
        (hWPhi_pderiv0 3 4 0 (hno_ev 3 0 (by decide) (by decide) (by decide) (by decide)))
        (hWPhi_pderiv0 3 6 0 (hno_ev 3 0 (by decide) (by decide) (by decide) (by decide)))
        (hRAt_pderiv0 3 0 0 (hno_od 3 0 (by decide) (by decide) (by decide) (by decide))))
  have hR1_d3 : pderivFrac 3 (R 1) = 0 :=
    hR_pderiv_of_RAt 0 1 3 (by decide) (by
      rw [show oddCubeMap ⟨(0 : Fin 4).val, by omega⟩ 3 = 2 by decide]
      exact hkill_den 2 _ _ _ _ hrel_01 (hRAt_ne 1 1) (hRAt_ne 0 1)
        (hWPhi_pderiv0 0 4 2 (hno_ev 0 2 (by decide) (by decide) (by decide) (by decide)))
        (hWPhi_pderiv0 0 5 2 (hno_ev 0 2 (by decide) (by decide) (by decide) (by decide)))
        (hRAt_pderiv0 1 1 2 (hno_od 1 2 (by decide) (by decide) (by decide) (by decide))))
  have hR2_d1 : pderivFrac 1 (R 2) = 0 :=
    hR_pderiv_of_RAt 0 2 1 (by decide) (by
      rw [show oddCubeMap ⟨(0 : Fin 4).val, by omega⟩ 1 = 0 by decide]
      exact hkill_den 0 _ _ _ _ hrel_12 (hRAt_ne 3 1) (hRAt_ne 0 2)
        (hWPhi_pderiv0 1 4 0 (hno_ev 1 0 (by decide) (by decide) (by decide) (by decide)))
        (hWPhi_pderiv0 1 6 0 (hno_ev 1 0 (by decide) (by decide) (by decide) (by decide)))
        (hRAt_pderiv0 3 1 0 (hno_od 3 0 (by decide) (by decide) (by decide) (by decide))))
  have hR2_d2 : pderivFrac 2 (R 2) = 0 :=
    hR_pderiv_of_RAt 0 2 2 (by decide) (by
      rw [show oddCubeMap ⟨(0 : Fin 4).val, by omega⟩ 2 = 1 by decide]
      exact hkill_den 1 _ _ _ _ hrel_02 (hRAt_ne 2 1) (hRAt_ne 0 2)
        (hWPhi_pderiv0 0 4 1 (hno_ev 0 1 (by decide) (by decide) (by decide) (by decide)))
        (hWPhi_pderiv0 0 6 1 (hno_ev 0 1 (by decide) (by decide) (by decide) (by decide)))
        (hRAt_pderiv0 2 1 1 (hno_od 2 1 (by decide) (by decide) (by decide) (by decide))))
  have hR_off : ∀ (s : Fin 3) (v : Fin 8), v ∉ oddSlots → pderivFrac v (R s) = 0 := fun s v hv ↦ by
    have hv1 : v ∉ (wPsiPoly d ⟨1 + s.val, by omega⟩).vars := fun h ↦ hv (hWPsi_vars _ h)
    have hv2 : v ∉ (wPsiPoly d 7).vars := fun h ↦ hv (hWPsi_vars 7 h)
    simp only [R, pderivFrac_div, pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars hv1,
      pderiv_eq_zero_of_notMem_vars hv2, toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
  have hfin8 : ∀ v : Fin 8, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by decide
  obtain ⟨p0, q0, hq0_ne, -, hp0_v, hq0_v, hR0_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero
    (S := ({1, 7} : Finset (Fin 8))) (f := R 0) fun v hv ↦ by
      rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hR_off 0 0 (by decide)
      · exact absurd (by decide) hv
      · exact hR0_d2
      · exact hR0_d3
      · exact hR_off 0 4 (by decide)
      · exact hR_off 0 5 (by decide)
      · exact hR_off 0 6 (by decide)
      · exact absurd (by decide) hv
  obtain ⟨p1, q1, hq1_ne, -, hp1_v, hq1_v, hR1_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero
    (S := ({2, 7} : Finset (Fin 8))) (f := R 1) fun v hv ↦ by
      rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hR_off 1 0 (by decide)
      · exact hR1_d1
      · exact absurd (by decide) hv
      · exact hR1_d3
      · exact hR_off 1 4 (by decide)
      · exact hR_off 1 5 (by decide)
      · exact hR_off 1 6 (by decide)
      · exact absurd (by decide) hv
  obtain ⟨p2, q2, hq2_ne, -, hp2_v, hq2_v, hR2_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero
    (S := ({3, 7} : Finset (Fin 8))) (f := R 2) fun v hv ↦ by
      rcases hfin8 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hR_off 2 0 (by decide)
      · exact hR2_d1
      · exact hR2_d2
      · exact absurd (by decide) hv
      · exact hR_off 2 4 (by decide)
      · exact hR_off 2 5 (by decide)
      · exact hR_off 2 6 (by decide)
      · exact absurd (by decide) hv
  have hR_ne : ∀ s : Fin 3, R s ≠ 0 := fun s ↦ div_ne_zero
    (toRat_ne_zero_iff.mpr (d.wronskian_odd_ne_zero hirr hvars (by fin_cases s <;> decide)))
    (toRat_ne_zero_iff.mpr (d.wronskian_odd_ne_zero hirr hvars (by decide)))
  have hp0_ne : p0 ≠ 0 := fun h ↦ hR_ne 0 (by rw [hR0_eq, h, toRat_zero, zero_div])
  have hp1_ne : p1 ≠ 0 := fun h ↦ hR_ne 1 (by rw [hR1_eq, h, toRat_zero, zero_div])
  have hp2_ne : p2 ≠ 0 := fun h ↦ hR_ne 2 (by rw [hR2_eq, h, toRat_zero, zero_div])
  exact ⟨p0, q0, p1, q1, p2, q2, hp0_ne, hq0_ne, hp1_ne, hq1_ne, hp2_ne, hq2_ne,
    hp0_v, hq0_v, hp1_v, hq1_v, hp2_v, hq2_v, hR0_eq, hR1_eq, hR2_eq⟩

private theorem odd_ratios_alt_of_top_indep [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4)
    (hnone : ∀ j0 : Fin 4, pderivFrac ⟨1 + j0.val, by omega⟩ (solCoord P 15) = 0) :
    ∃ p1 q1 : MvPolynomial (Fin 8) K,
      q1 ≠ 0 ∧ p1.vars ⊆ {2, 7} ∧ q1.vars ⊆ {2, 7} ∧
      ∀ k : Fin 3,
        (d.revData.B * pderiv (ParityPencilData.evenSlot3 k) d.revData.A -
            d.revData.A * pderiv (ParityPencilData.evenSlot3 k) d.revData.B) *
          rename (fun v ↦ if v = 2 then ParityPencilData.evenSlot3 k else 0) q1 =
        (if k = 1 then (1 : MvPolynomial (Fin 8) K) else -1) *
          rename (fun v ↦ if v = 2 then ParityPencilData.evenSlot3 k else 0) p1 *
          (d.revData.B * pderiv 0 d.revData.A - d.revData.A * pderiv 0 d.revData.B) := by
  obtain ⟨hrel_01, hrel_02, hrel_03, hrel_30, hrel_31, hrel_32, -, -⟩ :=
    odd_ratios_eight_of_top_indep d hirr hMA hvars hGA hr4 hnone
  obtain ⟨p0, q0, p1, q1, p2, q2, hp0_ne, hq0_ne, hp1_ne, hq1_ne, hp2_ne, hq2_ne,
    hp0_v, hq0_v, hp1_v, hq1_v, hp2_v, hq2_v, hR0_eq, hR1_eq, hR2_eq⟩ :=
    odd_ratios_two_var_of_top_indep d hirr hMA hvars hGA hr4 hnone
  have hWPhi_vars : ∀ s, (wPhiPoly d s).vars ⊆ evenSlots := fun s ↦ by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ ?_)
    · exact (vars_mul _ _).trans (union_subset d.hB_vars ((vars_pderiv_subset s d.A).trans d.hA_vars))
    · exact (vars_mul _ _).trans (union_subset d.hA_vars ((vars_pderiv_subset s d.B).trans d.hB_vars))
  have hWPsi_vars : ∀ s, (wPsiPoly d s).vars ⊆ oddSlots := fun s ↦ by
    classical
    refine (vars_sub_subset _).trans (union_subset ?_ ?_)
    · exact (vars_mul _ _).trans (union_subset d.hC_vars ((vars_pderiv_subset s d.D).trans d.hD_vars))
    · exact (vars_mul _ _).trans (union_subset d.hD_vars ((vars_pderiv_subset s d.C_p).trans d.hC_vars))
  have hWPhi_ne : ∀ (u : Fin 4) (s : Fin 8), s ∈ evenSlots → wPhiAt d u s ≠ 0 := fun u s hs ↦
    toRat_ne_zero_iff.mpr (rename_oddCubeMap_up_ne_zero u (hWPhi_vars s) (d.wronskian_even_ne_zero hirr hvars hs))
  have hWPsi7_ne : ∀ ℓ : Fin 4, toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) (wPsiPoly d 7)) ≠ 0 := fun ℓ ↦
    toRat_ne_zero_iff.mpr (rename_oddCubeMap_lo_ne_zero ℓ (hWPsi_vars 7) (d.wronskian_odd_ne_zero hirr hvars (by decide)))
  have hRAt_ne : ∀ (ℓ : Fin 4) (s : Fin 3), rAtOdd d ℓ s ≠ 0 := fun ℓ s ↦
    div_ne_zero (toRat_ne_zero_iff.mpr (rename_oddCubeMap_lo_ne_zero ℓ
      (hWPsi_vars _) (d.wronskian_odd_ne_zero hirr hvars (by fin_cases s <;> decide)))) (hWPsi7_ne ℓ)
  have hRAt_pq : ∀ (ℓ : Fin 4) (s : Fin 3) (p q : MvPolynomial (Fin 8) K),
      q ≠ 0 → p.vars ⊆ oddSlots → q.vars ⊆ oddSlots →
      toRat (wPsiPoly d ⟨1 + s.val, by omega⟩) / toRat (wPsiPoly d 7) = toRat p / toRat q →
      rAtOdd d ℓ s = toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) p) /
        toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) q) := by
    intro ℓ s p q hq hpv hqv hReq
    have hW7 : toRat (wPsiPoly d 7) ≠ 0 :=
      toRat_ne_zero_iff.mpr (d.wronskian_odd_ne_zero hirr hvars (by decide))
    have hcross : wPsiPoly d ⟨1 + s.val, by omega⟩ * q = p * wPsiPoly d 7 := toRat_injective (by
      have h1 := (div_eq_div_iff hW7 (toRat_ne_zero_iff.mpr hq)).mp hReq
      simpa only [toRat_mul] using h1)
    have hren := congrArg (rename (oddCubeMap ⟨ℓ.val, by omega⟩)) hcross
    simp only [map_mul] at hren
    have hq_ren_ne : toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) q) ≠ 0 :=
      toRat_ne_zero_iff.mpr (rename_oddCubeMap_lo_ne_zero ℓ hqv hq)
    rw [rAtOdd, div_eq_div_iff (hWPsi7_ne ℓ) hq_ren_ne]
    simpa only [toRat_mul] using congrArg toRat hren
  have hRAt_p0 : ∀ ℓ : Fin 4, rAtOdd d ℓ 0 = toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) p0) /
      toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) q0) := fun ℓ ↦
    hRAt_pq ℓ 0 p0 q0 hq0_ne (hp0_v.trans (by decide)) (hq0_v.trans (by decide)) hR0_eq
  have hRAt_p1 : ∀ ℓ : Fin 4, rAtOdd d ℓ 1 = toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) p1) /
      toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) q1) := fun ℓ ↦
    hRAt_pq ℓ 1 p1 q1 hq1_ne (hp1_v.trans (by decide)) (hq1_v.trans (by decide)) hR1_eq
  have hRAt_p2 : ∀ ℓ : Fin 4, rAtOdd d ℓ 2 = toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) p2) /
      toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) q2) := fun ℓ ↦
    hRAt_pq ℓ 2 p2 q2 hq2_ne (hp2_v.trans (by decide)) (hq2_v.trans (by decide)) hR2_eq
  have hren2_ne : ∀ (a : Fin 8) (f : Fin 8 → Fin 8) (Q : MvPolynomial (Fin 8) K),
      Q.vars ⊆ {a, 7} → Q ≠ 0 → f a ≠ f 7 → rename f Q ≠ 0 := by
    intro a f Q hQ hQ0 hne h0
    apply hQ0
    let g : Fin 8 → Fin 8 := fun y ↦ if y = f a then a else 7
    have hcomp := congrArg (rename g) h0
    rw [map_zero, rename_rename] at hcomp
    have hid : rename (g ∘ f) Q = Q := by
      conv_rhs => rw [← aeval_X_left_apply Q]
      rw [rename_eq_aeval]
      refine aeval_congr_vars fun s hs ↦ ?_
      have hso : s = a ∨ s = 7 := by have := hQ hs; simp at this; exact this
      rcases hso with rfl | rfl
      · simp [g]
      · simp [g, Ne.symm hne]
    rwa [hid] at hcomp
  have hup0_prod : rAtOdd d 1 1 * rAtOdd d 2 2 * rAtOdd d 0 2 = -(rAtOdd d 0 1 * rAtOdd d 1 2 * rAtOdd d 2 1) := by
    have hprod : (wPhiAt d 0 4 / wPhiAt d 0 5) * (wPhiAt d 0 5 / wPhiAt d 0 6) = wPhiAt d 0 4 / wPhiAt d 0 6 := by
      have h5 : wPhiAt d 0 5 ≠ 0 := hWPhi_ne 0 5 (by decide)
      have h6 : wPhiAt d 0 6 ≠ 0 := hWPhi_ne 0 6 (by decide)
      field_simp
    rw [hrel_01, hrel_03, hrel_02] at hprod
    have h01 := hRAt_ne 0 1; have h12 := hRAt_ne 1 2; have h02 := hRAt_ne 0 2
    field_simp at hprod
    linear_combination hprod
  have hup0_pol :
      rename (oddCubeMap 1) p1 * rename (oddCubeMap 2) p2 * rename (oddCubeMap 0) p2 *
      rename (oddCubeMap 0) q1 * rename (oddCubeMap 1) q2 * rename (oddCubeMap 2) q1 =
      -(rename (oddCubeMap 0) p1 * rename (oddCubeMap 1) p2 * rename (oddCubeMap 2) p1 *
      rename (oddCubeMap 1) q1 * rename (oddCubeMap 2) q2 * rename (oddCubeMap 0) q2) := by
    rw [hRAt_p1 1, hRAt_p2 2, hRAt_p2 0, hRAt_p1 0, hRAt_p2 1, hRAt_p1 2] at hup0_prod
    have hne_q : ∀ (ℓ : Fin 4) (q : MvPolynomial (Fin 8) K), q.vars ⊆ oddSlots → q ≠ 0 →
        toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) q) ≠ 0 := fun ℓ q hqv hq ↦
      toRat_ne_zero_iff.mpr (rename_oddCubeMap_lo_ne_zero ℓ hqv hq)
    have h1 := hne_q 1 q1 (hq1_v.trans (by decide)) hq1_ne
    have h2 := hne_q 2 q2 (hq2_v.trans (by decide)) hq2_ne
    have h3 := hne_q 0 q2 (hq2_v.trans (by decide)) hq2_ne
    have h4 := hne_q 0 q1 (hq1_v.trans (by decide)) hq1_ne
    have h5 := hne_q 1 q2 (hq2_v.trans (by decide)) hq2_ne
    have h6 := hne_q 2 q1 (hq1_v.trans (by decide)) hq1_ne
    field_simp at hup0_prod
    apply toRat_injective
    simp only [toRat, map_neg, map_mul] at hup0_prod ⊢
    rw [show (⟨(0 : Fin 4).val, by omega⟩ : Fin 8) = 0 from rfl,
      show (⟨(1 : Fin 4).val, by omega⟩ : Fin 8) = 1 from rfl,
      show (⟨(2 : Fin 4).val, by omega⟩ : Fin 8) = 2 from rfl] at hup0_prod
    linear_combination hup0_prod
  have hR2_neg_R1 : rename (fun v ↦ if v = 3 then 2 else v) p2 * q1 =
      -(p1 * rename (fun v ↦ if v = 3 then 2 else v) q2) := by
    have hs := congrArg (rename specZMap) hup0_pol
    simp only [map_neg, map_mul, rename_rename] at hs
    have hc1 : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ {2, 7} →
        rename (specZMap ∘ oddCubeMap 1) Q = rename (specZMap ∘ oddCubeMap 0) Q := fun Q hQ ↦ by
      rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 2 ∨ v = 7 := by have := hQ hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    have hc2 : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ {3, 7} →
        rename (specZMap ∘ oddCubeMap 2) Q = rename (specZMap ∘ oddCubeMap 1) Q := fun Q hQ ↦ by
      rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 3 ∨ v = 7 := by have := hQ hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    rw [hc1 p1 hp1_v, hc1 q1 hq1_v, hc2 p2 hp2_v, hc2 q2 hq2_v] at hs
    have hfac : (rename (specZMap ∘ oddCubeMap 0) p1 * rename (specZMap ∘ oddCubeMap 0) q1 *
        rename (specZMap ∘ oddCubeMap 1) p2 * rename (specZMap ∘ oddCubeMap 1) q2) *
        (rename (specZMap ∘ oddCubeMap 0) p2 * rename (specZMap ∘ oddCubeMap 2) q1 +
          rename (specZMap ∘ oddCubeMap 2) p1 * rename (specZMap ∘ oddCubeMap 0) q2) = 0 := by
      linear_combination hs
    have hne_pre : rename (specZMap ∘ oddCubeMap 0) p1 * rename (specZMap ∘ oddCubeMap 0) q1 *
        rename (specZMap ∘ oddCubeMap 1) p2 * rename (specZMap ∘ oddCubeMap 1) q2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hren2_ne 2 _ p1 hp1_v hp1_ne (by decide)) (hren2_ne 2 _ q1 hq1_v hq1_ne (by decide)))
        (hren2_ne 3 _ p2 hp2_v hp2_ne (by decide))) (hren2_ne 3 _ q2 hq2_v hq2_ne (by decide))
    have hsum0 := (mul_eq_zero.mp hfac).resolve_left hne_pre
    have hmap_p2 : rename (specZMap ∘ oddCubeMap 0) p2 = rename (fun v ↦ if v = 3 then 2 else v) p2 := by
      rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 3 ∨ v = 7 := by have := hp2_v hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    have hmap_q2 : rename (specZMap ∘ oddCubeMap 0) q2 = rename (fun v ↦ if v = 3 then 2 else v) q2 := by
      rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 3 ∨ v = 7 := by have := hq2_v hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    have hmap_p1 : rename (specZMap ∘ oddCubeMap 2) p1 = p1 := by
      conv_rhs => rw [← aeval_X_left_apply p1]
      rw [rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 2 ∨ v = 7 := by have := hp1_v hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    have hmap_q1 : rename (specZMap ∘ oddCubeMap 2) q1 = q1 := by
      conv_rhs => rw [← aeval_X_left_apply q1]
      rw [rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 2 ∨ v = 7 := by have := hq1_v hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    rw [hmap_p2, hmap_q2, hmap_p1, hmap_q1] at hsum0
    linear_combination hsum0
  have hup3_prod : rAtOdd d 2 0 * rAtOdd d 3 1 * rAtOdd d 1 1 = -(rAtOdd d 1 0 * rAtOdd d 2 1 * rAtOdd d 3 0) := by
    have hprod : (wPhiAt d 3 4 / wPhiAt d 3 5) * (wPhiAt d 3 5 / wPhiAt d 3 6) = wPhiAt d 3 4 / wPhiAt d 3 6 := by
      have h5 : wPhiAt d 3 5 ≠ 0 := hWPhi_ne 3 5 (by decide)
      have h6 : wPhiAt d 3 6 ≠ 0 := hWPhi_ne 3 6 (by decide)
      field_simp
    rw [hrel_30, hrel_32, hrel_31] at hprod
    have h10 := hRAt_ne 1 0; have h21 := hRAt_ne 2 1; have h11 := hRAt_ne 1 1
    field_simp at hprod
    linear_combination hprod
  have hup3_pol :
      rename (oddCubeMap 2) p0 * rename (oddCubeMap 3) p1 * rename (oddCubeMap 1) p1 *
      rename (oddCubeMap 1) q0 * rename (oddCubeMap 2) q1 * rename (oddCubeMap 3) q0 =
      -(rename (oddCubeMap 1) p0 * rename (oddCubeMap 2) p1 * rename (oddCubeMap 3) p0 *
      rename (oddCubeMap 2) q0 * rename (oddCubeMap 3) q1 * rename (oddCubeMap 1) q1) := by
    rw [hRAt_p0 2, hRAt_p1 3, hRAt_p1 1, hRAt_p0 1, hRAt_p1 2, hRAt_p0 3] at hup3_prod
    have hne_q : ∀ (ℓ : Fin 4) (q : MvPolynomial (Fin 8) K), q.vars ⊆ oddSlots → q ≠ 0 →
        toRat (rename (oddCubeMap ⟨ℓ.val, by omega⟩) q) ≠ 0 := fun ℓ q hqv hq ↦
      toRat_ne_zero_iff.mpr (rename_oddCubeMap_lo_ne_zero ℓ hqv hq)
    have h1 := hne_q 2 q0 (hq0_v.trans (by decide)) hq0_ne
    have h2 := hne_q 3 q1 (hq1_v.trans (by decide)) hq1_ne
    have h3 := hne_q 1 q1 (hq1_v.trans (by decide)) hq1_ne
    have h4 := hne_q 1 q0 (hq0_v.trans (by decide)) hq0_ne
    have h5 := hne_q 2 q1 (hq1_v.trans (by decide)) hq1_ne
    have h6 := hne_q 3 q0 (hq0_v.trans (by decide)) hq0_ne
    field_simp at hup3_prod
    apply toRat_injective
    simp only [toRat, map_neg, map_mul] at hup3_prod ⊢
    rw [show (⟨(1 : Fin 4).val, by omega⟩ : Fin 8) = 1 from rfl,
      show (⟨(2 : Fin 4).val, by omega⟩ : Fin 8) = 2 from rfl,
      show (⟨(3 : Fin 4).val, by omega⟩ : Fin 8) = 3 from rfl] at hup3_prod
    linear_combination hup3_prod
  have hR0_neg_R1 : rename (fun v ↦ if v = 2 then 1 else v) p1 * q0 =
      -(p0 * rename (fun v ↦ if v = 2 then 1 else v) q1) := by
    have hs := congrArg (rename specZMap) hup3_pol
    simp only [map_neg, map_mul, rename_rename] at hs
    have hc0 : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ {1, 7} →
        rename (specZMap ∘ oddCubeMap 2) Q = rename (specZMap ∘ oddCubeMap 1) Q := fun Q hQ ↦ by
      rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 1 ∨ v = 7 := by have := hQ hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    have hc1 : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ {2, 7} →
        rename (specZMap ∘ oddCubeMap 3) Q = rename (specZMap ∘ oddCubeMap 2) Q := fun Q hQ ↦ by
      rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 2 ∨ v = 7 := by have := hQ hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    rw [hc0 p0 hp0_v, hc0 q0 hq0_v, hc1 p1 hp1_v, hc1 q1 hq1_v] at hs
    have hfac : (rename (specZMap ∘ oddCubeMap 1) p0 * rename (specZMap ∘ oddCubeMap 1) q0 *
        rename (specZMap ∘ oddCubeMap 2) p1 * rename (specZMap ∘ oddCubeMap 2) q1) *
        (rename (specZMap ∘ oddCubeMap 1) p1 * rename (specZMap ∘ oddCubeMap 3) q0 +
          rename (specZMap ∘ oddCubeMap 3) p0 * rename (specZMap ∘ oddCubeMap 1) q1) = 0 := by
      linear_combination hs
    have hne_pre : rename (specZMap ∘ oddCubeMap 1) p0 * rename (specZMap ∘ oddCubeMap 1) q0 *
        rename (specZMap ∘ oddCubeMap 2) p1 * rename (specZMap ∘ oddCubeMap 2) q1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hren2_ne 1 _ p0 hp0_v hp0_ne (by decide)) (hren2_ne 1 _ q0 hq0_v hq0_ne (by decide)))
        (hren2_ne 2 _ p1 hp1_v hp1_ne (by decide))) (hren2_ne 2 _ q1 hq1_v hq1_ne (by decide))
    have hsum0 := (mul_eq_zero.mp hfac).resolve_left hne_pre
    have hmap_p1 : rename (specZMap ∘ oddCubeMap 1) p1 = rename (fun v ↦ if v = 2 then 1 else v) p1 := by
      rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 2 ∨ v = 7 := by have := hp1_v hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    have hmap_q1 : rename (specZMap ∘ oddCubeMap 1) q1 = rename (fun v ↦ if v = 2 then 1 else v) q1 := by
      rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 2 ∨ v = 7 := by have := hq1_v hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    have hmap_p0 : rename (specZMap ∘ oddCubeMap 3) p0 = p0 := by
      conv_rhs => rw [← aeval_X_left_apply p0]
      rw [rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 1 ∨ v = 7 := by have := hp0_v hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    have hmap_q0 : rename (specZMap ∘ oddCubeMap 3) q0 = q0 := by
      conv_rhs => rw [← aeval_X_left_apply q0]
      rw [rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 1 ∨ v = 7 := by have := hq0_v hv; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    rw [hmap_p1, hmap_q1, hmap_p0, hmap_q0] at hsum0
    linear_combination hsum0
  have hrev_W : ∀ (s : Fin 8),
      d.revData.B * pderiv s d.revData.A - d.revData.A * pderiv s d.revData.B =
        CornerReversal.revPoly (wPsiPoly d (Fin.rev s)) := fun s ↦ by
    simp only [ParityPencilData.revData, CornerReversal.revPoly, wPsiPoly, map_sub, map_mul]
    have hpd : ∀ (Q : MvPolynomial (Fin 8) K), pderiv s (rename Fin.rev Q) = rename Fin.rev (pderiv (Fin.rev s) Q) := by
      intro Q
      have h := pderiv_rename_of_injOn (K := K) (Q := Q) (f := Fin.rev) (S := Finset.univ)
        (fun a _ b _ hab ↦ Fin.rev_injective hab) (Finset.subset_univ _) s
      rw [Finset.sum_eq_single (Fin.rev s)
        (fun x _ hx ↦ ite_eq_right_iff.mpr fun hEq ↦ absurd (by rw [← hEq, Fin.rev_rev]) hx)
        (fun h ↦ absurd (mem_univ _) h), ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.rev_rev s) h)] at h
      exact h
    rw [hpd d.D, hpd d.C_p]
  let fAt : Fin 8 → Fin 8 → Fin 8 := fun target v ↦ if v = 2 then target else 0
  have hrev_ratio : ∀ (k : Fin 3),
      (d.revData.B * pderiv (ParityPencilData.evenSlot3 k) d.revData.A -
          d.revData.A * pderiv (ParityPencilData.evenSlot3 k) d.revData.B) *
        rename (fAt (ParityPencilData.evenSlot3 k)) q1 =
      (if k = 1 then (1 : MvPolynomial (Fin 8) K) else -1) *
        rename (fAt (ParityPencilData.evenSlot3 k)) p1 *
        (d.revData.B * pderiv 0 d.revData.A - d.revData.A * pderiv 0 d.revData.B) := by
    intro k
    rw [hrev_W (ParityPencilData.evenSlot3 k), hrev_W 0]
    have hW7 : toRat (wPsiPoly d 7) ≠ 0 :=
      toRat_ne_zero_iff.mpr (d.wronskian_odd_ne_zero hirr hvars (by decide))
    fin_cases k
    · have hc2 : wPsiPoly d 3 * q2 = p2 * wPsiPoly d 7 := toRat_injective (by
        simpa only [toRat_mul] using (div_eq_div_iff hW7 (toRat_ne_zero_iff.mpr hq2_ne)).mp hR2_eq)
      have hpol_rev : wPsiPoly d 3 * rename (fun v ↦ if v = 2 then 3 else v) q1 =
          -(rename (fun v ↦ if v = 2 then 3 else v) p1 * wPsiPoly d 7) := by
        have hswap := congrArg (rename (fun v ↦ if v = 2 then 3 else v)) hR2_neg_R1
        simp only [map_neg, map_mul, rename_rename] at hswap
        have hsp2 : rename ((fun v ↦ if v = 2 then 3 else v) ∘ (fun v ↦ if v = 3 then 2 else v)) p2 = p2 := by
          conv_rhs => rw [← aeval_X_left_apply p2]
          rw [rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
          have : v = 3 ∨ v = 7 := by have := hp2_v hv; simp at this; exact this
          rcases this with rfl | rfl <;> rfl
        have hsq2 : rename ((fun v ↦ if v = 2 then 3 else v) ∘ (fun v ↦ if v = 3 then 2 else v)) q2 = q2 := by
          conv_rhs => rw [← aeval_X_left_apply q2]
          rw [rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
          have : v = 3 ∨ v = 7 := by have := hq2_v hv; simp at this; exact this
          rcases this with rfl | rfl <;> rfl
        rw [hsp2, hsq2] at hswap
        apply mul_right_cancel₀ hq2_ne
        linear_combination rename (fun v ↦ if v = 2 then 3 else v) q1 * hc2 + wPsiPoly d 7 * hswap
      have hr := congrArg (rename Fin.rev) hpol_rev
      simp only [map_neg, map_mul, rename_rename] at hr
      have hq1m : rename (Fin.rev ∘ fun v ↦ if v = 2 then 3 else v) q1 = rename (fAt 4) q1 := by
        rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
        have : v = 2 ∨ v = 7 := by have := hq1_v hv; simp at this; exact this
        rcases this with rfl | rfl <;> rfl
      have hp1m : rename (Fin.rev ∘ fun v ↦ if v = 2 then 3 else v) p1 = rename (fAt 4) p1 := by
        rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
        have : v = 2 ∨ v = 7 := by have := hp1_v hv; simp at this; exact this
        rcases this with rfl | rfl <;> rfl
      rw [hq1m, hp1m] at hr
      simpa [CornerReversal.revPoly, ParityPencilData.evenSlot3, Fin.rev] using hr
    · have hc1 : wPsiPoly d 2 * q1 = p1 * wPsiPoly d 7 := toRat_injective (by
        simpa only [toRat_mul] using (div_eq_div_iff hW7 (toRat_ne_zero_iff.mpr hq1_ne)).mp hR1_eq)
      have hr := congrArg (rename Fin.rev) hc1
      simp only [map_mul] at hr
      have hq1m : rename Fin.rev q1 = rename (fAt 5) q1 := by
        rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
        have : v = 2 ∨ v = 7 := by have := hq1_v hv; simp at this; exact this
        rcases this with rfl | rfl <;> rfl
      have hp1m : rename Fin.rev p1 = rename (fAt 5) p1 := by
        rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
        have : v = 2 ∨ v = 7 := by have := hp1_v hv; simp at this; exact this
        rcases this with rfl | rfl <;> rfl
      rw [hq1m, hp1m] at hr
      simpa [CornerReversal.revPoly, ParityPencilData.evenSlot3, Fin.rev] using hr
    · have hc0 : wPsiPoly d 1 * q0 = p0 * wPsiPoly d 7 := toRat_injective (by
        simpa only [toRat_mul] using (div_eq_div_iff hW7 (toRat_ne_zero_iff.mpr hq0_ne)).mp hR0_eq)
      have hpol_rev : wPsiPoly d 1 * rename (fun v ↦ if v = 2 then 1 else v) q1 =
          -(rename (fun v ↦ if v = 2 then 1 else v) p1 * wPsiPoly d 7) := by
        apply mul_right_cancel₀ hq0_ne
        linear_combination rename (fun v ↦ if v = 2 then 1 else v) q1 * hc0 + wPsiPoly d 7 * hR0_neg_R1
      have hr := congrArg (rename Fin.rev) hpol_rev
      simp only [map_neg, map_mul, rename_rename] at hr
      have hq1m : rename (Fin.rev ∘ fun v ↦ if v = 2 then 1 else v) q1 = rename (fAt 6) q1 := by
        rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
        have : v = 2 ∨ v = 7 := by have := hq1_v hv; simp at this; exact this
        rcases this with rfl | rfl <;> rfl
      have hp1m : rename (Fin.rev ∘ fun v ↦ if v = 2 then 1 else v) p1 = rename (fAt 6) p1 := by
        rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
        have : v = 2 ∨ v = 7 := by have := hp1_v hv; simp at this; exact this
        rcases this with rfl | rfl <;> rfl
      rw [hq1m, hp1m] at hr
      simpa [CornerReversal.revPoly, ParityPencilData.evenSlot3, Fin.rev] using hr
  exact ⟨p1, q1, hq1_ne, hp1_v, hq1_v, hrev_ratio⟩

/-- **Lemma 2.4**: if both `d.IsLowerRank4` and `d.revData.IsLowerRank4`, then the top vertex
`solCoord P 15` MUST depend on at least one of the four initial edge variables `x₁, x₂, x₃, x₄`
(`1 + j0 : Fin 11`)! -/
theorem exists_pderiv_top_ne_zero [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4) (hr4_rev : d.revData.IsLowerRank4) :
    ∃ j0 : Fin 4, pderivFrac ⟨1 + j0.val, by omega⟩ (solCoord P 15) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨p1, q1, hq1_ne, hp1_v, hq1_v, hrev_ratio⟩ :=
    odd_ratios_alt_of_top_indep d hirr hMA hvars hGA hr4 hnone
  let fAt : Fin 8 → Fin 8 → Fin 8 := fun target v ↦ if v = 2 then target else 0
  have hren2_ne : ∀ (a : Fin 8) (f : Fin 8 → Fin 8) (Q : MvPolynomial (Fin 8) K),
      Q.vars ⊆ {a, 7} → Q ≠ 0 → f a ≠ f 7 → rename f Q ≠ 0 := by
    intro a f Q hQ hQ0 hne h0
    apply hQ0
    let g : Fin 8 → Fin 8 := fun y ↦ if y = f a then a else 7
    have hcomp := congrArg (rename g) h0
    rw [map_zero, rename_rename] at hcomp
    have hid : rename (g ∘ f) Q = Q := by
      conv_rhs => rw [← aeval_X_left_apply Q]
      rw [rename_eq_aeval]
      refine aeval_congr_vars fun s hs ↦ ?_
      have hso : s = a ∨ s = 7 := by have := hQ hs; simp at this; exact this
      rcases hso with rfl | rfl
      · simp [g]
      · simp [g, Ne.symm hne]
    rwa [hid] at hcomp
  have hcol0_rev_ne : ∀ ℓ : Fin 4, evenJac d.revData ⟨ℓ.val, by omega⟩ 0 ≠ 0 := fun ℓ ↦ by
    have hirr_rev : Irreducible (CornerReversal.revPoly P) := CornerReversal.irreducible_revPoly hirr
    have hvars_rev : (CornerReversal.revPoly P).vars = Finset.univ := by
      ext v; simp [CornerReversal.mem_vars_revPoly, hvars]
    have h0 : evenCubeMap ⟨ℓ.val, by omega⟩ 0 = 0 := by fin_cases ℓ <;> rfl
    have hren_ne : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ evenSlots → Q ≠ 0 →
        rename (evenCubeMap ⟨ℓ.val, by omega⟩) Q ≠ 0 := by
      intro Q hQ hQ0 h0'
      apply hQ0
      let f := evenCubeMap ⟨ℓ.val, by omega⟩
      let g : Fin 8 → Fin 8 := fun y ↦
        if y = f 0 then 0 else if y = f 4 then 4 else if y = f 5 then 5 else if y = f 6 then 6 else 0
      have hgf : ∀ s ∈ evenSlots, g (f s) = s := by
        have hinj := evenCubeMap_lo_inj_on_even ℓ
        intro s hs
        have hso : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
          have : s ∈ ({0, 4, 5, 6} : Finset (Fin 8)) := hs; simp at this; tauto
        rcases hso with rfl | rfl | rfl | rfl
        · simp [g]
        · simp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 4 0 (by decide) (by decide) h) (by decide)), ite_true]
        · simp only [g]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 5 0 (by decide) (by decide) h) (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 5 4 (by decide) (by decide) h) (by decide)), ite_true]
        · simp only [g]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 0 (by decide) (by decide) h) (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 4 (by decide) (by decide) h) (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hinj 6 5 (by decide) (by decide) h) (by decide)), ite_true]
      have hcomp := congrArg (rename g) h0'
      rw [map_zero, rename_rename] at hcomp
      have hid : rename (g ∘ f) Q = Q := by
        conv_rhs => rw [← aeval_X_left_apply Q]
        rw [rename_eq_aeval]
        exact aeval_congr_vars fun s hs ↦ by simp only [Function.comp_apply, hgf s (hQ hs)]
      rwa [hid] at hcomp
    have hW0_vars : (d.revData.B * pderiv 0 d.revData.A - d.revData.A * pderiv 0 d.revData.B).vars ⊆ evenSlots := by
      classical
      refine (vars_sub_subset _).trans (union_subset ?_ ?_)
      · exact (vars_mul _ _).trans (union_subset d.revData.hB_vars ((vars_pderiv_subset _ _).trans d.revData.hA_vars))
      · exact (vars_mul _ _).trans (union_subset d.revData.hA_vars ((vars_pderiv_subset _ _).trans d.revData.hB_vars))
    have hpdA := pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_lo_inj_on_even ℓ a b ha hb) d.revData.hA_vars 0
    have hpdB := pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_lo_inj_on_even ℓ a b ha hb) d.revData.hB_vars 0
    rw [Finset.sum_eq_single 0 (fun x hx hx0 ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (evenCubeMap_lo_inj_on_even ℓ x 0 hx (by decide) (h.trans h0.symm)) hx0)
      (fun h ↦ absurd (by decide) h), ite_eq_left h0] at hpdA hpdB
    simp only [evenJac, evenCubeFun, ite_eq_left ℓ.isLt,
      pderivFrac_div, pderivFrac_toRat, hpdA, hpdB]
    have heq_num : toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) (pderiv 0 d.revData.A)) *
        toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.revData.B) -
        toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.revData.A) *
        toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) (pderiv 0 d.revData.B)) =
        toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩)
          (d.revData.B * pderiv 0 d.revData.A - d.revData.A * pderiv 0 d.revData.B)) := by
      simp only [map_sub, map_mul]; ring
    rw [heq_num]
    exact div_ne_zero
      (toRat_ne_zero_iff.mpr (hren_ne _ hW0_vars (d.revData.wronskian_even_ne_zero hirr_rev hvars_rev (by decide))))
      (pow_ne_zero 2 (toRat_ne_zero_iff.mpr (hren_ne _ d.revData.hB_vars (d.revData.B_ne_zero hirr_rev hvars_rev))))
  have hrev_evenJac_ratio : ∀ (ℓ : Fin 4) (k : Fin 3),
      evenJac d.revData ⟨ℓ.val, by omega⟩ (evenCubeMap ⟨ℓ.val, by omega⟩ (ParityPencilData.evenSlot3 k)) /
        evenJac d.revData ⟨ℓ.val, by omega⟩ 0 =
      (if k = 1 then (1 : RatF (Fin 8) K) else -1) *
        (toRat (rename (fAt (evenCubeMap ⟨ℓ.val, by omega⟩ (ParityPencilData.evenSlot3 k))) p1) /
          toRat (rename (fAt (evenCubeMap ⟨ℓ.val, by omega⟩ (ParityPencilData.evenSlot3 k))) q1)) := by
    intro ℓ k
    have hs_mem : ParityPencilData.evenSlot3 k ∈ evenSlots := by fin_cases k <;> decide
    have h0 : evenCubeMap ⟨ℓ.val, by omega⟩ 0 = 0 := by fin_cases ℓ <;> rfl
    have hpd : ∀ s ∈ evenSlots, evenJac d.revData ⟨ℓ.val, by omega⟩ (evenCubeMap ⟨ℓ.val, by omega⟩ s) =
        toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) (d.revData.B * pderiv s d.revData.A -
          d.revData.A * pderiv s d.revData.B)) /
          toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.revData.B) ^ 2 := by
      intro s hs
      have hpdA := pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_lo_inj_on_even ℓ a b ha hb) d.revData.hA_vars
        (evenCubeMap ⟨ℓ.val, by omega⟩ s)
      have hpdB := pderiv_rename_of_injOn (fun a ha b hb ↦ evenCubeMap_lo_inj_on_even ℓ a b ha hb) d.revData.hB_vars
        (evenCubeMap ⟨ℓ.val, by omega⟩ s)
      rw [Finset.sum_eq_single s (fun x hx hxs ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (evenCubeMap_lo_inj_on_even ℓ x s hx hs h) hxs)
        (fun h ↦ absurd hs h), ite_eq_left rfl] at hpdA hpdB
      simp only [evenJac, evenCubeFun, ite_eq_left ℓ.isLt,
        pderivFrac_div, pderivFrac_toRat, hpdA, hpdB, map_sub, map_mul]
      ring
    rw [hpd _ hs_mem]
    conv_lhs => rw [← h0, hpd 0 (by decide)]
    have hne_q1 : toRat (rename (fAt (evenCubeMap ⟨ℓ.val, by omega⟩ (ParityPencilData.evenSlot3 k))) q1) ≠ 0 := by
      apply toRat_ne_zero_iff.mpr
      refine hren2_ne 2 _ q1 hq1_v hq1_ne ?_
      have hne0 := evenCubeMap_lo_ne_zero_of_even3 ℓ (ParityPencilData.evenSlot3 k) (by fin_cases k <;> decide)
      simpa [fAt] using hne0
    have hrel := congrArg (rename (evenCubeMap ⟨ℓ.val, by omega⟩)) (hrev_ratio k)
    simp only [map_mul, rename_rename] at hrel
    have hmq : rename (evenCubeMap ⟨ℓ.val, by omega⟩ ∘ fAt (ParityPencilData.evenSlot3 k)) q1 =
        rename (fAt (evenCubeMap ⟨ℓ.val, by omega⟩ (ParityPencilData.evenSlot3 k))) q1 := by
      rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 2 ∨ v = 7 := by have := hq1_v hv; simp at this; exact this
      rcases this with rfl | rfl
      · simp [fAt]
      · simp [fAt, h0]
    have hmp : rename (evenCubeMap ⟨ℓ.val, by omega⟩ ∘ fAt (ParityPencilData.evenSlot3 k)) p1 =
        rename (fAt (evenCubeMap ⟨ℓ.val, by omega⟩ (ParityPencilData.evenSlot3 k))) p1 := by
      rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; refine aeval_congr_vars fun v hv ↦ ?_
      have : v = 2 ∨ v = 7 := by have := hp1_v hv; simp at this; exact this
      rcases this with rfl | rfl
      · simp [fAt]
      · simp [fAt, h0]
    rw [hmq, hmp] at hrel
    have hne_B : toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.revData.B) ≠ 0 := by
      intro hB0; apply hcol0_rev_ne ℓ
      rw [← h0, hpd 0 (by decide), hB0, zero_pow (by norm_num), div_zero]
    have hne_W0 : toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩)
        (d.revData.B * pderiv 0 d.revData.A - d.revData.A * pderiv 0 d.revData.B)) ≠ 0 := by
      intro hW0; apply hcol0_rev_ne ℓ
      rw [← h0, hpd 0 (by decide), hW0, zero_div]
    have hrel' := congrArg toRat hrel
    simp only [toRat_mul] at hrel'
    have hsgn : toRat (rename (evenCubeMap ⟨ℓ.val, by omega⟩)
        (if k = 1 then (1 : MvPolynomial (Fin 8) K) else -1)) =
        if k = 1 then (1 : RatF (Fin 8) K) else -1 := by
      fin_cases k <;> simp
    rw [hsgn] at hrel'
    field_simp
    linear_combination hrel'
  have hrev_evenJac_off : ∀ (ℓ : Fin 4) (j : Fin 8),
      (∀ s ∈ evenSlots, evenCubeMap ⟨ℓ.val, by omega⟩ s ≠ j) →
      evenJac d.revData ⟨ℓ.val, by omega⟩ j = 0 := fun ℓ j hj ↦ by
    have hA : j ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.revData.A).vars := fun hm ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
      exact hj s (d.revData.hA_vars hs) heq
    have hB : j ∉ (rename (evenCubeMap ⟨ℓ.val, by omega⟩) d.revData.B).vars := fun hm ↦ by
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
      exact hj s (d.revData.hB_vars hs) heq
    simp only [evenJac, evenCubeFun, ite_eq_left ℓ.isLt,
      pderivFrac_div, pderivFrac_toRat, pderiv_eq_zero_of_notMem_vars hA,
      pderiv_eq_zero_of_notMem_vars hB, toRat_zero, zero_mul, mul_zero, sub_self, zero_div]
  let lam : Fin 4 → RatF (Fin 8) K := fun ℓ ↦
    (if ℓ = 0 ∨ ℓ = 2 then (1 : RatF (Fin 8) K) else -1) / evenJac d.revData ⟨ℓ.val, by omega⟩ 0
  have hlam0 : lam = 0 := lowerRows_evenJac_indep d.revData hr4_rev lam fun j ↦ by
    rw [Fin.sum_univ_four]
    change (1 / evenJac d.revData 0 0) * evenJac d.revData 0 j +
      (-1 / evenJac d.revData 1 0) * evenJac d.revData 1 j +
      (1 / evenJac d.revData 2 0) * evenJac d.revData 2 j +
      (-1 / evenJac d.revData 3 0) * evenJac d.revData 3 j = 0
    have hdiv_eq : ∀ (r : Fin 8) (c : RatF (Fin 8) K),
        (c / evenJac d.revData r 0) * evenJac d.revData r j =
        c * (evenJac d.revData r j / evenJac d.revData r 0) := fun _ _ ↦ by ring
    have h0ne : evenJac d.revData 0 0 ≠ 0 := hcol0_rev_ne 0
    have h1ne : evenJac d.revData 1 0 ≠ 0 := hcol0_rev_ne 1
    have h2ne : evenJac d.revData 2 0 ≠ 0 := hcol0_rev_ne 2
    have h3ne : evenJac d.revData 3 0 ≠ 0 := hcol0_rev_ne 3
    have hfin8 : ∀ x : Fin 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
    rcases hfin8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · field_simp; ring
    · have ho2 : evenJac d.revData 2 1 = 0 := hrev_evenJac_off 2 1 (by decide)
      have ho3 : evenJac d.revData 3 1 = 0 := hrev_evenJac_off 3 1 (by decide)
      have r0 : evenJac d.revData 0 1 / evenJac d.revData 0 0 =
          -(toRat (rename (fAt 1) p1) / toRat (rename (fAt 1) q1)) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 0 0
      have r1 : evenJac d.revData 1 1 / evenJac d.revData 1 0 =
          -(toRat (rename (fAt 1) p1) / toRat (rename (fAt 1) q1)) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 1 0
      rw [ho2, ho3, hdiv_eq 0, hdiv_eq 1, r0, r1]; ring
    · have ho1 : evenJac d.revData 1 2 = 0 := hrev_evenJac_off 1 2 (by decide)
      have ho3 : evenJac d.revData 3 2 = 0 := hrev_evenJac_off 3 2 (by decide)
      have r0 : evenJac d.revData 0 2 / evenJac d.revData 0 0 =
          toRat (rename (fAt 2) p1) / toRat (rename (fAt 2) q1) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 0 1
      have r2 : evenJac d.revData 2 2 / evenJac d.revData 2 0 =
          -(toRat (rename (fAt 2) p1) / toRat (rename (fAt 2) q1)) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 2 0
      rw [ho1, ho3, hdiv_eq 0, hdiv_eq 2, r0, r2]; ring
    · have ho0 : evenJac d.revData 0 3 = 0 := hrev_evenJac_off 0 3 (by decide)
      have ho3 : evenJac d.revData 3 3 = 0 := hrev_evenJac_off 3 3 (by decide)
      have r1 : evenJac d.revData 1 3 / evenJac d.revData 1 0 =
          toRat (rename (fAt 3) p1) / toRat (rename (fAt 3) q1) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 1 1
      have r2 : evenJac d.revData 2 3 / evenJac d.revData 2 0 =
          toRat (rename (fAt 3) p1) / toRat (rename (fAt 3) q1) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 2 1
      rw [ho0, ho3, hdiv_eq 1, hdiv_eq 2, r1, r2]; ring
    · have ho1 : evenJac d.revData 1 4 = 0 := hrev_evenJac_off 1 4 (by decide)
      have ho2 : evenJac d.revData 2 4 = 0 := hrev_evenJac_off 2 4 (by decide)
      have r0 : evenJac d.revData 0 4 / evenJac d.revData 0 0 =
          -(toRat (rename (fAt 4) p1) / toRat (rename (fAt 4) q1)) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 0 2
      have r3 : evenJac d.revData 3 4 / evenJac d.revData 3 0 =
          -(toRat (rename (fAt 4) p1) / toRat (rename (fAt 4) q1)) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 3 0
      rw [ho1, ho2, hdiv_eq 0, hdiv_eq 3, r0, r3]; ring
    · have ho0 : evenJac d.revData 0 5 = 0 := hrev_evenJac_off 0 5 (by decide)
      have ho2 : evenJac d.revData 2 5 = 0 := hrev_evenJac_off 2 5 (by decide)
      have r1 : evenJac d.revData 1 5 / evenJac d.revData 1 0 =
          -(toRat (rename (fAt 5) p1) / toRat (rename (fAt 5) q1)) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 1 2
      have r3 : evenJac d.revData 3 5 / evenJac d.revData 3 0 =
          toRat (rename (fAt 5) p1) / toRat (rename (fAt 5) q1) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 3 1
      rw [ho0, ho2, hdiv_eq 1, hdiv_eq 3, r1, r3]; ring
    · have ho0 : evenJac d.revData 0 6 = 0 := hrev_evenJac_off 0 6 (by decide)
      have ho1 : evenJac d.revData 1 6 = 0 := hrev_evenJac_off 1 6 (by decide)
      have r2 : evenJac d.revData 2 6 / evenJac d.revData 2 0 =
          -(toRat (rename (fAt 6) p1) / toRat (rename (fAt 6) q1)) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 2 2
      have r3 : evenJac d.revData 3 6 / evenJac d.revData 3 0 =
          -(toRat (rename (fAt 6) p1) / toRat (rename (fAt 6) q1)) := by
        simpa [ParityPencilData.evenSlot3, evenCubeMap, evenCubeSlot] using hrev_evenJac_ratio 3 2
      rw [ho0, ho1, hdiv_eq 2, hdiv_eq 3, r2, r3]; ring
    · have ho0 : evenJac d.revData 0 7 = 0 := hrev_evenJac_off 0 7 (by decide)
      have ho1 : evenJac d.revData 1 7 = 0 := hrev_evenJac_off 1 7 (by decide)
      have ho2 : evenJac d.revData 2 7 = 0 := hrev_evenJac_off 2 7 (by decide)
      have ho3 : evenJac d.revData 3 7 = 0 := hrev_evenJac_off 3 7 (by decide)
      rw [ho0, ho1, ho2, ho3]; ring
  have h0 : 1 / evenJac d.revData 0 0 = 0 := congrFun hlam0 0
  exact one_ne_zero ((div_eq_zero_iff.mp h0).resolve_right (hcol0_rev_ne 0))

/-- Bundled Pivot Lemma taking ONLY `d.IsLowerRank4` and `d.revData.IsLowerRank4`! -/
theorem exists_pivot_space_of_lowerRank4 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hr4 : d.IsLowerRank4) (hr4_rev : d.revData.IsLowerRank4) :
    ∃ U : Fin 3 → Fin 6 → RatF (Fin 8) K,
      LinearIndependent (RatF (Fin 8) K) U ∧
      (∀ a k, pderivFrac 0 (U a k) = 0) ∧
      (∀ a k, pderivFrac 7 (U a k) = 0) ∧
      (∀ (a : Fin 3) (ℓ : Fin 4) (r : Fin 3),
        (omega0At d ℓ *ᵥ (fun k ↦ U a (edgeSlot ℓ k))) r =
        (omega0At d 0 *ᵥ (fun k ↦ U a (edgeSlot 0 k))) r) ∧
      (∀ (a : Fin 3) (u : Fin 4),
        ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
          evenJac d ⟨4 + u.val, by omega⟩ 7) * U a (starSlot u k) =
        ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
          evenJac d 4 7) * U a (starSlot 0 k)) := by
  obtain ⟨j0, hj0⟩ := exists_pderiv_top_ne_zero d hirr hMA hvars hGA hr4 hr4_rev
  exact exists_pivot_space d hirr hMA hvars hGA hr4 hj0 (upperRows_evenJac_indep_of_rev d hr4_rev)

end

end IntegrableSystems.CubeType.O2Direct
