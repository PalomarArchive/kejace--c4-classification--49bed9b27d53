module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegVertex
public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegEdge

/-!
# Purely Algebraic Proof of Proposition 93.3 (`Prop933`)

Paper: `docs/conjectures/o2-jet-tower.md` §93 (Proposition 93.3).

This module proves `O2ResidualRReg.Prop933 (K := K)` over any field `K` of characteristic zero,
without any external CAS certificates:
* `eq_zero_of_free_456`: if `γ` has `γ.coeff 0 = 0` and is free of `X 4, X 5, X 6`,
  then `upQuad`-invariance forces `γ = 0`.
* `rename_rev11_upQuad`: reversal symmetry `rev7 / rev11 / rev4` conjugates `upQuad β l` to
  `upQuad (rename rev7 β) (rev4 l)`.
* Case 1 (`b 0 0 + b 0 1 ≠ 0`): specializing `(z₁, z₂, z₃, z₄) = (t, 0, 0, 0)` makes `β₃ = 0`
  while `(z₈, z₉, z₁₀) ↦ (β₀, β₁, β₂)` is surjective for every `t ≠ 0`, directly killing
  `X 4, X 5, X 6` in `γ`.
* Case 2 (`b 0 0 + b 1 0 ≠ 0`): reduces to Case 1 via `rev7`.
* Case 3 (`b 0 0 + b 0 1 = 0` and `b 0 0 + b 1 0 = 0`): writes
  `β = p (X₁ - X₂)(X₄ - X₅) + q (X₂ - X₃)(X₅ - X₆)` with `p = b 0 0, q = b 1 1 - b 0 0`,
  reduces to `q ≠ 0` via `rev7`, solves for `P = pderiv 6 γ`, and forces `P = 0`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualRReg

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjSInfra (loIdx upIdx eval_aeval_subst)

noncomputable section

variable {K : Type*} [Field K]

/-! ## Small polynomial and multiaffine helpers -/

private theorem eval_zs_v {σ : Type*} [DecidableEq σ] (v : σ) (p : MvPolynomial σ K) (x : σ → K) :
    eval x (zs v p) = eval (update x v 0) p := by
  rw [zs, eval_aeval_subst]
  congr 2; funext j
  by_cases hj : j = v
  · subst hj; simp [update]
  · simp [update, hj]

private theorem coeff_zs_v {σ : Type*} [DecidableEq σ] (v : σ) (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (zs v p).coeff m = if m v = 0 then p.coeff m else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    simp only [zs, aeval_monomial, algebraMap_eq]
    by_cases hdv : d v = 0
    · have hprod : d.prod (fun i k => (update (X (R := K)) v 0 i) ^ k) =
          monomial d (1 : K) := by
        rw [monomial_eq, map_one, one_mul]
        refine Finsupp.prod_congr fun i hi => ?_
        have hiv : i ≠ v := fun h => by subst h; exact Finsupp.mem_support_iff.mp hi hdv
        simp [update, hiv]
      rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
      by_cases hdm : d = m
      · subst hdm; simp [hdv]
      · simp [hdm]
    · have hprod : d.prod (fun i k => (update (X (R := K)) v 0 i) ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdv) ?_
        simp [update, zero_pow hdv]
      rw [hprod, mul_zero, AddMonoidAlgebra.coeff_zero, coeff_monomial]
      by_cases hdm : d = m
      · subst hdm; simp [hdv]
      · simp [hdm]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
    split_ifs <;> simp

private theorem notMem_vars_of_pderiv_eq_zero_v [CharZero K] {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ K} {v : σ} (h : pderiv v p = 0) : v ∉ p.vars := by
  intro hv
  rw [mem_vars_iff_mem_support] at hv
  obtain ⟨m, hm, hmv⟩ := hv
  have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
  have hm' : m = (m - Finsupp.single v 1) + Finsupp.single v 1 := by
    ext j
    by_cases hj : j = v
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]
  have hc := congrArg (fun q => q.coeff (m - Finsupp.single v 1)) h
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, ← hm'] at hc
  have hnz : (((m - Finsupp.single v 1 : σ →₀ ℕ) v) + 1 : K) ≠ 0 := by
    have : ((((m - Finsupp.single v 1 : σ →₀ ℕ) v) + 1 : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simpa [Nat.cast_add, Nat.cast_one] using this
  exact (mem_support_iff.mp hm) ((mul_eq_zero.mp hc).resolve_right hnz)

private theorem pderiv_eq_zero_of_eval_eq [CharZero K] {p : MvPolynomial (Fin 7) K} {v : Fin 7}
    (h : ∀ x : Fin 7 → K, eval x p = eval (update x v 0) p) :
    pderiv v p = 0 := by
  have : Infinite K := CharZero.infinite K
  have hzs : p = zs v p := by
    refine MvPolynomial.funext fun x => ?_
    rw [h x, eval_zs_v]
  rw [hzs]
  exact pderiv_eq_zero_of_notMem_vars (notMem_vars_zs_self v p)

private theorem pderiv_eq_zero_of_eval_eq_nonzero0 [CharZero K] {p : MvPolynomial (Fin 7) K}
    {v : Fin 7} (h : ∀ x : Fin 7 → K, x 0 ≠ 0 → eval x p = eval (update x v 0) p) :
    pderiv v p = 0 := by
  have : Infinite K := CharZero.infinite K
  have hmul : (X 0 : MvPolynomial (Fin 7) K) * (p - zs v p) = 0 := by
    refine MvPolynomial.funext fun x => ?_
    simp only [map_mul, map_sub, eval_X, map_zero, eval_zs_v]
    by_cases hx : x 0 = 0
    · simp [hx]
    · rw [h x hx, sub_self, mul_zero]
  have hzs : p = zs v p := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (X_ne_zero 0))
  rw [hzs]
  exact pderiv_eq_zero_of_notMem_vars (notMem_vars_zs_self v p)

private theorem notMem_vars_pderiv_of_degreeOf_le_one {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ K} {v : σ} (hma : p.degreeOf v ≤ 1) :
    v ∉ (pderiv v p).vars := by
  intro hv
  rw [mem_vars_iff_mem_support] at hv
  obtain ⟨m, hm, hmv⟩ := hv
  have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
  rw [mem_support_iff, coeff_pderiv] at hm
  have hc : p.coeff (m + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul hm
  have hle : (m + Finsupp.single v 1 : σ →₀ ℕ) v ≤ 1 :=
    le_trans (le_degreeOf_of_mem_support v (mem_support_iff.mpr hc)) hma
  simp at hle
  omega

private theorem degreeOf_pderiv_le_one {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ K} {v w : σ} (hma : p.degreeOf w ≤ 1) :
    (pderiv v p).degreeOf w ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hc : p.coeff (m + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul hm
  have hle : (m + Finsupp.single v 1 : σ →₀ ℕ) w ≤ 1 :=
    le_trans (le_degreeOf_of_mem_support w (mem_support_iff.mpr hc)) hma
  have : m w ≤ (m + Finsupp.single v 1 : σ →₀ ℕ) w := by simp
  omega

private theorem ma_decomp {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ K} {v : σ}
    (hma : p.degreeOf v ≤ 1) :
    p = X v * pderiv v p + zs v p := by
  ext m
  rw [MvPolynomial.coeff_add, coeff_X_mul', coeff_zs_v]
  by_cases hmv : m v = 0
  · simp [hmv]
  · have hmem : v ∈ m.support := Finsupp.mem_support_iff.mpr hmv
    have hge1 : 1 ≤ m v := Nat.one_le_iff_ne_zero.mpr hmv
    simp [hmem, hmv, coeff_pderiv]
    have hm' : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext j
      by_cases hj : j = v
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hj]
    rw [hm']
    by_cases hmv1 : m v = 1
    · simp [hmv1]
    · have h0 : p.coeff m = 0 := by
        by_contra hne
        have hle := le_trans (le_degreeOf_of_mem_support v (mem_support_iff.mpr hne)) hma
        omega
      simp [h0]

private theorem ma_eval_sub {p : MvPolynomial (Fin 7) K} {v : Fin 7}
    (hma : p.degreeOf v ≤ 1) (x : Fin 7 → K) (a b : K) :
    eval (update x v a) p - eval (update x v b) p =
      (a - b) * eval (update x v 0) (pderiv v p) := by
  have hd := ma_decomp hma
  have hnv1 : v ∉ (pderiv v p).vars := notMem_vars_pderiv_of_degreeOf_le_one hma
  have hnv2 : v ∉ (zs v p).vars := notMem_vars_zs_self v p
  conv_lhs => rw [hd]
  simp only [map_add, map_mul, eval_X, update_self]
  have h1a : eval (update x v a) (pderiv v p) = eval (update x v 0) (pderiv v p) := by
    have := O2ConjSInfra.eval_update_of_notMem_vars hnv1 (update x v a) 0
    simpa [update_idem] using this.symm
  have h1b : eval (update x v b) (pderiv v p) = eval (update x v 0) (pderiv v p) := by
    have := O2ConjSInfra.eval_update_of_notMem_vars hnv1 (update x v b) 0
    simpa [update_idem] using this.symm
  have h2a : eval (update x v a) (zs v p) = eval (update x v 0) (zs v p) := by
    have := O2ConjSInfra.eval_update_of_notMem_vars hnv2 (update x v a) 0
    simpa [update_idem] using this.symm
  have h2b : eval (update x v b) (zs v p) = eval (update x v 0) (zs v p) := by
    have := O2ConjSInfra.eval_update_of_notMem_vars hnv2 (update x v b) 0
    simpa [update_idem] using this.symm
  rw [h1a, h1b, h2a, h2b]
  ring

private theorem pderiv_comm_v {σ : Type*} [DecidableEq σ] (i j : σ) (p : MvPolynomial σ K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [add_right_comm, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
    ring

/-! ## Reversal symmetry for `upQuad` -/

private theorem hlo_idx_v (c : Fin 4) (i : Fin 7) :
    rev11 (loIdx c i) = loIdx (rev4 c) (rev7 i) := by
  fin_cases c <;> fin_cases i <;> rfl

private theorem hup_idx_v (l : Fin 4) (j : Fin 4) :
    rev11 (upIdx l j) = upIdx (rev4 l) (![0, 3, 2, 1] j) := by
  fin_cases l <;> fin_cases j <;> rfl

private theorem hul_v (l : Fin 4) (j : Fin 3) :
    rev4 (upperLow l j) = upperLow (rev4 l) (![2, 1, 0] j) := by
  fin_cases l <;> fin_cases j <;> rfl

private theorem rename_rev11_linLow_v (p : MvPolynomial (Fin 7) K) (c : Fin 4) :
    rename rev11 (linLow p c) = linLow (rename rev7 p) (rev4 c) := by
  unfold linLow
  have hcomp : (rename rev11).comp (aeval (fun i => (X (loIdx c i) : MvPolynomial (Fin 11) K))) =
      (aeval (fun i => (X (loIdx (rev4 c) i) : MvPolynomial (Fin 11) K))).comp (rename rev7) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, aeval_X, rename_X, hlo_idx_v]
  simpa only [AlgHom.comp_apply] using AlgHom.congr_fun hcomp p

private theorem rename_rev11_upQuad (β γ : MvPolynomial (Fin 7) K) (l : Fin 4) :
    rename rev11 (aeval (upQuad β l) γ) =
      aeval (upQuad (rename rev7 β) (rev4 l)) (rename rev7 γ) := by
  have hcomp : (rename rev11).comp (aeval (upQuad β l)) =
      (aeval (upQuad (rename rev7 β) (rev4 l))).comp (rename rev7) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, aeval_X, rename_X]
    fin_cases i
    · change rename rev11 (X (upIdx l 0)) = X (upIdx (rev4 l) 0)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_v l 0)
    · change rename rev11 (X (upIdx l 1)) = X (upIdx (rev4 l) 3)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_v l 1)
    · change rename rev11 (X (upIdx l 2)) = X (upIdx (rev4 l) 2)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_v l 2)
    · change rename rev11 (X (upIdx l 3)) = X (upIdx (rev4 l) 1)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_v l 3)
    · change rename rev11 (linLow β (upperLow l 0)) = linLow (rename rev7 β) (upperLow (rev4 l) 2)
      rw [rename_rev11_linLow_v, hul_v l 0]; rfl
    · change rename rev11 (linLow β (upperLow l 1)) = linLow (rename rev7 β) (upperLow (rev4 l) 1)
      rw [rename_rev11_linLow_v, hul_v l 1]; rfl
    · change rename rev11 (linLow β (upperLow l 2)) = linLow (rename rev7 β) (upperLow (rev4 l) 0)
      rw [rename_rev11_linLow_v, hul_v l 2]; rfl
  simpa only [AlgHom.comp_apply] using AlgHom.congr_fun hcomp γ

private theorem rev7_invol_v : Function.Involutive rev7 := by
  intro i; fin_cases i <;> rfl

private theorem rev4_invol_v : Function.Involutive rev4 := by
  intro i; fin_cases i <;> rfl

private theorem degreeOf_rename_rev7 {p : MvPolynomial (Fin 7) K}
    (hma : ∀ v : Fin 7, p.degreeOf v ≤ 1) (v : Fin 7) :
    (rename rev7 p).degreeOf v ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff] at hm
  have h1 : (rename rev7 p).coeff m = p.coeff (Finsupp.mapDomain rev7 m) := by
    have hback := coeff_rename_mapDomain rev7 rev7_invol_v.injective p (Finsupp.mapDomain rev7 m)
    have heq : Finsupp.mapDomain rev7 (Finsupp.mapDomain rev7 m) = m := by
      rw [← Finsupp.mapDomain_comp, show rev7 ∘ rev7 = id from funext rev7_invol_v, Finsupp.mapDomain_id]
    rwa [heq] at hback
  rw [h1] at hm
  have hle := le_trans (le_degreeOf_of_mem_support (rev7 v) (mem_support_iff.mpr hm)) (hma (rev7 v))
  have hmv : Finsupp.mapDomain rev7 m (rev7 v) = m v := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    simp only [Finsupp.single_apply, rev7_invol_v.injective.eq_iff]
    by_cases hv : v ∈ m.support
    · simp [Finset.sum_ite_eq', hv]
    · simp [Finset.sum_ite_eq', hv, Finsupp.notMem_support_iff.mp hv]
  omega

private theorem coeff_zero_rename_rev7 {p : MvPolynomial (Fin 7) K} (h0 : p.coeff 0 = 0) :
    (rename rev7 p).coeff 0 = 0 := by
  have h1 := coeff_rename_mapDomain rev7 rev7_invol_v.injective p (0 : Fin 7 →₀ ℕ)
  simpa [h0] using h1

private theorem rename_rev7_beta (b : Fin 2 → Fin 2 → K) :
    rename rev7 (∑ a : Fin 2, ∑ c : Fin 2, C (b a c) * quadD a * quadE c) =
      ∑ a : Fin 2, ∑ c : Fin 2,
        C (![![b 0 0 + b 0 1 + b 1 0 + b 1 1, -(b 0 1 + b 1 1)],
             ![-(b 1 0 + b 1 1), b 1 1]] a c) * quadD a * quadE c := by
  simp only [Fin.sum_univ_two, map_add, map_mul, map_neg, rename_C, quadD, quadE,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    map_sub, rename_X, rev7, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
  ring

/-! ## Elimination when `X 4, X 5, X 6` do not appear -/

private theorem eq_zero_of_free_456 [CharZero K] {β γ : MvPolynomial (Fin 7) K}
    (h0 : γ.coeff 0 = 0)
    (hd4 : pderiv 4 γ = 0) (hd5 : pderiv 5 γ = 0) (hd6 : pderiv 6 γ = 0)
    (heq : ∀ i j : Fin 4, aeval (upQuad β i) γ = aeval (upQuad β j) γ) :
    γ = 0 := by
  have : Infinite K := CharZero.infinite K
  have h4 : (4 : Fin 7) ∉ γ.vars := notMem_vars_of_pderiv_eq_zero_v hd4
  have h5 : (5 : Fin 7) ∉ γ.vars := notMem_vars_of_pderiv_eq_zero_v hd5
  have h6 : (6 : Fin 7) ∉ γ.vars := notMem_vars_of_pderiv_eq_zero_v hd6
  have hdrop : ∀ x : Fin 7 → K, eval x γ = eval ![x 0, x 1, x 2, x 3, 0, 0, 0] γ := fun x => by
    rw [← O2ConjSInfra.eval_update_of_notMem_vars h4 x 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars h5 (update x 4 0) 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars h6 (update (update x 4 0) 5 0) 0]
    congr 2; funext i; fin_cases i <;> simp [update]
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero, hdrop x]
  have h01 := congrArg (MvPolynomial.eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0]) (heq 0 1)
  rw [eval_aeval_subst, eval_aeval_subst] at h01
  conv_lhs at h01 => rw [hdrop]
  conv_rhs at h01 => rw [hdrop]
  have hl01 : ![eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upQuad β 0 0),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upQuad β 0 1),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upQuad β 0 2),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upQuad β 0 3),
                0, 0, 0] = ![x 0, x 1, x 2, x 3, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [upQuad, upIdx]
  have hr01 : ![eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upQuad β 1 0),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upQuad β 1 1),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upQuad β 1 2),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upQuad β 1 3),
                0, 0, 0] = ![0, x 1, 0, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [upQuad, upIdx]
  rw [hl01, hr01] at h01
  have h02 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0]) (heq 0 2)
  rw [eval_aeval_subst, eval_aeval_subst] at h02
  conv_lhs at h02 => rw [hdrop]
  conv_rhs at h02 => rw [hdrop]
  have hl02 : ![eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upQuad β 0 0),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upQuad β 0 1),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upQuad β 0 2),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upQuad β 0 3),
                0, 0, 0] = ![0, x 1, 0, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [upQuad, upIdx]
  have hr02 : ![eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upQuad β 2 0),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upQuad β 2 1),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upQuad β 2 2),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upQuad β 2 3),
                0, 0, 0] = 0 := by
    funext i; fin_cases i <;> simp [upQuad, upIdx]
  rw [hl02, hr02, eval_zero, constantCoeff_eq] at h02
  rw [h01, h02, h0]

/-! ## Case 1: `b 0 0 + b 0 1 ≠ 0` -/

private theorem eval_linLow_beta (b : Fin 2 → Fin 2 → K) (z : Fin 11 → K) (c : Fin 4) :
    eval z (linLow (∑ a : Fin 2, ∑ d : Fin 2, C (b a d) * quadD a * quadE d) c) =
      b 0 0 * (z (loIdx c 1) - z (loIdx c 3)) * (z (loIdx c 4) - z (loIdx c 6)) +
      b 0 1 * (z (loIdx c 1) - z (loIdx c 3)) * (z (loIdx c 5) - z (loIdx c 6)) +
      b 1 0 * (z (loIdx c 2) - z (loIdx c 3)) * (z (loIdx c 4) - z (loIdx c 6)) +
      b 1 1 * (z (loIdx c 2) - z (loIdx c 3)) * (z (loIdx c 5) - z (loIdx c 6)) := by
  simp only [linLow, eval_aeval_subst, Fin.sum_univ_two, map_add, map_mul, eval_C,
    quadD, quadE, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, eval_X]
  ring

private theorem prop933_case1 [CharZero K] {b : Fin 2 → Fin 2 → K}
    (hlam : b 0 0 + b 0 1 ≠ 0) {γ : MvPolynomial (Fin 7) K}
    (h0 : γ.coeff 0 = 0)
    (heq : ∀ i j : Fin 4,
      aeval (upQuad (∑ a : Fin 2, ∑ c : Fin 2, C (b a c) * quadD a * quadE c) i) γ =
      aeval (upQuad (∑ a : Fin 2, ∑ c : Fin 2, C (b a c) * quadD a * quadE c) j) γ) :
    γ = 0 := by
  set β : MvPolynomial (Fin 7) K := ∑ a : Fin 2, ∑ c : Fin 2, C (b a c) * quadD a * quadE c
  set lam : K := b 0 0 + b 0 1
  let zOf : (Fin 7 → K) → Fin 11 → K := fun x =>
    ![0, x 0, 0, 0, 0, x 1, x 2, x 3,
      (x 0 * (b 0 0 * x 1 + b 0 1 * x 2) - x 4) / (lam * x 0),
      (x 0 * (b 0 0 * x 1 + b 0 1 * x 3) - x 5) / (lam * x 0),
      (x 0 * (b 0 0 * x 2 + b 0 1 * x 3) - x 6) / (lam * x 0)]
  have hβ0 : ∀ x : Fin 7 → K, x 0 ≠ 0 → eval (zOf x) (linLow β 0) = x 4 := fun x hx => by
    rw [eval_linLow_beta]; simp only [zOf, loIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, sub_zero,
      zero_sub, zero_mul, add_zero]
    field_simp [hlam, hx]; simp only [lam]; ring
  have hβ1 : ∀ x : Fin 7 → K, x 0 ≠ 0 → eval (zOf x) (linLow β 1) = x 5 := fun x hx => by
    rw [eval_linLow_beta]; simp only [zOf, loIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, sub_zero,
      zero_sub, zero_mul, add_zero]
    field_simp [hlam, hx]; simp only [lam]; ring
  have hβ2 : ∀ x : Fin 7 → K, x 0 ≠ 0 → eval (zOf x) (linLow β 2) = x 6 := fun x hx => by
    rw [eval_linLow_beta]; simp only [zOf, loIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, sub_zero,
      zero_sub, zero_mul, add_zero]
    field_simp [hlam, hx]; simp only [lam]; ring
  have hβ3 : ∀ x : Fin 7 → K, eval (zOf x) (linLow β 3) = 0 := fun x => by
    rw [eval_linLow_beta]; simp [zOf, loIdx]
  have hup0 : ∀ x : Fin 7 → K, x 0 ≠ 0 → (fun i => eval (zOf x) (upQuad β 0 i)) = x := fun x hx => by
    funext i; fin_cases i
    · simp [upQuad, upIdx, zOf]
    · simp [upQuad, upIdx, zOf]
    · simp [upQuad, upIdx, zOf]
    · simp [upQuad, upIdx, zOf]
    · simp [upQuad, upperLow, hβ0 x hx]
    · simp [upQuad, upperLow, hβ1 x hx]
    · simp [upQuad, upperLow, hβ2 x hx]
  have hd6 : pderiv 6 γ = 0 := by
    refine pderiv_eq_zero_of_eval_eq_nonzero0 fun x hx => ?_
    have h1 := congrArg (MvPolynomial.eval (zOf x)) (heq 0 1)
    have h2 := congrArg (MvPolynomial.eval (zOf (update x 6 0))) (heq 0 1)
    rw [eval_aeval_subst, eval_aeval_subst, hup0 x hx] at h1
    have hx' : update x 6 0 0 ≠ 0 := by simpa [update] using hx
    rw [eval_aeval_subst, eval_aeval_subst, hup0 _ hx'] at h2
    have hrhs : (fun i => eval (zOf x) (upQuad β 1 i)) =
        (fun i => eval (zOf (update x 6 0)) (upQuad β 1 i)) := by
      funext i; fin_cases i
      · simp [upQuad, upIdx, zOf]
      · simp [upQuad, upIdx, zOf, update]
      · simp [upQuad, upIdx, zOf, update]
      · simp [upQuad, upIdx, zOf, update]
      · change eval (zOf x) (linLow β 0) = eval (zOf (update x 6 0)) (linLow β 0)
        rw [hβ0 x hx, hβ0 _ hx']; simp [update]
      · change eval (zOf x) (linLow β 1) = eval (zOf (update x 6 0)) (linLow β 1)
        rw [hβ1 x hx, hβ1 _ hx']; simp [update]
      · simp [upQuad, upperLow, hβ3]
    rw [h1, hrhs, ← h2]
  have hd5 : pderiv 5 γ = 0 := by
    refine pderiv_eq_zero_of_eval_eq_nonzero0 fun x hx => ?_
    have h1 := congrArg (MvPolynomial.eval (zOf x)) (heq 0 2)
    have h2 := congrArg (MvPolynomial.eval (zOf (update x 5 0))) (heq 0 2)
    rw [eval_aeval_subst, eval_aeval_subst, hup0 x hx] at h1
    have hx' : update x 5 0 0 ≠ 0 := by simpa [update] using hx
    rw [eval_aeval_subst, eval_aeval_subst, hup0 _ hx'] at h2
    have hrhs : (fun i => eval (zOf x) (upQuad β 2 i)) =
        (fun i => eval (zOf (update x 5 0)) (upQuad β 2 i)) := by
      funext i; fin_cases i
      · simp [upQuad, upIdx, zOf]
      · simp [upQuad, upIdx, zOf, update]
      · simp [upQuad, upIdx, zOf, update]
      · simp [upQuad, upIdx, zOf, update]
      · change eval (zOf x) (linLow β 0) = eval (zOf (update x 5 0)) (linLow β 0)
        rw [hβ0 x hx, hβ0 _ hx']; simp [update]
      · change eval (zOf x) (linLow β 2) = eval (zOf (update x 5 0)) (linLow β 2)
        rw [hβ2 x hx, hβ2 _ hx']; simp [update]
      · simp [upQuad, upperLow, hβ3]
    rw [h1, hrhs, ← h2]
  have hd4 : pderiv 4 γ = 0 := by
    refine pderiv_eq_zero_of_eval_eq_nonzero0 fun x hx => ?_
    have h1 := congrArg (MvPolynomial.eval (zOf x)) (heq 0 3)
    have h2 := congrArg (MvPolynomial.eval (zOf (update x 4 0))) (heq 0 3)
    rw [eval_aeval_subst, eval_aeval_subst, hup0 x hx] at h1
    have hx' : update x 4 0 0 ≠ 0 := by simpa [update] using hx
    rw [eval_aeval_subst, eval_aeval_subst, hup0 _ hx'] at h2
    have hrhs : (fun i => eval (zOf x) (upQuad β 3 i)) =
        (fun i => eval (zOf (update x 4 0)) (upQuad β 3 i)) := by
      funext i; fin_cases i
      · simp [upQuad, upIdx, zOf]
      · simp [upQuad, upIdx, zOf, update]
      · simp [upQuad, upIdx, zOf, update]
      · simp [upQuad, upIdx, zOf, update]
      · change eval (zOf x) (linLow β 1) = eval (zOf (update x 4 0)) (linLow β 1)
        rw [hβ1 x hx, hβ1 _ hx']; simp [update]
      · change eval (zOf x) (linLow β 2) = eval (zOf (update x 4 0)) (linLow β 2)
        rw [hβ2 x hx, hβ2 _ hx']; simp [update]
      · simp [upQuad, upperLow, hβ3]
    rw [h1, hrhs, ← h2]
  exact eq_zero_of_free_456 h0 hd4 hd5 hd6 heq

/-! ## Case 3: `β = p (X₁ - X₂)(X₄ - X₅) + q (X₂ - X₃)(X₅ - X₆)` with `q ≠ 0` -/

set_option maxHeartbeats 800000 in
private theorem prop933_case3_qne [CharZero K] {p q : K} (hq : q ≠ 0)
    {γ : MvPolynomial (Fin 7) K}
    (hdeg : ∀ m ∈ γ.support, 2 ≤ Finsupp.degree m)
    (hma : ∀ v : Fin 7, γ.degreeOf v ≤ 1)
    (heq : ∀ i j : Fin 4,
      aeval (upQuad (C p * (X 1 - X 2) * (X 4 - X 5) + C q * (X 2 - X 3) * (X 5 - X 6)) i) γ =
      aeval (upQuad (C p * (X 1 - X 2) * (X 4 - X 5) + C q * (X 2 - X 3) * (X 5 - X 6)) j) γ) :
    γ = 0 := by
  have : Infinite K := CharZero.infinite K
  classical
  set β : MvPolynomial (Fin 7) K :=
    C p * (X 1 - X 2) * (X 4 - X 5) + C q * (X 2 - X 3) * (X 5 - X 6)
  have h0 : γ.coeff 0 = 0 := by
    by_contra hne
    have h2 := hdeg 0 (mem_support_iff.mpr hne)
    simp at h2
  have heval_β : ∀ (z : Fin 11 → K) (c : Fin 4), eval z (linLow β c) =
      p * (z (loIdx c 1) - z (loIdx c 2)) * (z (loIdx c 4) - z (loIdx c 5)) +
      q * (z (loIdx c 2) - z (loIdx c 3)) * (z (loIdx c 5) - z (loIdx c 6)) := fun z c => by
    simp only [β, linLow, eval_aeval_subst, map_add, map_mul, map_sub, eval_C, eval_X]
  let z8 : K → K → (Fin 7 → K) → K := fun s u x =>
    x 2 + (p * (x 0 - s) * (x 1 - x 2) - x 4) / (q * (s - u))
  let z9 : K → K → (Fin 7 → K) → K := fun s v x =>
    x 3 + (p * (x 0 - s) * (x 1 - x 3) - x 5) / (q * (s - v))
  let z10 : K → K → (Fin 7 → K) → K := fun u v x =>
    x 3 + (p * (x 0 - u) * (x 2 - x 3) - x 6) / (q * (u - v))
  let zOf : K → K → K → (Fin 7 → K) → Fin 11 → K := fun s u v x =>
    ![0, x 0, s, u, v, x 1, x 2, x 3, z8 s u x, z9 s v x, z10 u v x]
  have hβ0 : ∀ s u v x, s ≠ u → eval (zOf s u v x) (linLow β 0) = x 4 := fun s u v x hsu => by
    have hsu' : s - u ≠ 0 := sub_ne_zero.mpr hsu
    rw [heval_β]; simp only [zOf, z8, loIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
    field_simp [hq, hsu']; ring
  have hβ1 : ∀ s u v x, s ≠ v → eval (zOf s u v x) (linLow β 1) = x 5 := fun s u v x hsv => by
    have hsv' : s - v ≠ 0 := sub_ne_zero.mpr hsv
    rw [heval_β]; simp only [zOf, z9, loIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
    field_simp [hq, hsv']; ring
  have hβ2 : ∀ s u v x, u ≠ v → eval (zOf s u v x) (linLow β 2) = x 6 := fun s u v x huv => by
    have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
    rw [heval_β]; simp only [zOf, z10, loIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
    field_simp [hq, huv']; ring
  have hup0 : ∀ s u v x, s ≠ u → s ≠ v → u ≠ v →
      (fun i => eval (zOf s u v x) (upQuad β 0 i)) = x := fun s u v x hsu hsv huv => by
    funext i; fin_cases i
    · simp [upQuad, upIdx, zOf]
    · simp [upQuad, upIdx, zOf]
    · simp [upQuad, upIdx, zOf]
    · simp [upQuad, upIdx, zOf]
    · simp [upQuad, upperLow, hβ0 s u v x hsu]
    · simp [upQuad, upperLow, hβ1 s u v x hsv]
    · simp [upQuad, upperLow, hβ2 s u v x huv]
  -- Step 1: `P := pderiv 6 γ` satisfies `P(x) = P(s, x₁, z8, z9, x₄, x₅, 0)`:
  set P : MvPolynomial (Fin 7) K := pderiv 6 γ
  have hP_eq : ∀ s u v (x : Fin 7 → K), s ≠ u → s ≠ v → u ≠ v →
      eval (update x 6 0) P =
      eval ![s, x 1, z8 s u x, z9 s v x, x 4, x 5, 0] P := fun s u v x hsu hsv huv => by
    have h1 := congrArg (MvPolynomial.eval (zOf s u v (update x 6 1))) (heq 0 1)
    have h0' := congrArg (MvPolynomial.eval (zOf s u v (update x 6 0))) (heq 0 1)
    rw [eval_aeval_subst, eval_aeval_subst, hup0 s u v _ hsu hsv huv] at h1 h0'
    have hsub : eval (update x 6 1) γ - eval (update x 6 0) γ =
        eval (fun i => eval (zOf s u v (update x 6 1)) (upQuad β 1 i)) γ -
        eval (fun i => eval (zOf s u v (update x 6 0)) (upQuad β 1 i)) γ := by
      rw [h1, h0']
    have hma6 := ma_eval_sub (hma 6) x 1 0
    simp only [sub_zero, one_mul] at hma6
    rw [hma6] at hsub
    let y1 : Fin 7 → K := ![s, x 1, z8 s u x, z9 s v x, x 4, x 5, 0]
    have h1_eq : (fun i => eval (zOf s u v (update x 6 1)) (upQuad β 1 i)) =
        update y1 6 (eval (zOf s u v (update x 6 1)) (linLow β 3)) := by
      funext i; fin_cases i
      · simp [y1, upQuad, upIdx, zOf, update]
      · simp [y1, upQuad, upIdx, zOf, update]
      · simp [y1, upQuad, upIdx, zOf, z8, update]
      · simp [y1, upQuad, upIdx, zOf, z9, update]
      · change eval (zOf s u v (update x 6 1)) (linLow β 0) = x 4
        rw [hβ0 s u v _ hsu]; simp [update]
      · change eval (zOf s u v (update x 6 1)) (linLow β 1) = x 5
        rw [hβ1 s u v _ hsv]; simp [update]
      · simp [y1, upQuad, upperLow, update]
    have h0_eq : (fun i => eval (zOf s u v (update x 6 0)) (upQuad β 1 i)) =
        update y1 6 (eval (zOf s u v (update x 6 0)) (linLow β 3)) := by
      funext i; fin_cases i
      · simp [y1, upQuad, upIdx, zOf, update]
      · simp [y1, upQuad, upIdx, zOf, update]
      · simp [y1, upQuad, upIdx, zOf, z8, update]
      · simp [y1, upQuad, upIdx, zOf, z9, update]
      · change eval (zOf s u v (update x 6 0)) (linLow β 0) = x 4
        rw [hβ0 s u v _ hsu]; simp [update]
      · change eval (zOf s u v (update x 6 0)) (linLow β 1) = x 5
        rw [hβ1 s u v _ hsv]; simp [update]
      · simp [y1, upQuad, upperLow, update]
    have hβ3_diff : eval (zOf s u v (update x 6 1)) (linLow β 3) -
        eval (zOf s u v (update x 6 0)) (linLow β 3) = 1 := by
      have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
      rw [heval_β, heval_β]
      simp [zOf, z8, z9, z10, loIdx, update]
      field_simp [hq, huv']; ring
    rw [h1_eq, h0_eq, ma_eval_sub (hma 6), hβ3_diff, one_mul] at hsub
    have hy1 : update y1 6 0 = y1 := by funext i; fin_cases i <;> simp [y1, update]
    rw [hy1] at hsub
    exact hsub
  -- Step 2: `P` is free of `X 2, X 3, X 0` (and `X 6`):
  have hP_ma : ∀ v : Fin 7, P.degreeOf v ≤ 1 := fun v => degreeOf_pderiv_le_one (hma v)
  have hP_6 : (6 : Fin 7) ∉ P.vars := notMem_vars_pderiv_of_degreeOf_le_one (hma 6)
  have hP_d2 : pderiv 2 P = 0 := by
    have hmul : (X 3 * X 4 * X 5 : MvPolynomial (Fin 7) K) * pderiv 2 P = 0 := by
      refine MvPolynomial.funext fun w => ?_
      simp only [map_mul, eval_X, map_zero]
      by_cases hw3 : w 3 = 0
      · simp [hw3]
      by_cases hw4 : w 4 = 0
      · simp [hw4]
      by_cases hw5 : w 5 = 0
      · simp [hw5]
      let s := w 0
      let x : Fin 7 → K := ![w 0, w 1, 0, 0, w 4, w 5, 0]
      let v := s + w 5 / (q * w 3)
      have hsv : s ≠ v := by
        intro h
        have : w 5 / (q * w 3) = 0 := by linear_combination h.symm
        exact hw5 ((div_eq_zero_iff.mp this).resolve_right (mul_ne_zero hq hw3))
      have hz9 : z9 s v x = w 3 := by
        simp only [z9, s, v, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, sub_self, mul_zero, zero_mul,
          zero_sub, zero_add]
        field_simp [hq, hw3, hw5]; ring
      obtain ⟨u₁, hu₁⟩ := Infinite.exists_notMem_finset ({s, v} : Finset K)
      obtain ⟨u₂, hu₂⟩ := Infinite.exists_notMem_finset ({s, v, u₁} : Finset K)
      have hsu₁ : s ≠ u₁ := fun h => hu₁ (by simp [h])
      have hu₁v : u₁ ≠ v := fun h => hu₁ (by simp [h])
      have hsu₂ : s ≠ u₂ := fun h => hu₂ (by simp [h])
      have hu₂v : u₂ ≠ v := fun h => hu₂ (by simp [h])
      have hu₁₂ : u₁ ≠ u₂ := fun h => hu₂ (by simp [h])
      have he1 := hP_eq s u₁ v x hsu₁ hsv hu₁v
      have he2 := hP_eq s u₂ v x hsu₂ hsv hu₂v
      have hdiff : eval ![s, w 1, z8 s u₁ x, w 3, w 4, w 5, 0] P -
          eval ![s, w 1, z8 s u₂ x, w 3, w 4, w 5, 0] P = 0 := by
        have h1' : eval ![s, w 1, z8 s u₁ x, w 3, w 4, w 5, 0] P = eval (update x 6 0) P := by
          simpa [x, hz9] using he1.symm
        have h2' : eval ![s, w 1, z8 s u₂ x, w 3, w 4, w 5, 0] P = eval (update x 6 0) P := by
          simpa [x, hz9] using he2.symm
        rw [h1', h2', sub_self]
      have hupd1 : ![s, w 1, z8 s u₁ x, w 3, w 4, w 5, 0] =
          update ![s, w 1, 0, w 3, w 4, w 5, 0] 2 (z8 s u₁ x) := by
        funext i; fin_cases i <;> simp [update]
      have hupd2 : ![s, w 1, z8 s u₂ x, w 3, w 4, w 5, 0] =
          update ![s, w 1, 0, w 3, w 4, w 5, 0] 2 (z8 s u₂ x) := by
        funext i; fin_cases i <;> simp [update]
      rw [hupd1, hupd2, ma_eval_sub (hP_ma 2)] at hdiff
      have hz8_ne : z8 s u₁ x - z8 s u₂ x ≠ 0 := by
        simp only [z8, s, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, sub_self, mul_zero, zero_mul,
          zero_sub, zero_add]
        have h1' : s - u₁ ≠ 0 := sub_ne_zero.mpr hsu₁
        have h2' : s - u₂ ≠ 0 := sub_ne_zero.mpr hsu₂
        intro h
        have h' : -w 4 * (q * (s - u₂)) = -w 4 * (q * (s - u₁)) :=
          (div_eq_div_iff (mul_ne_zero hq h1') (mul_ne_zero hq h2')).mp (sub_eq_zero.mp h)
        have h'' : w 4 * q * (u₁ - u₂) = 0 := by linear_combination -h'
        exact hu₁₂ (sub_eq_zero.mp ((mul_eq_zero.mp h'').resolve_left (mul_ne_zero hw4 hq)))
      have hp0 : eval (update ![s, w 1, 0, w 3, w 4, w 5, 0] 2 0) (pderiv 2 P) = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left hz8_ne
      have hnv2 : (2 : Fin 7) ∉ (pderiv 2 P).vars := notMem_vars_pderiv_of_degreeOf_le_one (hP_ma 2)
      have hnv6 : (6 : Fin 7) ∉ (pderiv 2 P).vars := by
        intro h6m
        have := pderiv_comm_v 2 6 P
        rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
        exact notMem_vars_of_pderiv_eq_zero_v this.symm h6m
      have heq_w : eval w (pderiv 2 P) =
          eval (update ![s, w 1, 0, w 3, w 4, w 5, 0] 2 0) (pderiv 2 P) := by
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv2 w 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 (update w 2 0) 0]
        congr 2; funext i; fin_cases i <;> simp [s, update]
      rw [heq_w, hp0, mul_zero]
    have hnz : (X 3 * X 4 * X 5 : MvPolynomial (Fin 7) K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (X_ne_zero 3) (X_ne_zero 4)) (X_ne_zero 5)
    exact (mul_eq_zero.mp hmul).resolve_left hnz
  have hP_2 : (2 : Fin 7) ∉ P.vars := notMem_vars_of_pderiv_eq_zero_v hP_d2
  have hP_d3 : pderiv 3 P = 0 := by
    have hmul : (X 5 : MvPolynomial (Fin 7) K) * pderiv 3 P = 0 := by
      refine MvPolynomial.funext fun w => ?_
      simp only [map_mul, eval_X, map_zero]
      by_cases hw5 : w 5 = 0
      · simp [hw5]
      let s := w 0
      let x : Fin 7 → K := ![w 0, w 1, 0, 0, w 4, w 5, 0]
      let u := s + 1
      have hsu : s ≠ u := by intro h; exact one_ne_zero (by linear_combination h.symm : (1 : K) = 0)
      obtain ⟨v₁, hv₁⟩ := Infinite.exists_notMem_finset ({s, u} : Finset K)
      obtain ⟨v₂, hv₂⟩ := Infinite.exists_notMem_finset ({s, u, v₁} : Finset K)
      have hsv₁ : s ≠ v₁ := fun h => hv₁ (by simp [h])
      have huv₁ : u ≠ v₁ := fun h => hv₁ (by simp [h])
      have hsv₂ : s ≠ v₂ := fun h => hv₂ (by simp [h])
      have huv₂ : u ≠ v₂ := fun h => hv₂ (by simp [h])
      have hv₁₂ : v₁ ≠ v₂ := fun h => hv₂ (by simp [h])
      have he1 := hP_eq s u v₁ x hsu hsv₁ huv₁
      have he2 := hP_eq s u v₂ x hsu hsv₂ huv₂
      have hdrop2 : ∀ a b : K, eval ![s, w 1, a, b, w 4, w 5, 0] P =
          eval (update ![s, w 1, 0, 0, w 4, w 5, 0] 3 b) P := fun a b => by
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hP_2 ![s, w 1, a, b, w 4, w 5, 0] 0]
        congr 2; funext i; fin_cases i <;> simp [update]
      have hdiff : eval (update ![s, w 1, 0, 0, w 4, w 5, 0] 3 (z9 s v₁ x)) P -
          eval (update ![s, w 1, 0, 0, w 4, w 5, 0] 3 (z9 s v₂ x)) P = 0 := by
        rw [← hdrop2 (z8 s u x), ← hdrop2 (z8 s u x)]
        have h1' : eval ![s, w 1, z8 s u x, z9 s v₁ x, w 4, w 5, 0] P = eval (update x 6 0) P := by
          simpa [x] using he1.symm
        have h2' : eval ![s, w 1, z8 s u x, z9 s v₂ x, w 4, w 5, 0] P = eval (update x 6 0) P := by
          simpa [x] using he2.symm
        rw [h1', h2', sub_self]
      rw [ma_eval_sub (hP_ma 3)] at hdiff
      have hz9_ne : z9 s v₁ x - z9 s v₂ x ≠ 0 := by
        simp only [z9, s, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, sub_self, mul_zero, zero_mul,
          zero_sub, zero_add]
        have h1' : s - v₁ ≠ 0 := sub_ne_zero.mpr hsv₁
        have h2' : s - v₂ ≠ 0 := sub_ne_zero.mpr hsv₂
        intro h
        have hdiv := (div_eq_div_iff (mul_ne_zero hq h1') (mul_ne_zero hq h2')).mp (sub_eq_zero.mp h)
        have h'' : w 5 * q * (v₁ - v₂) = 0 := by linear_combination -hdiv
        exact hv₁₂ (sub_eq_zero.mp ((mul_eq_zero.mp h'').resolve_left (mul_ne_zero hw5 hq)))
      have hp0 : eval (update ![s, w 1, 0, 0, w 4, w 5, 0] 3 0) (pderiv 3 P) = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left hz9_ne
      have hnv2 : (2 : Fin 7) ∉ (pderiv 3 P).vars := by
        intro hm; have := pderiv_comm_v 3 2 P; rw [hP_d2, map_zero] at this
        exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
      have hnv3 : (3 : Fin 7) ∉ (pderiv 3 P).vars := notMem_vars_pderiv_of_degreeOf_le_one (hP_ma 3)
      have hnv6 : (6 : Fin 7) ∉ (pderiv 3 P).vars := by
        intro hm; have := pderiv_comm_v 3 6 P; rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
        exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
      have heq_w : eval w (pderiv 3 P) =
          eval (update ![s, w 1, 0, 0, w 4, w 5, 0] 3 0) (pderiv 3 P) := by
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv2 w 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 (update w 2 0) 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 (update (update w 2 0) 3 0) 0]
        congr 2; funext i; fin_cases i <;> simp [s, update]
      rw [heq_w, hp0, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (X_ne_zero 5)
  have hP_3 : (3 : Fin 7) ∉ P.vars := notMem_vars_of_pderiv_eq_zero_v hP_d3
  have hP_d0 : pderiv 0 P = 0 := by
    refine pderiv_eq_zero_of_eval_eq fun x => ?_
    have h01' : (0 : K) ≠ 1 := zero_ne_one
    have h02' : (0 : K) ≠ 2 := by norm_num
    have h12' : (1 : K) ≠ 2 := by norm_num
    have he := hP_eq 0 1 2 x h01' h02' h12'
    rw [← O2ConjSInfra.eval_update_of_notMem_vars hP_6 x 0, he,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_2 _ 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_3 _ 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_2 (update x 0 0) 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_3 (update (update x 0 0) 2 0) 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_6 (update (update (update x 0 0) 2 0) 3 0) 0]
    congr 2; funext i; fin_cases i <;> simp [update]
  have hP_0 : (0 : Fin 7) ∉ P.vars := notMem_vars_of_pderiv_eq_zero_v hP_d0
  have hP_only145 : ∀ x : Fin 7 → K, eval x P = eval ![0, x 1, 0, 0, x 4, x 5, 0] P := fun x => by
    rw [← O2ConjSInfra.eval_update_of_notMem_vars hP_0 x 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_2 _ 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_3 _ 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_6 _ 0]
    congr 2; funext i; fin_cases i <;> simp [update]
  -- Step 3: `pderiv 4 γ` from `upQuad β 0 = upQuad β 3` (varying `x 4`):
  have hd4_eq : ∀ x : Fin 7 → K,
      eval (update x 4 0) (pderiv 4 γ) = -(p / q) * eval ![0, x 3, 0, 0, x 5, x 6, 0] P := fun x => by
    have h01' : (0 : K) ≠ 1 := zero_ne_one
    have h02' : (0 : K) ≠ 2 := by norm_num
    have h12' : (1 : K) ≠ 2 := by norm_num
    have h1 := congrArg (MvPolynomial.eval (zOf 0 1 2 (update x 4 1))) (heq 0 3)
    have h0' := congrArg (MvPolynomial.eval (zOf 0 1 2 (update x 4 0))) (heq 0 3)
    rw [eval_aeval_subst, eval_aeval_subst, hup0 0 1 2 _ h01' h02' h12'] at h1 h0'
    have hsub : eval (update x 4 1) γ - eval (update x 4 0) γ =
        eval (fun i => eval (zOf 0 1 2 (update x 4 1)) (upQuad β 3 i)) γ -
        eval (fun i => eval (zOf 0 1 2 (update x 4 0)) (upQuad β 3 i)) γ := by
      rw [h1, h0']
    rw [ma_eval_sub (hma 4), sub_zero, one_mul] at hsub
    let y3 : Fin 7 → K := ![2, x 3, z9 0 2 x, z10 1 2 x, x 5, x 6, 0]
    have h1_eq : (fun i => eval (zOf 0 1 2 (update x 4 1)) (upQuad β 3 i)) =
        update y3 6 (eval (zOf 0 1 2 (update x 4 1)) (linLow β 3)) := by
      funext i; fin_cases i
      · simp [y3, upQuad, upIdx, zOf, update]
      · simp [y3, upQuad, upIdx, zOf, update]
      · simp [y3, upQuad, upIdx, zOf, z9, update]
      · simp [y3, upQuad, upIdx, zOf, z10, update]
      · change eval (zOf 0 1 2 (update x 4 1)) (linLow β 1) = x 5
        rw [hβ1 0 1 2 _ h02']; simp [update]
      · change eval (zOf 0 1 2 (update x 4 1)) (linLow β 2) = x 6
        rw [hβ2 0 1 2 _ h12']; simp [update]
      · simp [y3, upQuad, upperLow, update]
    have h0_eq : (fun i => eval (zOf 0 1 2 (update x 4 0)) (upQuad β 3 i)) =
        update y3 6 (eval (zOf 0 1 2 (update x 4 0)) (linLow β 3)) := by
      funext i; fin_cases i
      · simp [y3, upQuad, upIdx, zOf, update]
      · simp [y3, upQuad, upIdx, zOf, update]
      · simp [y3, upQuad, upIdx, zOf, z9, update]
      · simp [y3, upQuad, upIdx, zOf, z10, update]
      · change eval (zOf 0 1 2 (update x 4 0)) (linLow β 1) = x 5
        rw [hβ1 0 1 2 _ h02']; simp [update]
      · change eval (zOf 0 1 2 (update x 4 0)) (linLow β 2) = x 6
        rw [hβ2 0 1 2 _ h12']; simp [update]
      · simp [y3, upQuad, upperLow, update]
    have hβ3_diff : eval (zOf 0 1 2 (update x 4 1)) (linLow β 3) -
        eval (zOf 0 1 2 (update x 4 0)) (linLow β 3) = -(p / q) := by
      rw [heval_β, heval_β]
      simp [zOf, z8, z9, z10, loIdx, update]
      field_simp [hq]; ring
    rw [h1_eq, h0_eq, ma_eval_sub (hma 6), hβ3_diff, hP_only145] at hsub
    simpa [y3, update] using hsub
  -- Step 4: `pderiv 5 γ` from `upQuad β 0 = upQuad β 2` (varying `x 5`) at two `(s, u, v)` choices:
  have hd5_eq : ∀ (s u v : K) (x : Fin 7 → K), s ≠ u → s ≠ v → u ≠ v →
      eval (update x 5 0) (pderiv 5 γ) =
        ((p * (s - u) - q * (u - v)) / (q * (s - v))) * eval ![0, x 2, 0, 0, x 4, x 6, 0] P :=
    fun s u v x hsu hsv huv => by
      have hsv' : s - v ≠ 0 := sub_ne_zero.mpr hsv
      have h1 := congrArg (MvPolynomial.eval (zOf s u v (update x 5 1))) (heq 0 2)
      have h0' := congrArg (MvPolynomial.eval (zOf s u v (update x 5 0))) (heq 0 2)
      rw [eval_aeval_subst, eval_aeval_subst, hup0 s u v _ hsu hsv huv] at h1 h0'
      have hsub : eval (update x 5 1) γ - eval (update x 5 0) γ =
          eval (fun i => eval (zOf s u v (update x 5 1)) (upQuad β 2 i)) γ -
          eval (fun i => eval (zOf s u v (update x 5 0)) (upQuad β 2 i)) γ := by
        rw [h1, h0']
      rw [ma_eval_sub (hma 5), sub_zero, one_mul] at hsub
      let y2 : Fin 7 → K := ![u, x 2, z8 s u x, z10 u v x, x 4, x 6, 0]
      have h1_eq : (fun i => eval (zOf s u v (update x 5 1)) (upQuad β 2 i)) =
          update y2 6 (eval (zOf s u v (update x 5 1)) (linLow β 3)) := by
        funext i; fin_cases i
        · simp [y2, upQuad, upIdx, zOf, update]
        · simp [y2, upQuad, upIdx, zOf, update]
        · simp [y2, upQuad, upIdx, zOf, z8, update]
        · simp [y2, upQuad, upIdx, zOf, z10, update]
        · change eval (zOf s u v (update x 5 1)) (linLow β 0) = x 4
          rw [hβ0 s u v _ hsu]; simp [update]
        · change eval (zOf s u v (update x 5 1)) (linLow β 2) = x 6
          rw [hβ2 s u v _ huv]; simp [update]
        · simp [y2, upQuad, upperLow, update]
      have h0_eq : (fun i => eval (zOf s u v (update x 5 0)) (upQuad β 2 i)) =
          update y2 6 (eval (zOf s u v (update x 5 0)) (linLow β 3)) := by
        funext i; fin_cases i
        · simp [y2, upQuad, upIdx, zOf, update]
        · simp [y2, upQuad, upIdx, zOf, update]
        · simp [y2, upQuad, upIdx, zOf, z8, update]
        · simp [y2, upQuad, upIdx, zOf, z10, update]
        · change eval (zOf s u v (update x 5 0)) (linLow β 0) = x 4
          rw [hβ0 s u v _ hsu]; simp [update]
        · change eval (zOf s u v (update x 5 0)) (linLow β 2) = x 6
          rw [hβ2 s u v _ huv]; simp [update]
        · simp [y2, upQuad, upperLow, update]
      have hβ3_diff : eval (zOf s u v (update x 5 1)) (linLow β 3) -
          eval (zOf s u v (update x 5 0)) (linLow β 3) =
            (p * (s - u) - q * (u - v)) / (q * (s - v)) := by
        rw [heval_β, heval_β]
        simp [zOf, z8, z9, z10, loIdx, update]
        field_simp [hq, hsv']; ring
      rw [h1_eq, h0_eq, ma_eval_sub (hma 6), hβ3_diff, hP_only145] at hsub
      simpa [y2, update] using hsub
  -- Compare `(s, u, v) = (1, 2, 0)` and `(2, 1, 0)`:
  by_cases hpq : p + q ≠ 0
  · have hP0 : P = 0 := by
      refine MvPolynomial.funext fun w => ?_
      rw [map_zero, hP_only145 w]
      have hA := hd5_eq 1 2 0 ![0, 0, w 1, 0, w 4, 0, w 5] (by norm_num) one_ne_zero (by norm_num)
      have hB := hd5_eq 2 1 0 ![0, 0, w 1, 0, w 4, 0, w 5] (by norm_num) (by norm_num) one_ne_zero
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.cons_val] at hA hB
      have hdiff : ((p * (1 - 2) - q * (2 - 0)) / (q * (1 - 0)) -
          (p * (2 - 1) - q * (1 - 0)) / (q * (2 - 0))) *
            eval ![0, w 1, 0, 0, w 4, w 5, 0] P = 0 := by
        linear_combination hB - hA
      have hcoeff : (p * (1 - 2) - q * (2 - 0)) / (q * (1 - 0)) -
          (p * (2 - 1) - q * (1 - 0)) / (q * (2 - 0)) = -(3 * (p + q)) / (2 * q) := by
        field_simp [hq]; ring
      rw [hcoeff] at hdiff
      have hnz : -(3 * (p + q)) / (2 * q) ≠ 0 := by
        apply div_ne_zero
        · exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hpq)
        · exact mul_ne_zero (by norm_num) hq
      exact (mul_eq_zero.mp hdiff).resolve_left hnz
    have hd4 : pderiv 4 γ = 0 := by
      refine MvPolynomial.funext fun x => ?_
      rw [map_zero, ← O2ConjSInfra.eval_update_of_notMem_vars
        (notMem_vars_pderiv_of_degreeOf_le_one (hma 4)) x 0, hd4_eq x, hP0, map_zero, mul_zero]
    have hd5 : pderiv 5 γ = 0 := by
      refine MvPolynomial.funext fun x => ?_
      rw [map_zero, ← O2ConjSInfra.eval_update_of_notMem_vars
        (notMem_vars_pderiv_of_degreeOf_le_one (hma 5)) x 0,
        hd5_eq 1 2 0 x (by norm_num) one_ne_zero (by norm_num), hP0, map_zero, mul_zero]
    exact eq_zero_of_free_456 h0 hd4 hd5 hP0 heq
  · push Not at hpq
    have hp_eq : p = -q := eq_neg_of_add_eq_zero_left hpq
    have hd4_eval : ∀ x : Fin 7 → K, eval x (pderiv 4 γ) = eval ![0, x 3, 0, 0, x 5, x 6, 0] P := fun x => by
      rw [← O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hma 4)) x 0,
        hd4_eq x, hp_eq]
      have : -(-q / q) = 1 := by field_simp [hq]
      rw [this, one_mul]
    have hd5_eval : ∀ x : Fin 7 → K, eval x (pderiv 5 γ) = -eval ![0, x 2, 0, 0, x 4, x 6, 0] P := fun x => by
      rw [← O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hma 5)) x 0,
        hd5_eq 1 2 0 x (by norm_num) one_ne_zero (by norm_num), hp_eq]
      have : (-q * (1 - 2) - q * (2 - 0)) / (q * (1 - 0)) = -1 := by field_simp [hq]; ring
      rw [this, neg_one_mul]
    have hP_d5 : pderiv 5 P = 0 := by
      refine MvPolynomial.funext fun w => ?_
      rw [map_zero]
      have h1 := ma_eval_sub (hP_ma 5) w 1 0
      have h2 := ma_eval_sub (degreeOf_pderiv_le_one (v := 5) (hma 6))
        ![0, w 1, w 1, 0, w 4, 0, 0] 1 0
      simp only [sub_zero, one_mul] at h1 h2
      have hcomm : eval ![0, w 1, w 1, 0, w 4, 0, 0] (pderiv 6 (pderiv 5 γ)) =
          eval (update w 5 0) (pderiv 5 P) := by
        rw [pderiv_comm_v 6 5 γ]
        have hnv0 : (0 : Fin 7) ∉ (pderiv 5 P).vars := by
          intro hm; have := pderiv_comm_v 5 0 P; rw [hP_d0, map_zero] at this
          exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
        have hnv2 : (2 : Fin 7) ∉ (pderiv 5 P).vars := by
          intro hm; have := pderiv_comm_v 5 2 P; rw [hP_d2, map_zero] at this
          exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
        have hnv3 : (3 : Fin 7) ∉ (pderiv 5 P).vars := by
          intro hm; have := pderiv_comm_v 5 3 P; rw [hP_d3, map_zero] at this
          exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
        have hnv5 : (5 : Fin 7) ∉ (pderiv 5 P).vars := notMem_vars_pderiv_of_degreeOf_le_one (hP_ma 5)
        have hnv6 : (6 : Fin 7) ∉ (pderiv 5 P).vars := by
          intro hm; have := pderiv_comm_v 5 6 P; rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
          exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
        change eval ![0, w 1, w 1, 0, w 4, 0, 0] (pderiv 5 P) = eval (update w 5 0) (pderiv 5 P)
        conv_lhs => rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv2 ![0, w 1, w 1, 0, w 4, 0, 0] 0]
        conv_rhs =>
          rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 (update w 5 0) 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv5 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
        congr 2; funext i; fin_cases i <;> simp [update]
      have hupd0 : update (![0, w 1, w 1, 0, w 4, 0, 0] : Fin 7 → K) 6 0 =
          ![0, w 1, w 1, 0, w 4, 0, 0] := by funext i; fin_cases i <;> simp [update]
      rw [hd5_eval, hd5_eval, hupd0, hcomm] at h2
      simp [update] at h2
      have h1' : eval ![0, w 1, 0, 0, w 4, 1, 0] P - eval ![0, w 1, 0, 0, w 4, 0, 0] P =
          eval (update w 5 0) (pderiv 5 P) := by
        rw [← h1, hP_only145 (update w 5 1), hP_only145 (update w 5 0)]
        simp [update]
      have h2eq : (2 : K) * eval (update w 5 0) (pderiv 5 P) = 0 := by linear_combination -h1' - h2
      have hp0 : eval (update w 5 0) (pderiv 5 P) = 0 := (mul_eq_zero.mp h2eq).resolve_left (by norm_num)
      rw [← O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hP_ma 5)) w 0, hp0]
    have hP_5 : (5 : Fin 7) ∉ P.vars := notMem_vars_of_pderiv_eq_zero_v hP_d5
    have hP_d4 : pderiv 4 P = 0 := by
      refine MvPolynomial.funext fun w => ?_
      rw [map_zero]
      have hcomm : eval ![0, w 1, 0, w 1, 0, w 5, 0] (pderiv 6 (pderiv 4 γ)) =
          eval (update w 4 0) (pderiv 4 P) := by
        rw [pderiv_comm_v 6 4 γ]
        have hnv0 : (0 : Fin 7) ∉ (pderiv 4 P).vars := by
          intro hm; have := pderiv_comm_v 4 0 P; rw [hP_d0, map_zero] at this
          exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
        have hnv2 : (2 : Fin 7) ∉ (pderiv 4 P).vars := by
          intro hm; have := pderiv_comm_v 4 2 P; rw [hP_d2, map_zero] at this
          exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
        have hnv3 : (3 : Fin 7) ∉ (pderiv 4 P).vars := by
          intro hm; have := pderiv_comm_v 4 3 P; rw [hP_d3, map_zero] at this
          exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
        have hnv4 : (4 : Fin 7) ∉ (pderiv 4 P).vars := notMem_vars_pderiv_of_degreeOf_le_one (hP_ma 4)
        have hnv5 : (5 : Fin 7) ∉ (pderiv 4 P).vars := by
          intro hm; have := pderiv_comm_v 4 5 P; rw [hP_d5, map_zero] at this
          exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
        have hnv6 : (6 : Fin 7) ∉ (pderiv 4 P).vars := by
          intro hm; have := pderiv_comm_v 4 6 P; rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
          exact notMem_vars_of_pderiv_eq_zero_v this.symm hm
        change eval ![0, w 1, 0, w 1, 0, w 5, 0] (pderiv 4 P) = eval (update w 4 0) (pderiv 4 P)
        conv_lhs =>
          rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv3 ![0, w 1, 0, w 1, 0, w 5, 0] 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv5 _ 0]
        conv_rhs =>
          rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 (update w 4 0) 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv4 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv5 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
        congr 2; funext i; fin_cases i <;> simp [update]
      have h2b := ma_eval_sub (degreeOf_pderiv_le_one (v := 4) (hma 6))
        ![0, w 1, 0, w 1, 0, w 5, 0] 1 0
      simp only [sub_zero, one_mul] at h2b
      have hupd0 : update (![0, w 1, 0, w 1, 0, w 5, 0] : Fin 7 → K) 6 0 =
          ![0, w 1, 0, w 1, 0, w 5, 0] := by funext i; fin_cases i <;> simp [update]
      rw [hd4_eval, hd4_eval, hupd0, hcomm] at h2b
      simp [update] at h2b
      have hlhs0' : eval ![0, w 1, 0, 0, w 5, 1, 0] P - eval ![0, w 1, 0, 0, w 5, 0, 0] P = 0 := by
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hP_5 ![0, w 1, 0, 0, w 5, 1, 0] 0]
        have : update (![0, w 1, 0, 0, w 5, 1, 0] : Fin 7 → K) 5 0 = ![0, w 1, 0, 0, w 5, 0, 0] := by
          funext i; fin_cases i <;> simp [update]
        rw [this, sub_self]
      rw [hlhs0'] at h2b
      rw [← O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hP_ma 4)) w 0,
        ← h2b]
    have hP_4 : (4 : Fin 7) ∉ P.vars := notMem_vars_of_pderiv_eq_zero_v hP_d4
    have hP_0c : P.coeff 0 = 0 := by
      have hc : P.coeff 0 = γ.coeff (Finsupp.single (6 : Fin 7) 1) := by
        simp [P, coeff_pderiv]
      rw [hc]
      by_contra hne
      have h2 := hdeg (Finsupp.single 6 1) (mem_support_iff.mpr hne)
      simp at h2
    let c : K := P.coeff (Finsupp.single 1 1)
    have hP_eq_c : P = C c * X 1 := by
      ext m
      rw [coeff_C_mul, coeff_X]
      by_cases hm : Finsupp.single (1 : Fin 7) 1 = m
      · subst hm; simp [c]
      · simp only [hm, ↓reduceIte, mul_zero]
        by_contra hne
        have hm_supp : m ∈ P.support := mem_support_iff.mpr hne
        have hzero_other : ∀ v : Fin 7, v ≠ 1 → m v = 0 := fun v hv => by
          by_contra hmv
          have hmem : v ∈ P.vars := by
            rw [mem_vars_iff_mem_support]
            exact ⟨m, hm_supp, Finsupp.mem_support_iff.mpr hmv⟩
          fin_cases v
          · exact hP_0 hmem
          · exact hv rfl
          · exact hP_2 hmem
          · exact hP_3 hmem
          · exact hP_4 hmem
          · exact hP_5 hmem
          · exact hP_6 hmem
        have hle1 : m 1 ≤ 1 := le_trans (le_degreeOf_of_mem_support 1 hm_supp) (hP_ma 1)
        by_cases hm1 : m 1 = 0
        · have hm0 : m = 0 := by
            ext v; by_cases hv : v = 1
            · subst hv; simp [hm1]
            · simp [hzero_other v hv]
          rw [hm0] at hne; exact hne hP_0c
        · have hm1' : m 1 = 1 := by omega
          apply hm; ext v; by_cases hv : v = 1
          · subst hv; simp [hm1']
          · simp [hzero_other v hv, Finsupp.single_apply, Ne.symm hv]
    let γ₀ : MvPolynomial (Fin 7) K := γ - C c * (X 1 * X 6 - X 2 * X 5 + X 3 * X 4)
    have hγ₀_4 : (4 : Fin 7) ∉ γ₀.vars := by
      apply notMem_vars_of_pderiv_eq_zero_v
      refine MvPolynomial.funext fun x => ?_
      dsimp only [γ₀]
      rw [map_zero, map_sub, map_sub, pderiv_C_mul, map_add, map_sub, pderiv_mul, pderiv_mul, pderiv_mul]
      simp [pderiv_X_of_ne, hd4_eval x, hP_eq_c]
    have hγ₀_5 : (5 : Fin 7) ∉ γ₀.vars := by
      apply notMem_vars_of_pderiv_eq_zero_v
      refine MvPolynomial.funext fun x => ?_
      dsimp only [γ₀]
      rw [map_zero, map_sub, map_sub, pderiv_C_mul, map_add, map_sub, pderiv_mul, pderiv_mul, pderiv_mul]
      simp [pderiv_X_of_ne, hd5_eval x, hP_eq_c]
    have hγ₀_6 : (6 : Fin 7) ∉ γ₀.vars := by
      apply notMem_vars_of_pderiv_eq_zero_v
      refine MvPolynomial.funext fun x => ?_
      dsimp only [γ₀]
      rw [map_zero, map_sub, map_sub, pderiv_C_mul, map_add, map_sub, pderiv_mul, pderiv_mul, pderiv_mul]
      simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 7) ≠ 6),
        pderiv_X_of_ne (by decide : (2 : Fin 7) ≠ 6), pderiv_X_of_ne (by decide : (5 : Fin 7) ≠ 6),
        pderiv_X_of_ne (by decide : (3 : Fin 7) ≠ 6), pderiv_X_of_ne (by decide : (4 : Fin 7) ≠ 6),
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, map_sub, map_mul, eval_C, eval_X]
      change eval x P - c * x 1 = 0
      rw [hP_eq_c]; simp
    have hγ_eval : ∀ x : Fin 7 → K,
        eval x γ = eval ![x 0, x 1, x 2, x 3, 0, 0, 0] γ₀ +
          c * (x 1 * x 6 - x 2 * x 5 + x 3 * x 4) := fun x => by
      have h1 : γ = γ₀ + C c * (X 1 * X 6 - X 2 * X 5 + X 3 * X 4) := by simp [γ₀]
      conv_lhs => rw [h1]
      simp only [map_add, map_sub, map_mul, eval_C, eval_X]
      congr 1
      rw [← O2ConjSInfra.eval_update_of_notMem_vars hγ₀_4 x 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hγ₀_5 _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hγ₀_6 _ 0]
      congr 2; funext i; fin_cases i <;> simp [update]
    let zM : K → K → Fin 11 → K := fun a d => ![0, 0, 0, 1, 0, a, 0, 0, 0, 0, d]
    have hM0 : ∀ a d, eval (zM a d) (aeval (upQuad β 0) γ) =
        eval ![0, a, 0, 0, 0, 0, 0] γ₀ + c * (a * (-q * d)) := fun a d => by
      rw [eval_aeval_subst, hγ_eval]
      have hb0 : eval (zM a d) (linLow β 0) = 0 := by rw [heval_β]; simp [zM, loIdx]
      have hb1 : eval (zM a d) (linLow β 1) = 0 := by rw [heval_β]; simp [zM, loIdx]
      have hb2 : eval (zM a d) (linLow β 2) = -q * d := by rw [heval_β]; simp [zM, loIdx]
      simp only [upQuad, upIdx, upperLow, hb0, hb1, hb2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.cons_val, eval_X, zM, mul_zero, sub_zero, add_zero]
    have hM2 : ∀ a d, eval (zM a d) (aeval (upQuad β 2) γ) =
        eval ![1, 0, 0, d, 0, 0, 0] γ₀ := fun a d => by
      rw [eval_aeval_subst, hγ_eval]
      have hb0 : eval (zM a d) (linLow β 0) = 0 := by rw [heval_β]; simp [zM, loIdx]
      have hb2 : eval (zM a d) (linLow β 2) = -q * d := by rw [heval_β]; simp [zM, loIdx]
      have hb3 : eval (zM a d) (linLow β 3) = -q * d := by rw [heval_β]; simp [zM, loIdx]
      simp only [upQuad, upIdx, upperLow, hb0, hb2, hb3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.cons_val, eval_X, zM, mul_zero, zero_mul, sub_zero, add_zero]
    have he11 := congrArg (MvPolynomial.eval (zM 1 1)) (heq 0 2)
    have he10 := congrArg (MvPolynomial.eval (zM 1 0)) (heq 0 2)
    have he01 := congrArg (MvPolynomial.eval (zM 0 1)) (heq 0 2)
    have he00 := congrArg (MvPolynomial.eval (zM 0 0)) (heq 0 2)
    rw [hM0, hM2] at he11 he10 he01 he00
    have hcq : c * q = 0 := by linear_combination -(he11 - he10 - he01 + he00)
    have hc0 : c = 0 := (mul_eq_zero.mp hcq).resolve_right hq
    have hP0 : P = 0 := by rw [hP_eq_c, hc0, map_zero, zero_mul]
    have hd4 : pderiv 4 γ = 0 := by
      refine MvPolynomial.funext fun x => ?_
      rw [map_zero, hd4_eval x, hP0, map_zero]
    have hd5 : pderiv 5 γ = 0 := by
      refine MvPolynomial.funext fun x => ?_
      rw [map_zero, hd5_eval x, hP0, map_zero, neg_zero]
    exact eq_zero_of_free_456 h0 hd4 hd5 hP0 heq

/-! ## Main Theorem: Proposition 93.3 (`Prop933`) -/

/-- **Proposition 93.3** (unconditional algebraic proof over any characteristic-zero field `K`). -/
theorem prop933 [CharZero K] : Prop933 (K := K) := by
  intro b hb μ _ _ γ hhom hma heq
  have hdeg : ∀ m ∈ γ.support, 2 ≤ Finsupp.degree m := fun m hm => (hhom m hm).1
  have h0 : γ.coeff 0 = 0 := by
    by_contra hne
    have h2 := hdeg 0 (mem_support_iff.mpr hne)
    simp at h2
  -- Case 1: `b 0 0 + b 0 1 ≠ 0`
  by_cases h1 : b 0 0 + b 0 1 ≠ 0
  · exact prop933_case1 h1 h0 heq
  push Not at h1
  -- Case 2: `b 0 0 + b 1 0 ≠ 0` (reduce to Case 1 via `rev7`)
  by_cases h2 : b 0 0 + b 1 0 ≠ 0
  · set b' : Fin 2 → Fin 2 → K :=
      ![![b 0 0 + b 0 1 + b 1 0 + b 1 1, -(b 0 1 + b 1 1)],
        ![-(b 1 0 + b 1 1), b 1 1]]
    have hlam' : b' 0 0 + b' 0 1 ≠ 0 := by
      simp only [b', Matrix.cons_val_zero, Matrix.cons_val_one]
      have : b 0 0 + b 0 1 + b 1 0 + b 1 1 + -(b 0 1 + b 1 1) = b 0 0 + b 1 0 := by ring
      rw [this]; exact h2
    have heq' : ∀ i j : Fin 4,
        aeval (upQuad (∑ a : Fin 2, ∑ c : Fin 2, C (b' a c) * quadD a * quadE c) i) (rename rev7 γ) =
        aeval (upQuad (∑ a : Fin 2, ∑ c : Fin 2, C (b' a c) * quadD a * quadE c) j) (rename rev7 γ) := by
      intro i j
      rw [← rename_rev7_beta b]
      have h := congrArg (rename rev11) (heq (rev4 i) (rev4 j))
      rwa [rename_rev11_upQuad, rename_rev11_upQuad, rev4_invol_v, rev4_invol_v] at h
    have hγ'0 : rename rev7 γ = 0 := prop933_case1 hlam' (coeff_zero_rename_rev7 h0) heq'
    have hback := congrArg (rename rev7) hγ'0
    rw [rename_rename, show rev7 ∘ rev7 = id from funext rev7_invol_v, rename_id, map_zero] at hback
    exact hback
  push Not at h2
  -- Case 3: `b 0 1 = -b 0 0` and `b 1 0 = -b 0 0`
  let p : K := b 0 0
  let q : K := b 1 1 - b 0 0
  have hb01 : b 0 1 = -p := eq_neg_of_add_eq_zero_right h1
  have hb10 : b 1 0 = -p := eq_neg_of_add_eq_zero_right h2
  have hb11 : b 1 1 = p + q := by simp [p, q]
  have hβ_eq : (∑ a : Fin 2, ∑ c : Fin 2, C (b a c) * quadD a * quadE c) =
      C p * (X 1 - X 2) * (X 4 - X 5) + C q * (X 2 - X 3) * (X 5 - X 6) := by
    simp only [Fin.sum_univ_two, hb01, hb10, hb11, p, quadD, quadE,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_add]
    ring
  rw [hβ_eq] at heq
  by_cases hq : q ≠ 0
  · exact prop933_case3_qne hq hdeg hma heq
  · push Not at hq
    have hp : p ≠ 0 := by
      intro hp0
      obtain ⟨a, c, hac⟩ := hb
      fin_cases a <;> fin_cases c
      · exact hac hp0
      · exact hac (by simp [hb01, hp0])
      · exact hac (by simp [hb10, hp0])
      · exact hac (by simp [hb11, hp0, hq])
    have hrenβ : rename rev7 (C p * (X 1 - X 2) * (X 4 - X 5) + C q * (X 2 - X 3) * (X 5 - X 6)) =
        C q * (X 1 - X 2) * (X 4 - X 5) + C p * (X 2 - X 3) * (X 5 - X 6) := by
      simp only [map_add, map_mul, map_sub, rename_C, rename_X, rev7,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
      ring
    have heq' : ∀ i j : Fin 4,
        aeval (upQuad (C q * (X 1 - X 2) * (X 4 - X 5) + C p * (X 2 - X 3) * (X 5 - X 6)) i)
          (rename rev7 γ) =
        aeval (upQuad (C q * (X 1 - X 2) * (X 4 - X 5) + C p * (X 2 - X 3) * (X 5 - X 6)) j)
          (rename rev7 γ) := by
      intro i j
      rw [← hrenβ]
      have h := congrArg (rename rev11) (heq (rev4 i) (rev4 j))
      rwa [rename_rev11_upQuad, rename_rev11_upQuad, rev4_invol_v, rev4_invol_v] at h
    have hdeg' : ∀ m ∈ (rename rev7 γ).support, 2 ≤ Finsupp.degree m := by
      intro m hm
      rw [mem_support_iff] at hm
      have h1' : (rename rev7 γ).coeff m = γ.coeff (Finsupp.mapDomain rev7 m) := by
        have hback := coeff_rename_mapDomain rev7 rev7_invol_v.injective γ (Finsupp.mapDomain rev7 m)
        have heq_m : Finsupp.mapDomain rev7 (Finsupp.mapDomain rev7 m) = m := by
          rw [← Finsupp.mapDomain_comp, show rev7 ∘ rev7 = id from funext rev7_invol_v, Finsupp.mapDomain_id]
        rwa [heq_m] at hback
      rw [h1'] at hm
      have h2' := hdeg (Finsupp.mapDomain rev7 m) (mem_support_iff.mpr hm)
      have hdeg_eq : Finsupp.degree (Finsupp.mapDomain rev7 m) = Finsupp.degree m := by
        change (Finsupp.mapDomain rev7 m).sum (fun _ n => n) = m.sum (fun _ n => n)
        exact Finsupp.sum_mapDomain_index_inj rev7_invol_v.injective
      omega
    have hγ'0 : rename rev7 γ = 0 :=
      prop933_case3_qne hp hdeg' (degreeOf_rename_rev7 hma) heq'
    have hback := congrArg (rename rev7) hγ'0
    rw [rename_rename, show rev7 ∘ rev7 = id from funext rev7_invol_v, rename_id, map_zero] at hback
    exact hback

end
end IntegrableSystems.CubeType.O2ResidualRReg
