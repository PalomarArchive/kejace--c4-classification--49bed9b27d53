module

public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegVertex
public import IntegrableSystems.Classification.CubeTypeO2ResidualRRegEdge

/-!
# Purely Algebraic Proof of Proposition 93.1 (`Prop931`)

Paper: `docs/conjectures/o2-jet-tower.md` §93 (Proposition 93.1).

This module proves `O2ResidualRReg.Prop931 (K := K)` over any field `K` of characteristic zero,
without any external CAS certificates:
* Branch A (`g 4 = g 5 = g 6 = 0`): reduces to `g 3 ≠ 0` via `rev7`, kills `X 1, X 2, X 3` in `Q'`
  (directly when `g 1 ≠ 0 ∧ g 2 ≠ 0` or `g 2 = 0`, and via the two hyperplanes `X 6 = X 5 - X 4`
  and `X 6 = X 5` when `g 1 = 0`), then solves the 4-variable multiaffine system in `X 0, X 4, X 5, X 6`.
* Branch B (`(g 4, g 5, g 6) ≠ (0, 0, 0)`): reduces to `g 6 ≠ 0` via `rev7`, uses surjectivity of
  `upLin ℓ 0` and the three master partial-derivative equations `(A), (B), (C)` for `P = pderiv 6 Q'`
  across the subcases `g 3 ≠ 0`, `g 3 = 0 ∧ g 4 ≠ 0` (using `rev7` to avoid `g 5 = g 6`), and
  `g 3 = 0 ∧ g 4 = 0`, proving `pderiv 4 Q' = pderiv 5 Q' = pderiv 6 Q' = 0` and hence `Q' = 0`.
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

/-! ## Local polynomial, multiaffine, and reversal helpers -/

private theorem eval_zs_l {σ : Type*} [DecidableEq σ] (v : σ) (p : MvPolynomial σ K) (x : σ → K) :
    eval x (zs v p) = eval (update x v 0) p := by
  rw [zs, eval_aeval_subst]
  congr 2; funext j
  by_cases hj : j = v
  · subst hj; simp [update]
  · simp [update, hj]

private theorem coeff_zs_l {σ : Type*} [DecidableEq σ] (v : σ) (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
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

private theorem notMem_vars_of_pderiv_eq_zero_l [CharZero K] {σ : Type*} [DecidableEq σ]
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

private theorem pderiv_eq_zero_of_eval_eq_l [CharZero K] {p : MvPolynomial (Fin 7) K} {v : Fin 7}
    (h : ∀ x : Fin 7 → K, eval x p = eval (update x v 0) p) :
    pderiv v p = 0 := by
  have : Infinite K := CharZero.infinite K
  have hzs : p = zs v p := by
    refine MvPolynomial.funext fun x => ?_
    rw [h x, eval_zs_l]
  rw [hzs]
  exact pderiv_eq_zero_of_notMem_vars (notMem_vars_zs_self v p)

private theorem notMem_vars_pderiv_of_degreeOf_le_one_l {σ : Type*} [DecidableEq σ]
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

private theorem degreeOf_pderiv_le_one_l {σ : Type*} [DecidableEq σ]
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

private theorem ma_decomp_l {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ K} {v : σ}
    (hma : p.degreeOf v ≤ 1) :
    p = X v * pderiv v p + zs v p := by
  ext m
  rw [MvPolynomial.coeff_add, coeff_X_mul', coeff_zs_l]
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

private theorem ma_eval_sub_l {p : MvPolynomial (Fin 7) K} {v : Fin 7}
    (hma : p.degreeOf v ≤ 1) (x : Fin 7 → K) (a b : K) :
    eval (update x v a) p - eval (update x v b) p =
      (a - b) * eval (update x v 0) (pderiv v p) := by
  have hd := ma_decomp_l hma
  have hnv1 : v ∉ (pderiv v p).vars := notMem_vars_pderiv_of_degreeOf_le_one_l hma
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

private theorem pderiv_comm_l {σ : Type*} [DecidableEq σ] (i j : σ) (p : MvPolynomial σ K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [add_right_comm, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
    ring

private theorem isHomogeneous_pderiv_l {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ K}
    {n : ℕ} (hp : p.IsHomogeneous n) (v : σ) :
    (pderiv v p).IsHomogeneous (n - 1) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hc : p.coeff (m + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul hm
  have hdeg := hp hc
  rw [Finsupp.weight_apply, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => by simp),
    Finsupp.sum_single_index (by simp)] at hdeg
  rw [Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  omega

private theorem hlo_idx_l (c : Fin 4) (i : Fin 7) :
    rev11 (loIdx c i) = loIdx (rev4 c) (rev7 i) := by
  fin_cases c <;> fin_cases i <;> rfl

private theorem hup_idx_l (l : Fin 4) (j : Fin 4) :
    rev11 (upIdx l j) = upIdx (rev4 l) (![0, 3, 2, 1] j) := by
  fin_cases l <;> fin_cases j <;> rfl

private theorem hul_l (l : Fin 4) (j : Fin 3) :
    rev4 (upperLow l j) = upperLow (rev4 l) (![2, 1, 0] j) := by
  fin_cases l <;> fin_cases j <;> rfl

private theorem rev7_invol_l : Function.Involutive rev7 := by
  intro i; fin_cases i <;> rfl

private theorem rev4_invol_l : Function.Involutive rev4 := by
  intro i; fin_cases i <;> rfl

private theorem rename_rev11_linLow_l (p : MvPolynomial (Fin 7) K) (c : Fin 4) :
    rename rev11 (linLow p c) = linLow (rename rev7 p) (rev4 c) := by
  unfold linLow
  have hcomp : (rename rev11).comp (aeval (fun i => (X (loIdx c i) : MvPolynomial (Fin 11) K))) =
      (aeval (fun i => (X (loIdx (rev4 c) i) : MvPolynomial (Fin 11) K))).comp (rename rev7) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, aeval_X, rename_X, hlo_idx_l]
  simpa only [AlgHom.comp_apply] using AlgHom.congr_fun hcomp p

private theorem rename_rev11_upLin (ℓ Q' : MvPolynomial (Fin 7) K) (l : Fin 4) :
    rename rev11 (aeval (upLin ℓ l) Q') =
      aeval (upLin (rename rev7 ℓ) (rev4 l)) (rename rev7 Q') := by
  have hcomp : (rename rev11).comp (aeval (upLin ℓ l)) =
      (aeval (upLin (rename rev7 ℓ) (rev4 l))).comp (rename rev7) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, aeval_X, rename_X]
    fin_cases i
    · change rename rev11 (X (upIdx l 0)) = X (upIdx (rev4 l) 0)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_l l 0)
    · change rename rev11 (X (upIdx l 1)) = X (upIdx (rev4 l) 3)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_l l 1)
    · change rename rev11 (X (upIdx l 2)) = X (upIdx (rev4 l) 2)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_l l 2)
    · change rename rev11 (X (upIdx l 3)) = X (upIdx (rev4 l) 1)
      rw [rename_X]; exact congrArg (X (R := K)) (hup_idx_l l 3)
    · change rename rev11 (linLow ℓ (upperLow l 0)) = linLow (rename rev7 ℓ) (upperLow (rev4 l) 2)
      rw [rename_rev11_linLow_l, hul_l l 0]; rfl
    · change rename rev11 (linLow ℓ (upperLow l 1)) = linLow (rename rev7 ℓ) (upperLow (rev4 l) 1)
      rw [rename_rev11_linLow_l, hul_l l 1]; rfl
    · change rename rev11 (linLow ℓ (upperLow l 2)) = linLow (rename rev7 ℓ) (upperLow (rev4 l) 0)
      rw [rename_rev11_linLow_l, hul_l l 2]; rfl
  simpa only [AlgHom.comp_apply] using AlgHom.congr_fun hcomp Q'

private theorem rename_rev7_lin (g : Fin 7 → K) :
    rename rev7 (∑ v : Fin 7, C (g v) * X v) = ∑ v : Fin 7, C (g (rev7 v)) * X v := by
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.ofBijective rev7 rev7_invol_l.bijective) _ _ fun v => ?_
  simp [Equiv.ofBijective_apply, rev7_invol_l v]

private theorem isHomogeneous_rename_rev7 {p : MvPolynomial (Fin 7) K} {n : ℕ}
    (hp : p.IsHomogeneous n) : (rename rev7 p).IsHomogeneous n := by
  intro m hm
  have h1 : (rename rev7 p).coeff m = p.coeff (Finsupp.mapDomain rev7 m) := by
    have hback := coeff_rename_mapDomain rev7 rev7_invol_l.injective p (Finsupp.mapDomain rev7 m)
    have heq : Finsupp.mapDomain rev7 (Finsupp.mapDomain rev7 m) = m := by
      rw [← Finsupp.mapDomain_comp, show rev7 ∘ rev7 = id from funext rev7_invol_l, Finsupp.mapDomain_id]
    rwa [heq] at hback
  rw [h1] at hm
  have hdeg := hp hm
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp)] at hdeg
  exact hdeg

private theorem degreeOf_rename_rev7_l {p : MvPolynomial (Fin 7) K}
    (hma : ∀ v : Fin 7, p.degreeOf v ≤ 1) (v : Fin 7) :
    (rename rev7 p).degreeOf v ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff] at hm
  have h1 : (rename rev7 p).coeff m = p.coeff (Finsupp.mapDomain rev7 m) := by
    have hback := coeff_rename_mapDomain rev7 rev7_invol_l.injective p (Finsupp.mapDomain rev7 m)
    have heq : Finsupp.mapDomain rev7 (Finsupp.mapDomain rev7 m) = m := by
      rw [← Finsupp.mapDomain_comp, show rev7 ∘ rev7 = id from funext rev7_invol_l, Finsupp.mapDomain_id]
    rwa [heq] at hback
  rw [h1] at hm
  have hle := le_trans (le_degreeOf_of_mem_support (rev7 v) (mem_support_iff.mpr hm)) (hma (rev7 v))
  have hmv : Finsupp.mapDomain rev7 m (rev7 v) = m v := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    simp only [Finsupp.single_apply, rev7_invol_l.injective.eq_iff]
    by_cases hv : v ∈ m.support
    · simp [Finset.sum_ite_eq', hv]
    · simp [Finset.sum_ite_eq', hv, Finsupp.notMem_support_iff.mp hv]
  omega

private theorem eq_zero_of_free_456_l [CharZero K] {ℓ Q' : MvPolynomial (Fin 7) K}
    {n : ℕ} (hn : 2 ≤ n) (hQ'hom : Q'.IsHomogeneous n)
    (hd4 : pderiv 4 Q' = 0) (hd5 : pderiv 5 Q' = 0) (hd6 : pderiv 6 Q' = 0)
    (heq : ∀ i j : Fin 4, aeval (upLin ℓ i) Q' = aeval (upLin ℓ j) Q') :
    Q' = 0 := by
  have : Infinite K := CharZero.infinite K
  have h0 : Q'.coeff 0 = 0 := by
    by_contra hne
    have := hQ'hom hne
    simp at this
    omega
  have h4 : (4 : Fin 7) ∉ Q'.vars := notMem_vars_of_pderiv_eq_zero_l hd4
  have h5 : (5 : Fin 7) ∉ Q'.vars := notMem_vars_of_pderiv_eq_zero_l hd5
  have h6 : (6 : Fin 7) ∉ Q'.vars := notMem_vars_of_pderiv_eq_zero_l hd6
  have hdrop : ∀ x : Fin 7 → K, eval x Q' = eval ![x 0, x 1, x 2, x 3, 0, 0, 0] Q' := fun x => by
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
  have hl01 : ![eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upLin ℓ 0 0),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upLin ℓ 0 1),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upLin ℓ 0 2),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upLin ℓ 0 3),
                0, 0, 0] = ![x 0, x 1, x 2, x 3, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [upLin, upIdx]
  have hr01 : ![eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upLin ℓ 1 0),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upLin ℓ 1 1),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upLin ℓ 1 2),
                eval ![0, x 0, 0, 0, 0, x 1, x 2, x 3, 0, 0, 0] (upLin ℓ 1 3),
                0, 0, 0] = ![0, x 1, 0, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [upLin, upIdx]
  rw [hl01, hr01] at h01
  have h02 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0]) (heq 0 2)
  rw [eval_aeval_subst, eval_aeval_subst] at h02
  conv_lhs at h02 => rw [hdrop]
  conv_rhs at h02 => rw [hdrop]
  have hl02 : ![eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upLin ℓ 0 0),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upLin ℓ 0 1),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upLin ℓ 0 2),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upLin ℓ 0 3),
                0, 0, 0] = ![0, x 1, 0, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [upLin, upIdx]
  have hr02 : ![eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upLin ℓ 2 0),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upLin ℓ 2 1),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upLin ℓ 2 2),
                eval ![0, 0, 0, 0, 0, x 1, 0, 0, 0, 0, 0] (upLin ℓ 2 3),
                0, 0, 0] = 0 := by
    funext i; fin_cases i <;> simp [upLin, upIdx]
  rw [hl02, hr02, eval_zero, constantCoeff_eq] at h02
  rw [h01, h02, h0]

private theorem eval_linLow_g (g : Fin 7 → K) (hg0 : g 0 = 0) (z : Fin 11 → K) (c : Fin 4) :
    eval z (linLow (∑ v : Fin 7, C (g v) * X v) c) =
      g 1 * z (loIdx c 1) + g 2 * z (loIdx c 2) + g 3 * z (loIdx c 3) +
      g 4 * z (loIdx c 4) + g 5 * z (loIdx c 5) + g 6 * z (loIdx c 6) := by
  simp only [linLow, eval_aeval_subst, Fin.sum_univ_seven, map_add, map_mul, eval_C, eval_X,
    hg0, zero_mul, zero_add]

/-! ## Branch A: `g 4 = g 5 = g 6 = 0` and `g 3 ≠ 0` -/

/-- If `Q'` is homogeneous of degree `n ≥ 2`, multiaffine, and free of `X 1, X 2, X 3`,
with `g 4 = g 5 = g 6 = 0`, `g 3 ≠ 0`, `g 1 + g 2 + g 3 = 0`, then `Q' = 0`. -/
private theorem ne_of_eval_ne_l (a b : Fin 7 →₀ ℕ) (i : Fin 7) (h : a i ≠ b i) : a ≠ b :=
  fun heq => h (by rw [heq])

set_option maxHeartbeats 800000 in
private theorem prop931_only0456 [CharZero K] {g : Fin 7 → K}
    (hg0 : g 0 = 0) (hg123 : g 1 + g 2 + g 3 = 0) (hg3 : g 3 ≠ 0)
    (hg4 : g 4 = 0) (hg5 : g 5 = 0) (hg6 : g 6 = 0)
    {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7) {Q' : MvPolynomial (Fin 7) K}
    (hQ'hom : Q'.IsHomogeneous n) (hma : ∀ v : Fin 7, Q'.degreeOf v ≤ 1)
    (h1 : (1 : Fin 7) ∉ Q'.vars) (h2 : (2 : Fin 7) ∉ Q'.vars) (h3 : (3 : Fin 7) ∉ Q'.vars)
    (heq : ∀ i j : Fin 4,
      aeval (upLin (∑ v : Fin 7, C (g v) * X v) i) Q' =
      aeval (upLin (∑ v : Fin 7, C (g v) * X v) j) Q') :
    Q' = 0 := by
  set ℓ : MvPolynomial (Fin 7) K := ∑ v : Fin 7, C (g v) * X v
  have hsupp_sub : ∀ m ∈ Q'.support, m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧
      m 0 ≤ 1 ∧ m 4 ≤ 1 ∧ m 5 ≤ 1 ∧ m 6 ≤ 1 ∧ m 0 + m 4 + m 5 + m 6 = n := fun m hm => by
    have hm1 : m 1 = 0 := by
      by_contra hne; exact h1 ((mem_vars_iff_mem_support 1).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩)
    have hm2 : m 2 = 0 := by
      by_contra hne; exact h2 ((mem_vars_iff_mem_support 2).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩)
    have hm3 : m 3 = 0 := by
      by_contra hne; exact h3 ((mem_vars_iff_mem_support 3).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩)
    have hle0 : m 0 ≤ 1 := le_trans (le_degreeOf_of_mem_support 0 hm) (hma 0)
    have hle4 : m 4 ≤ 1 := le_trans (le_degreeOf_of_mem_support 4 hm) (hma 4)
    have hle5 : m 5 ≤ 1 := le_trans (le_degreeOf_of_mem_support 5 hm) (hma 5)
    have hle6 : m 6 ≤ 1 := le_trans (le_degreeOf_of_mem_support 6 hm) (hma 6)
    have hdeg := hQ'hom (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
    simp only [Fin.sum_univ_seven, Pi.one_apply, smul_eq_mul, mul_one, hm1, hm2, hm3, add_zero] at hdeg
    exact ⟨hm1, hm2, hm3, hle0, hle4, hle5, hle6, hdeg⟩
  have hev_z : ∀ (z1 z2 z3 z4 : K) (i j : Fin 4),
      eval (fun k => eval ![0, z1, z2, z3, z4, 0, 0, 0, 0, 0, 0] (upLin ℓ i k)) Q' =
      eval (fun k => eval ![0, z1, z2, z3, z4, 0, 0, 0, 0, 0, 0] (upLin ℓ j k)) Q' := by
    intro z1 z2 z3 z4 i j
    have := congrArg (MvPolynomial.eval ![0, z1, z2, z3, z4, 0, 0, 0, 0, 0, 0]) (heq i j)
    rwa [eval_aeval_subst, eval_aeval_subst] at this
  have hlin : ∀ z1 z2 z3 z4 : K,
      eval ![0, z1, z2, z3, z4, 0, 0, 0, 0, 0, 0] (linLow ℓ 0) = g 1 * z1 + g 2 * z2 + g 3 * z3 ∧
      eval ![0, z1, z2, z3, z4, 0, 0, 0, 0, 0, 0] (linLow ℓ 1) = g 1 * z1 + g 2 * z2 + g 3 * z4 ∧
      eval ![0, z1, z2, z3, z4, 0, 0, 0, 0, 0, 0] (linLow ℓ 2) = g 1 * z1 + g 2 * z3 + g 3 * z4 ∧
      eval ![0, z1, z2, z3, z4, 0, 0, 0, 0, 0, 0] (linLow ℓ 3) = g 1 * z2 + g 2 * z3 + g 3 * z4 := by
    intro z1 z2 z3 z4
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [eval_linLow_g g hg0]; simp [loIdx, hg4, hg5, hg6])
  -- If `n ≥ 5`, `Q' = 0` immediately since `m 0 + m 4 + m 5 + m 6 ≤ 4`:
  by_cases hn5 : 5 ≤ n
  · ext m; rw [AddMonoidAlgebra.coeff_zero]; by_contra hne
    have h := hsupp_sub m (mem_support_iff.mpr hne)
    omega
  -- Now `n ∈ {2, 3, 4}`:
  have hn_cases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · -- `n = 2`: 6 monomials `X0*X4, X0*X5, X0*X6, X4*X5, X4*X6, X5*X6`
    let m04 : Fin 7 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 4 1
    let m05 : Fin 7 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 5 1
    let m06 : Fin 7 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 6 1
    let m45 : Fin 7 →₀ ℕ := Finsupp.single 4 1 + Finsupp.single 5 1
    let m46 : Fin 7 →₀ ℕ := Finsupp.single 4 1 + Finsupp.single 6 1
    let m56 : Fin 7 →₀ ℕ := Finsupp.single 5 1 + Finsupp.single 6 1
    let c04 := Q'.coeff m04
    let c05 := Q'.coeff m05
    let c06 := Q'.coeff m06
    let c45 := Q'.coeff m45
    let c46 := Q'.coeff m46
    let c56 := Q'.coeff m56
    have hQ'_eq : Q' = C c04 * X 0 * X 4 + C c05 * X 0 * X 5 + C c06 * X 0 * X 6 +
        C c45 * X 4 * X 5 + C c46 * X 4 * X 6 + C c56 * X 5 * X 6 := by
      ext m
      have hterm : ∀ (a b : Fin 7) (c : K), a ≠ b →
          (C c * X a * X b : MvPolynomial (Fin 7) K).coeff m =
            if m = Finsupp.single a 1 + Finsupp.single b 1 then c else 0 := fun a b c _ => by
        rw [mul_assoc, coeff_C_mul, MvPolynomial.X, MvPolynomial.X, monomial_mul,
          one_mul, coeff_monomial]
        by_cases h : Finsupp.single a 1 + Finsupp.single b 1 = m
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [MvPolynomial.coeff_add,
        hterm 0 4 c04 (by decide), hterm 0 5 c05 (by decide), hterm 0 6 c06 (by decide),
        hterm 4 5 c45 (by decide), hterm 4 6 c46 (by decide), hterm 5 6 c56 (by decide)]
      by_cases hm : m ∈ Q'.support
      · obtain ⟨hm1, hm2, hm3, hle0, hle4, hle5, hle6, hsum⟩ := hsupp_sub m hm
        have hcases : m = m04 ∨ m = m05 ∨ m = m06 ∨ m = m45 ∨ m = m46 ∨ m = m56 := by
          interval_cases hm0 : m 0 <;> interval_cases hm4 : m 4 <;>
            interval_cases hm5 : m 5 <;> interval_cases hm6 : m 6 <;> try omega
          · right; right; right; right; right; ext i; fin_cases i <;> simp [m56, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
          · right; right; right; right; left; ext i; fin_cases i <;> simp [m46, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
          · right; right; right; left; ext i; fin_cases i <;> simp [m45, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
          · right; right; left; ext i; fin_cases i <;> simp [m06, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
          · right; left; ext i; fin_cases i <;> simp [m05, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
          · left; ext i; fin_cases i <;> simp [m04, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [if_pos (rfl : m04 = m04),
            if_neg (ne_of_eval_ne_l m04 m05 4 (by simp [m04, m05])),
            if_neg (ne_of_eval_ne_l m04 m06 4 (by simp [m04, m06])),
            if_neg (ne_of_eval_ne_l m04 m45 0 (by simp [m04, m45])),
            if_neg (ne_of_eval_ne_l m04 m46 0 (by simp [m04, m46])),
            if_neg (ne_of_eval_ne_l m04 m56 0 (by simp [m04, m56]))]
          simp [c04]
        · rw [if_neg (ne_of_eval_ne_l m05 m04 5 (by simp [m04, m05])),
            if_pos (rfl : m05 = m05),
            if_neg (ne_of_eval_ne_l m05 m06 5 (by simp [m05, m06])),
            if_neg (ne_of_eval_ne_l m05 m45 0 (by simp [m05, m45])),
            if_neg (ne_of_eval_ne_l m05 m46 0 (by simp [m05, m46])),
            if_neg (ne_of_eval_ne_l m05 m56 0 (by simp [m05, m56]))]
          simp [c05]
        · rw [if_neg (ne_of_eval_ne_l m06 m04 6 (by simp [m04, m06])),
            if_neg (ne_of_eval_ne_l m06 m05 6 (by simp [m05, m06])),
            if_pos (rfl : m06 = m06),
            if_neg (ne_of_eval_ne_l m06 m45 0 (by simp [m06, m45])),
            if_neg (ne_of_eval_ne_l m06 m46 0 (by simp [m06, m46])),
            if_neg (ne_of_eval_ne_l m06 m56 0 (by simp [m06, m56]))]
          simp [c06]
        · rw [if_neg (ne_of_eval_ne_l m45 m04 0 (by simp [m04, m45])),
            if_neg (ne_of_eval_ne_l m45 m05 0 (by simp [m05, m45])),
            if_neg (ne_of_eval_ne_l m45 m06 0 (by simp [m06, m45])),
            if_pos (rfl : m45 = m45),
            if_neg (ne_of_eval_ne_l m45 m46 5 (by simp [m45, m46])),
            if_neg (ne_of_eval_ne_l m45 m56 4 (by simp [m45, m56]))]
          simp [c45]
        · rw [if_neg (ne_of_eval_ne_l m46 m04 0 (by simp [m04, m46])),
            if_neg (ne_of_eval_ne_l m46 m05 0 (by simp [m05, m46])),
            if_neg (ne_of_eval_ne_l m46 m06 0 (by simp [m06, m46])),
            if_neg (ne_of_eval_ne_l m46 m45 6 (by simp [m45, m46])),
            if_pos (rfl : m46 = m46),
            if_neg (ne_of_eval_ne_l m46 m56 4 (by simp [m46, m56]))]
          simp [c46]
        · rw [if_neg (ne_of_eval_ne_l m56 m04 0 (by simp [m04, m56])),
            if_neg (ne_of_eval_ne_l m56 m05 0 (by simp [m05, m56])),
            if_neg (ne_of_eval_ne_l m56 m06 0 (by simp [m06, m56])),
            if_neg (ne_of_eval_ne_l m56 m45 6 (by simp [m45, m56])),
            if_neg (ne_of_eval_ne_l m56 m46 5 (by simp [m46, m56])),
            if_pos (rfl : m56 = m56)]
          simp [c56]
      · rw [notMem_support_iff.mp hm]
        have hz : ∀ d : Fin 7 →₀ ℕ, (if m = d then Q'.coeff d else 0) = 0 := fun d => by
          by_cases h : m = d
          · subst h; simp [notMem_support_iff.mp hm]
          · simp [h]
        simp [c04, c05, c06, c45, c46, c56, m04, m05, m06, m45, m46, m56, hz]
    have hev : ∀ x : Fin 7 → K, eval x Q' =
        c04 * x 0 * x 4 + c05 * x 0 * x 5 + c06 * x 0 * x 6 +
        c45 * x 4 * x 5 + c46 * x 4 * x 6 + c56 * x 5 * x 6 := fun x => by
      rw [hQ'_eq]; simp
    have hpt : ∀ (z1 z2 z3 z4 : K) (i j : Fin 4),
        let y0 := g 1 * z1 + g 2 * z2 + g 3 * z3
        let y1 := g 1 * z1 + g 2 * z2 + g 3 * z4
        let y2 := g 1 * z1 + g 2 * z3 + g 3 * z4
        let y3 := g 1 * z2 + g 2 * z3 + g 3 * z4
        let f : Fin 4 → K := ![
          c04 * z1 * y0 + c05 * z1 * y1 + c06 * z1 * y2 + c45 * y0 * y1 + c46 * y0 * y2 + c56 * y1 * y2,
          c04 * z2 * y0 + c05 * z2 * y1 + c06 * z2 * y3 + c45 * y0 * y1 + c46 * y0 * y3 + c56 * y1 * y3,
          c04 * z3 * y0 + c05 * z3 * y2 + c06 * z3 * y3 + c45 * y0 * y2 + c46 * y0 * y3 + c56 * y2 * y3,
          c04 * z4 * y1 + c05 * z4 * y2 + c06 * z4 * y3 + c45 * y1 * y2 + c46 * y1 * y3 + c56 * y2 * y3]
        f i = f j := fun z1 z2 z3 z4 i j => by
      have h := hev_z z1 z2 z3 z4 i j
      rw [hev, hev] at h
      obtain ⟨hl0, hl1, hl2, hl3⟩ := hlin z1 z2 z3 z4
      fin_cases i <;> fin_cases j <;>
        simpa [upLin, upIdx, upperLow, hl0, hl1, hl2, hl3] using h
    -- `(0,0,0,1)` and `(1,1,1,2)` give `c04 = 0` and `(c05 + c06) + (c45 + c46) * g 3 = 0`:
    have e1 := hpt 0 0 0 1 0 3
    have e2 := hpt 1 1 1 2 0 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val] at e1 e2
    have hg1_sub : g 1 = -g 2 - g 3 := by linear_combination hg123
    have hc04 : c04 = 0 := by
      have h : c04 * g 3 = 0 := by
        rw [hg1_sub] at e1 e2
        linear_combination -(e2 - e1)
      exact (mul_eq_zero.mp h).resolve_right hg3
    have hrel1 : c05 + c06 + (c45 + c46) * g 3 = 0 := by
      have h' : (c05 + c06 + (c45 + c46) * g 3) * g 3 = 0 := by
        rw [hc04] at e1
        linear_combination -e1
      exact (mul_eq_zero.mp h').resolve_right hg3
    -- `(0,0,1,0)` and `(1,1,2,1)` give `c05 * g 2 = 0` and `c46 * g 3 * g 2 = c56 * g 2 ^ 2`:
    have e3 := hpt 0 0 1 0 0 3
    have e4 := hpt 1 1 2 1 0 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val] at e3 e4
    have hc05_g2 : c05 * g 2 = 0 := by
      rw [hc04, hg1_sub] at e3 e4
      linear_combination -(e4 - e3)
    have hrel2 : c46 * g 3 * g 2 = c56 * g 2 ^ 2 := by
      rw [hc04] at e3
      linear_combination e3
    -- `(1,0,0,0)` and `(2,1,1,1)` give `c06 * g 1 = 0` and `(c05 + c06) * g 1 + (c46 + c56) * g 1 ^ 2 = 0`:
    have e5 := hpt 1 0 0 0 0 3
    have e6 := hpt 2 1 1 1 0 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val] at e5 e6
    have hc06_g1 : c06 * g 1 = 0 := by
      rw [hc04] at e5 e6
      rw [hg1_sub] at e5 e6 ⊢
      linear_combination e6 - e5
    have hrel3 : (c05 + c06) * g 1 + (c46 + c56) * g 1 ^ 2 = 0 := by
      rw [hc04] at e5
      linear_combination e5
    -- Split on `g 1 = 0` vs `g 2 = 0` vs both nonzero:
    have hall0 : c05 = 0 ∧ c06 = 0 ∧ c45 = 0 ∧ c46 = 0 ∧ c56 = 0 := by
      by_cases hg1 : g 1 = 0
      · have hg2 : g 2 = -g 3 := by linear_combination hg123 - hg1
        have hg2ne : g 2 ≠ 0 := by rw [hg2]; exact neg_ne_zero.mpr hg3
        have hg3' : g 3 = -g 2 := by linear_combination hg2
        have hc05 : c05 = 0 := (mul_eq_zero.mp hc05_g2).resolve_right hg2ne
        have e7 := hpt 0 1 2 0 0 1
        have e8 := hpt 0 1 2 0 0 3
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.cons_val, hc04, hc05, hg1] at e7 e8 hrel1 hrel2
        have hc06 : c06 = 0 := by
          have h' : 2 * c06 * g 2 = 0 := by
            rw [hg3'] at e7; linear_combination -e7
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hg2ne)).resolve_left (by norm_num)
        have hc56 : c56 = -c46 := by
          have : (c46 + c56) * g 2 ^ 2 = 0 := by
            rw [hg3'] at hrel2; linear_combination -hrel2
          exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hg2ne))
        have hc45 : c45 = -c46 := by
          rw [hc06, zero_add, zero_add] at hrel1
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hrel1).resolve_right hg3)
        have hc46 : c46 = 0 := by
          rw [hc06, hc45, hc56, hg3'] at e8
          have : c46 * g 2 ^ 2 = 0 := by linear_combination e8
          exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hg2ne)
        exact ⟨hc05, hc06, by simp [hc45, hc46], hc46, by simp [hc56, hc46]⟩
      · by_cases hg2 : g 2 = 0
        · have hg1' : g 1 = -g 3 := by linear_combination hg123 - hg2
          have hg3' : g 3 = -g 1 := by linear_combination hg1'
          have hc06 : c06 = 0 := (mul_eq_zero.mp hc06_g1).resolve_right hg1
          have e7 := hpt 1 2 0 0 1 2
          have e8 := hpt 1 0 2 0 0 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.cons_val, hc04, hc06, hg2] at e7 e8 hrel1 hrel3
          have hc05 : c05 = 0 := by
            have : 2 * c05 * g 1 = 0 := by linear_combination e7
            exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hg1)).resolve_left (by norm_num)
          have hc45 : c45 = -c46 := by
            rw [hc05, add_zero, zero_add] at hrel1
            exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hrel1).resolve_right hg3)
          have hc56 : c56 = -c46 := by
            rw [hc05, add_zero, zero_mul, zero_add] at hrel3
            exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hrel3).resolve_right (pow_ne_zero 2 hg1))
          have hc46 : c46 = 0 := by
            rw [hc05, hc45, hc56, hg3'] at e8
            have : 2 * c46 * g 1 ^ 2 = 0 := by linear_combination -e8
            exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hg1))).resolve_left (by norm_num)
          exact ⟨hc05, hc06, by simp [hc45, hc46], hc46, by simp [hc56, hc46]⟩
        · have hc05 : c05 = 0 := (mul_eq_zero.mp hc05_g2).resolve_right hg2
          have hc06 : c06 = 0 := (mul_eq_zero.mp hc06_g1).resolve_right hg1
          have hc45 : c45 = -c46 := by
            rw [hc05, hc06, zero_add, zero_add] at hrel1
            exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hrel1).resolve_right hg3)
          have hc56 : c56 = -c46 := by
            rw [hc05, hc06, zero_add, zero_mul, zero_add] at hrel3
            exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hrel3).resolve_right (pow_ne_zero 2 hg1))
          have hc46 : c46 = 0 := by
            rw [hc56] at hrel2
            have : c46 * g 2 * g 1 = 0 := by linear_combination -hrel2 + c46 * g 2 * hg123
            exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hg1)).resolve_right hg2
          exact ⟨hc05, hc06, by simp [hc45, hc46], hc46, by simp [hc56, hc46]⟩
    rcases hall0 with ⟨hc05, hc06, hc45, hc46, hc56⟩
    rw [hQ'_eq, hc04, hc05, hc06, hc45, hc46, hc56]
    simp
  · -- `n = 3`: 4 monomials `X4*X5*X6, X0*X5*X6, X0*X4*X6, X0*X4*X5`
    let m0 : Fin 7 →₀ ℕ := Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 6 1
    let m4 : Fin 7 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 5 1 + Finsupp.single 6 1
    let m5 : Fin 7 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 4 1 + Finsupp.single 6 1
    let m6 : Fin 7 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 4 1 + Finsupp.single 5 1
    let c0 := Q'.coeff m0
    let c4 := Q'.coeff m4
    let c5 := Q'.coeff m5
    let c6 := Q'.coeff m6
    have hQ'_eq : Q' = C c0 * X 4 * X 5 * X 6 + C c4 * X 0 * X 5 * X 6 +
        C c5 * X 0 * X 4 * X 6 + C c6 * X 0 * X 4 * X 5 := by
      ext m
      have hterm : ∀ (a b d : Fin 7) (c : K),
          (C c * X a * X b * X d : MvPolynomial (Fin 7) K).coeff m =
            if m = Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single d 1 then c else 0 :=
        fun a b d c => by
          rw [mul_assoc, mul_assoc, coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.X, monomial_mul, monomial_mul, one_mul, one_mul, ← add_assoc,
            coeff_monomial]
          by_cases h : Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single d 1 = m
          · subst h; simp
          · simp [h, Ne.symm h]
      simp only [MvPolynomial.coeff_add, hterm 4 5 6 c0, hterm 0 5 6 c4, hterm 0 4 6 c5, hterm 0 4 5 c6]
      by_cases hm : m ∈ Q'.support
      · obtain ⟨hm1, hm2, hm3, hle0, hle4, hle5, hle6, hsum⟩ := hsupp_sub m hm
        have hcases : m = m0 ∨ m = m4 ∨ m = m5 ∨ m = m6 := by
          interval_cases hm0 : m 0 <;> interval_cases hm4 : m 4 <;>
            interval_cases hm5 : m 5 <;> interval_cases hm6 : m 6 <;> try omega
          · left; ext i; fin_cases i <;> simp [m0, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
          · right; left; ext i; fin_cases i <;> simp [m4, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
          · right; right; left; ext i; fin_cases i <;> simp [m5, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
          · right; right; right; ext i; fin_cases i <;> simp [m6, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [if_pos (rfl : m0 = m0),
            if_neg (ne_of_eval_ne_l m0 m4 0 (by simp [m0, m4])),
            if_neg (ne_of_eval_ne_l m0 m5 0 (by simp [m0, m5])),
            if_neg (ne_of_eval_ne_l m0 m6 0 (by simp [m0, m6]))]
          simp [c0]
        · rw [if_neg (ne_of_eval_ne_l m4 m0 0 (by simp [m0, m4])),
            if_pos (rfl : m4 = m4),
            if_neg (ne_of_eval_ne_l m4 m5 4 (by simp [m4, m5])),
            if_neg (ne_of_eval_ne_l m4 m6 4 (by simp [m4, m6]))]
          simp [c4]
        · rw [if_neg (ne_of_eval_ne_l m5 m0 0 (by simp [m0, m5])),
            if_neg (ne_of_eval_ne_l m5 m4 5 (by simp [m4, m5])),
            if_pos (rfl : m5 = m5),
            if_neg (ne_of_eval_ne_l m5 m6 5 (by simp [m5, m6]))]
          simp [c5]
        · rw [if_neg (ne_of_eval_ne_l m6 m0 0 (by simp [m0, m6])),
            if_neg (ne_of_eval_ne_l m6 m4 6 (by simp [m4, m6])),
            if_neg (ne_of_eval_ne_l m6 m5 6 (by simp [m5, m6])),
            if_pos (rfl : m6 = m6)]
          simp [c6]
      · rw [notMem_support_iff.mp hm]
        have hz : ∀ d : Fin 7 →₀ ℕ, (if m = d then Q'.coeff d else 0) = 0 := fun d => by
          by_cases h : m = d
          · subst h; simp [notMem_support_iff.mp hm]
          · simp [h]
        simp [c0, c4, c5, c6, m0, m4, m5, m6, hz]
    have hev : ∀ x : Fin 7 → K, eval x Q' =
        c0 * x 4 * x 5 * x 6 + c4 * x 0 * x 5 * x 6 + c5 * x 0 * x 4 * x 6 + c6 * x 0 * x 4 * x 5 :=
      fun x => by rw [hQ'_eq]; simp
    have hpt : ∀ (z1 z2 z3 z4 : K) (i j : Fin 4),
        let y0 := g 1 * z1 + g 2 * z2 + g 3 * z3
        let y1 := g 1 * z1 + g 2 * z2 + g 3 * z4
        let y2 := g 1 * z1 + g 2 * z3 + g 3 * z4
        let y3 := g 1 * z2 + g 2 * z3 + g 3 * z4
        let f : Fin 4 → K := ![
          c0 * y0 * y1 * y2 + c4 * z1 * y1 * y2 + c5 * z1 * y0 * y2 + c6 * z1 * y0 * y1,
          c0 * y0 * y1 * y3 + c4 * z2 * y1 * y3 + c5 * z2 * y0 * y3 + c6 * z2 * y0 * y1,
          c0 * y0 * y2 * y3 + c4 * z3 * y2 * y3 + c5 * z3 * y0 * y3 + c6 * z3 * y0 * y2,
          c0 * y1 * y2 * y3 + c4 * z4 * y2 * y3 + c5 * z4 * y1 * y3 + c6 * z4 * y1 * y2]
        f i = f j := fun z1 z2 z3 z4 i j => by
      have h := hev_z z1 z2 z3 z4 i j
      rw [hev, hev] at h
      obtain ⟨hl0, hl1, hl2, hl3⟩ := hlin z1 z2 z3 z4
      fin_cases i <;> fin_cases j <;>
        simpa [upLin, upIdx, upperLow, hl0, hl1, hl2, hl3] using h
    have e1 := hpt 0 0 0 1 0 3
    have e2 := hpt 1 1 1 2 0 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val] at e1 e2
    have hg1_sub : g 1 = -g 2 - g 3 := by linear_combination hg123
    have hc56 : c5 + c6 = 0 := by
      have h' : (c5 + c6) * g 3 ^ 2 = 0 := by
        rw [hg1_sub] at e1 e2
        linear_combination -(e2 - e1)
      exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero 2 hg3)
    have hc4 : c4 = -c0 * g 3 := by
      have h : (c0 * g 3 + c4) * g 3 ^ 2 = 0 := by
        linear_combination -e1 - hc56 * g 3 ^ 2
      have h' := (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hg3)
      linear_combination h'
    have hc5 : c5 = -c6 := eq_neg_of_add_eq_zero_left hc56
    have hall0 : c0 = 0 ∧ c6 = 0 := by
      by_cases hg1 : g 1 = 0
      · have hg2 : g 2 = -g 3 := by linear_combination hg123 - hg1
        have hg2ne : g 2 ≠ 0 := by rw [hg2]; exact neg_ne_zero.mpr hg3
        have hg3' : g 3 = -g 2 := by linear_combination hg2
        have e3 := hpt 0 1 2 0 0 3
        have e4 := hpt 0 1 2 0 1 3
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.cons_val] at e3 e4
        rw [hc4, hc5, hg1, hg3'] at e3 e4
        have hc0 : c0 = 0 := by
          have : 6 * c0 * g 2 ^ 3 = 0 := by linear_combination -e3
          exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 hg2ne))).resolve_left (by norm_num)
        rw [hc0] at e4
        have hc6 : c6 = 0 := by
          have : c6 * g 2 ^ 2 = 0 := by linear_combination e4
          exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hg2ne)
        exact ⟨hc0, hc6⟩
      · have e3 := hpt 1 0 0 0 0 3
        have e4 := hpt 2 1 1 1 0 3
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.cons_val] at e3 e4
        have hc0_diff : c0 * (g 1 - g 3) = 0 := by
          rw [hc4, hc5] at e3
          have : c0 * (g 1 - g 3) * g 1 ^ 2 = 0 := by linear_combination e3
          exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hg1)
        have hc6_eq : c6 = -c0 * g 3 := by
          have h : (c4 - c6) * g 1 ^ 2 = 0 := by
            rw [hg1_sub] at e3 e4 ⊢
            linear_combination e4 - e3 - hc56 * (-g 2 - g 3) ^ 2
          have h' := (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hg1)
          linear_combination -h' + hc4
        by_cases hg2 : g 2 = 0
        · have hg13 : g 1 - g 3 ≠ 0 := by
            have : g 1 - g 3 = -2 * g 3 := by linear_combination hg123 - hg2
            rw [this]; exact mul_ne_zero (by norm_num) hg3
          have hc0 : c0 = 0 := (mul_eq_zero.mp hc0_diff).resolve_right hg13
          exact ⟨hc0, by simp [hc6_eq, hc0]⟩
        · have e5 := hpt 1 1 2 1 0 3
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.cons_val] at e5
          rw [hc4, hc5, hc6_eq] at e5
          have hc0 : c0 = 0 := by
            have : c0 * g 3 * g 2 * g 1 = 0 := by
              rw [hg1_sub] at e5 ⊢
              linear_combination -e5
            exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hg1)).resolve_right hg2)).resolve_right hg3
          exact ⟨hc0, by simp [hc6_eq, hc0]⟩
    rw [hQ'_eq, hall0.1, hall0.2, hc4, hc5, hall0.1, hall0.2]
    simp
  · -- `n = 4`: single monomial `X0*X4*X5*X6`
    let m0456 : Fin 7 →₀ ℕ :=
      Finsupp.single 0 1 + Finsupp.single 4 1 + Finsupp.single 5 1 + Finsupp.single 6 1
    let c := Q'.coeff m0456
    have hQ'_eq : Q' = C c * X 0 * X 4 * X 5 * X 6 := by
      ext m
      rw [mul_assoc, mul_assoc, mul_assoc, coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.X, MvPolynomial.X, monomial_mul, monomial_mul, monomial_mul,
        one_mul, one_mul, one_mul, ← add_assoc, ← add_assoc, coeff_monomial]
      by_cases hm : m ∈ Q'.support
      · obtain ⟨hm1, hm2, hm3, hle0, hle4, hle5, hle6, hsum⟩ := hsupp_sub m hm
        have hmeq : m0456 = m := by
          ext i; fin_cases i <;> simp [m0456, hm1, hm2, hm3] <;> omega
        subst hmeq; simp [m0456, c]
      · rw [notMem_support_iff.mp hm]
        by_cases h : m0456 = m
        · subst h; simp [m0456, c, notMem_support_iff.mp hm]
        · simp [m0456, h]
    have e1 := hev_z 0 0 0 1 0 3
    rw [hQ'_eq] at e1
    obtain ⟨hl0, hl1, hl2, hl3⟩ := hlin 0 0 0 1
    simp only [map_mul, eval_C, eval_X, upLin, upIdx, upperLow, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val, hl0, hl1, hl2, hl3, mul_zero, zero_mul, zero_add, add_zero, mul_one] at e1
    have hc0 : c = 0 := by
      have : c * g 3 ^ 3 = 0 := by linear_combination -e1
      exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 hg3)
    rw [hQ'_eq, hc0, map_zero, zero_mul, zero_mul, zero_mul, zero_mul]

private theorem prop931_branchA [CharZero K] {g : Fin 7 → K}
    (hg0 : g 0 = 0) (hg123 : g 1 + g 2 + g 3 = 0) (hg3 : g 3 ≠ 0)
    (hg4 : g 4 = 0) (hg5 : g 5 = 0) (hg6 : g 6 = 0)
    {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7) {Q' : MvPolynomial (Fin 7) K}
    (hQ'hom : Q'.IsHomogeneous n) (hma : ∀ v : Fin 7, Q'.degreeOf v ≤ 1)
    (heq : ∀ i j : Fin 4,
      aeval (upLin (∑ v : Fin 7, C (g v) * X v) i) Q' =
      aeval (upLin (∑ v : Fin 7, C (g v) * X v) j) Q') :
    Q' = 0 := by
  have : Infinite K := CharZero.infinite K
  set ℓ : MvPolynomial (Fin 7) K := ∑ v : Fin 7, C (g v) * X v
  -- Show `1, 2, 3 ∉ Q'.vars`, then apply `prop931_only0456`!
  have h123 : (1 : Fin 7) ∉ Q'.vars ∧ (2 : Fin 7) ∉ Q'.vars ∧ (3 : Fin 7) ∉ Q'.vars := by
    by_cases hg1 : g 1 ≠ 0
    · by_cases hg2 : g 2 ≠ 0
      · -- Subcase A1: `g 1 ≠ 0 ∧ g 2 ≠ 0 ∧ g 3 ≠ 0`: `upLin ℓ 0` is surjective!
        let zOf : (Fin 7 → K) → Fin 11 → K := fun x =>
          let z3 := x 0 + (x 5 - x 4 - x 6) / g 1
          let z4 := z3 + (x 5 - x 4) / g 3
          let z2 := (x 4 - g 1 * x 0 - g 3 * z3) / g 2
          ![0, x 0, z2, z3, z4, x 1, x 2, x 3, 0, 0, 0]
        have hup0 : ∀ x : Fin 7 → K, (fun i => eval (zOf x) (upLin ℓ 0 i)) = x := fun x => by
          have hl0 : eval (zOf x) (linLow ℓ 0) = x 4 := by
            rw [eval_linLow_g g hg0]; simp only [zOf, loIdx, hg4, hg5, hg6, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.cons_val, zero_mul, add_zero]; field_simp [hg2]; ring
          have hl1 : eval (zOf x) (linLow ℓ 1) = x 5 := by
            rw [eval_linLow_g g hg0]; simp only [zOf, loIdx, hg4, hg5, hg6, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.cons_val, zero_mul, add_zero]; field_simp [hg2, hg3]; ring
          have hl2 : eval (zOf x) (linLow ℓ 2) = x 6 := by
            rw [eval_linLow_g g hg0]; simp only [zOf, loIdx, hg4, hg5, hg6, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.cons_val, zero_mul, add_zero]
            rw [show g 2 = -g 1 - g 3 by linear_combination hg123]
            field_simp [hg1, hg3]; ring
          funext i; fin_cases i <;> simp [upLin, upIdx, upperLow, zOf, hl0, hl1, hl2]
        have hd1 : pderiv 1 Q' = 0 := by
          refine pderiv_eq_zero_of_eval_eq_l fun x => ?_
          have h1 := congrArg (MvPolynomial.eval (zOf x)) (heq 0 2)
          have h2 := congrArg (MvPolynomial.eval (zOf (update x 1 0))) (heq 0 2)
          rw [eval_aeval_subst, eval_aeval_subst, hup0] at h1 h2
          have hr : (fun i => eval (zOf x) (upLin ℓ 2 i)) =
              (fun i => eval (zOf (update x 1 0)) (upLin ℓ 2 i)) := by
            funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zOf, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
          rw [h1, hr, ← h2]
        have hd2 : pderiv 2 Q' = 0 := by
          refine pderiv_eq_zero_of_eval_eq_l fun x => ?_
          have h1 := congrArg (MvPolynomial.eval (zOf x)) (heq 0 1)
          have h2 := congrArg (MvPolynomial.eval (zOf (update x 2 0))) (heq 0 1)
          rw [eval_aeval_subst, eval_aeval_subst, hup0] at h1 h2
          have hr : (fun i => eval (zOf x) (upLin ℓ 1 i)) =
              (fun i => eval (zOf (update x 2 0)) (upLin ℓ 1 i)) := by
            funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zOf, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
          rw [h1, hr, ← h2]
        have hd3 : pderiv 3 Q' = 0 := by
          refine pderiv_eq_zero_of_eval_eq_l fun x => ?_
          have h1 := congrArg (MvPolynomial.eval (zOf x)) (heq 0 1)
          have h2 := congrArg (MvPolynomial.eval (zOf (update x 3 0))) (heq 0 1)
          rw [eval_aeval_subst, eval_aeval_subst, hup0] at h1 h2
          have hr : (fun i => eval (zOf x) (upLin ℓ 1 i)) =
              (fun i => eval (zOf (update x 3 0)) (upLin ℓ 1 i)) := by
            funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zOf, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
          rw [h1, hr, ← h2]
        exact ⟨notMem_vars_of_pderiv_eq_zero_l hd1, notMem_vars_of_pderiv_eq_zero_l hd2,
          notMem_vars_of_pderiv_eq_zero_l hd3⟩
      · -- Subcase A2b: `g 2 = 0`, `g 1 = -g 3 ≠ 0`: `upLin ℓ 1` is surjective!
        push Not at hg2
        have hg1' : g 1 = -g 3 := by linear_combination hg123 - hg2
        let zOf : (Fin 7 → K) → Fin 11 → K := fun x =>
          let z4 := x 0 - x 6 / g 1
          let z1 := z4 + x 5 / g 1
          let z3 := z1 - x 4 / g 1
          ![0, z1, x 0, z3, z4, x 1, 0, 0, x 2, x 3, 0]
        have hup1 : ∀ x : Fin 7 → K, (fun i => eval (zOf x) (upLin ℓ 1 i)) = x := fun x => by
          have hl0 : eval (zOf x) (linLow ℓ 0) = x 4 := by
            rw [eval_linLow_g g hg0]; simp only [zOf, loIdx, hg2, hg4, hg5, hg6, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.cons_val, zero_mul, add_zero]; rw [hg1']; field_simp [hg3]; ring
          have hl1 : eval (zOf x) (linLow ℓ 1) = x 5 := by
            rw [eval_linLow_g g hg0]; simp only [zOf, loIdx, hg2, hg4, hg5, hg6, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.cons_val, zero_mul, add_zero]; rw [hg1']; field_simp [hg3]; ring
          have hl3 : eval (zOf x) (linLow ℓ 3) = x 6 := by
            rw [eval_linLow_g g hg0]; simp only [zOf, loIdx, hg2, hg4, hg5, hg6, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.cons_val, zero_mul, add_zero]; rw [hg1']; field_simp [hg3]; ring
          funext i; fin_cases i <;> simp [upLin, upIdx, upperLow, zOf, hl0, hl1, hl3]
        have hd1 : pderiv 1 Q' = 0 := by
          refine pderiv_eq_zero_of_eval_eq_l fun x => ?_
          have h1 := congrArg (MvPolynomial.eval (zOf x)) (heq 1 2)
          have h2 := congrArg (MvPolynomial.eval (zOf (update x 1 0))) (heq 1 2)
          rw [eval_aeval_subst, eval_aeval_subst, hup1] at h1 h2
          have hr : (fun i => eval (zOf x) (upLin ℓ 2 i)) =
              (fun i => eval (zOf (update x 1 0)) (upLin ℓ 2 i)) := by
            funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zOf, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
          rw [h1, hr, ← h2]
        have hd2 : pderiv 2 Q' = 0 := by
          refine pderiv_eq_zero_of_eval_eq_l fun x => ?_
          have h1 := congrArg (MvPolynomial.eval (zOf x)) (heq 1 0)
          have h2 := congrArg (MvPolynomial.eval (zOf (update x 2 0))) (heq 1 0)
          rw [eval_aeval_subst, eval_aeval_subst, hup1] at h1 h2
          have hr : (fun i => eval (zOf x) (upLin ℓ 0 i)) =
              (fun i => eval (zOf (update x 2 0)) (upLin ℓ 0 i)) := by
            funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zOf, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
          rw [h1, hr, ← h2]
        have hd3 : pderiv 3 Q' = 0 := by
          refine pderiv_eq_zero_of_eval_eq_l fun x => ?_
          have h1 := congrArg (MvPolynomial.eval (zOf x)) (heq 1 0)
          have h2 := congrArg (MvPolynomial.eval (zOf (update x 3 0))) (heq 1 0)
          rw [eval_aeval_subst, eval_aeval_subst, hup1] at h1 h2
          have hr : (fun i => eval (zOf x) (upLin ℓ 0 i)) =
              (fun i => eval (zOf (update x 3 0)) (upLin ℓ 0 i)) := by
            funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zOf, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
          rw [h1, hr, ← h2]
        exact ⟨notMem_vars_of_pderiv_eq_zero_l hd1, notMem_vars_of_pderiv_eq_zero_l hd2,
          notMem_vars_of_pderiv_eq_zero_l hd3⟩
    · -- Subcase A2a: `g 1 = 0`, `g 2 = -g 3 ≠ 0`:
      -- `upLin ℓ 0` hits `X 6 = X 5 - X 4`, `upLin ℓ 2` hits `X 6 = X 5`, both free of `X 1, X 2, X 3`!
      push Not at hg1
      have hg2 : g 2 = -g 3 := by linear_combination hg123 - hg1
      have hg2ne : g 2 ≠ 0 := by rw [hg2]; exact neg_ne_zero.mpr hg3
      -- Hyperplane 1: `X 6 = X 5 - X 4` (from `upLin ℓ 0` vs `upLin ℓ 1` and `upLin ℓ 2`):
      let zA : (Fin 7 → K) → Fin 11 → K := fun x =>
        ![0, x 0, 0, -x 4 / g 2, -x 5 / g 2, x 1, x 2, x 3, 0, 0, 0]
      have hupA : ∀ x : Fin 7 → K,
          (fun i => eval (zA x) (upLin ℓ 0 i)) = update x 6 (x 5 - x 4) := fun x => by
        have hl0 : eval (zA x) (linLow ℓ 0) = x 4 := by
          rw [eval_linLow_g g hg0]; simp only [zA, loIdx, hg1, hg4, hg5, hg6, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.cons_val, zero_mul, add_zero, zero_add]; rw [hg2]; field_simp [hg3]; ring
        have hl1 : eval (zA x) (linLow ℓ 1) = x 5 := by
          rw [eval_linLow_g g hg0]; simp only [zA, loIdx, hg1, hg4, hg5, hg6, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.cons_val, zero_mul, add_zero, zero_add]; rw [hg2]; field_simp [hg3]; ring
        have hl2 : eval (zA x) (linLow ℓ 2) = x 5 - x 4 := by
          rw [eval_linLow_g g hg0]; simp only [zA, loIdx, hg1, hg4, hg5, hg6, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.cons_val, zero_mul, add_zero, zero_add]; rw [hg2]; field_simp [hg3]; ring
        funext i; fin_cases i <;> simp [upLin, upIdx, upperLow, zA, hl0, hl1, hl2, update]
      -- Hyperplane 2: `X 6 = X 5` (from `upLin ℓ 2` vs `upLin ℓ 0` and `upLin ℓ 3`):
      let zB : (Fin 7 → K) → Fin 11 → K := fun x =>
        ![0, 0, x 0 + x 4 / g 2, x 0, x 0 - x 5 / g 2, 0, x 1, 0, x 2, 0, x 3]
      have hupB : ∀ x : Fin 7 → K,
          (fun i => eval (zB x) (upLin ℓ 2 i)) = update x 6 (x 5) := fun x => by
        have hl0 : eval (zB x) (linLow ℓ 0) = x 4 := by
          rw [eval_linLow_g g hg0]; simp only [zB, loIdx, hg1, hg4, hg5, hg6, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.cons_val, zero_mul, add_zero, zero_add]; rw [hg2]; field_simp [hg3]; ring
        have hl2 : eval (zB x) (linLow ℓ 2) = x 5 := by
          rw [eval_linLow_g g hg0]; simp only [zB, loIdx, hg1, hg4, hg5, hg6, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.cons_val, zero_mul, add_zero, zero_add]; rw [hg2]; field_simp [hg3]; ring
        have hl3 : eval (zB x) (linLow ℓ 3) = x 5 := by
          rw [eval_linLow_g g hg0]; simp only [zB, loIdx, hg1, hg4, hg5, hg6, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.cons_val, zero_mul, add_zero, zero_add]; rw [hg2]; field_simp [hg3]; ring
        funext i; fin_cases i <;> simp [upLin, upIdx, upperLow, zB, hl0, hl2, hl3, update]
      -- Helper: if `eval (update x 6 (x 5 - x 4)) Q'` and `eval (update x 6 (x 5)) Q'` are both
      -- independent of coordinate `v ∈ {1, 2, 3}`, then `v ∉ Q'.vars`!
      have hkill : ∀ v : Fin 7, v ≠ 0 → v ≠ 4 → v ≠ 5 → v ≠ 6 →
          (∀ x : Fin 7 → K, eval (update x 6 (x 5 - x 4)) Q' =
            eval (update (update x v 0) 6 (x 5 - x 4)) Q') →
          (∀ x : Fin 7 → K, eval (update x 6 (x 5)) Q' =
            eval (update (update x v 0) 6 (x 5)) Q') →
          v ∉ Q'.vars := fun v hv0 hv4 hv5 hv6 hA hB => by
        apply notMem_vars_of_pderiv_eq_zero_l
        -- `pderiv v (pderiv 6 Q') = 0` from subtracting `hB` and `hA`!
        have hd6v : pderiv v (pderiv 6 Q') = 0 := by
          have hmul : (X 4 : MvPolynomial (Fin 7) K) * pderiv v (pderiv 6 Q') = 0 := by
            refine MvPolynomial.funext fun x => ?_
            simp only [map_mul, eval_X, map_zero]
            have h1 := hB x
            have h2 := hA x
            have hsub1 : eval (update x 6 (x 5)) Q' - eval (update x 6 (x 5 - x 4)) Q' =
                x 4 * eval (update x 6 0) (pderiv 6 Q') := by
              rw [ma_eval_sub_l (hma 6)]; ring
            have hsub2 : eval (update (update x v 0) 6 (x 5)) Q' -
                eval (update (update x v 0) 6 (x 5 - x 4)) Q' =
                x 4 * eval (update (update x v 0) 6 0) (pderiv 6 Q') := by
              rw [ma_eval_sub_l (hma 6)]; ring
            have heq6 : x 4 * (eval (update x 6 0) (pderiv 6 Q') -
                eval (update (update x v 0) 6 0) (pderiv 6 Q')) = 0 := by
              linear_combination -hsub1 + hsub2 + h1 - h2
            -- Use `x v` difference to get `x 4 * eval x (pderiv v (pderiv 6 Q')) = 0`:
            have hdiff := heq6
            -- Evaluate at `update x v 1` instead:
            have h1' := hB (update x v 1)
            have h2' := hA (update x v 1)
            have h5u : update x v 1 5 = x 5 := by simp [update, hv5.symm]
            have h4u : update x v 1 4 = x 4 := by simp [update, hv4.symm]
            rw [h5u, update_idem] at h1'
            rw [h5u, h4u, update_idem] at h2'
            have hsub1' : eval (update (update x v 1) 6 (x 5)) Q' -
                eval (update (update x v 1) 6 (x 5 - x 4)) Q' =
                x 4 * eval (update (update x v 1) 6 0) (pderiv 6 Q') := by
              rw [ma_eval_sub_l (hma 6)]; ring
            have heq6' : x 4 * (eval (update (update x v 1) 6 0) (pderiv 6 Q') -
                eval (update (update x v 0) 6 0) (pderiv 6 Q')) = 0 := by
              linear_combination -hsub1' + hsub2 + h1' - h2'
            have hsw1 : update (update x v 1) 6 0 = update (update x 6 0) v 1 :=
              update_comm hv6 1 0 x
            have hsw0 : update (update x v 0) 6 0 = update (update x 6 0) v 0 :=
              update_comm hv6 0 0 x
            rw [hsw1, hsw0, ma_eval_sub_l (degreeOf_pderiv_le_one_l (hma v)), sub_zero, one_mul] at heq6'
            have hnv_v : v ∉ (pderiv v (pderiv 6 Q')).vars :=
              notMem_vars_pderiv_of_degreeOf_le_one_l (degreeOf_pderiv_le_one_l (hma v))
            have hnv_6 : (6 : Fin 7) ∉ (pderiv v (pderiv 6 Q')).vars := by
              intro hm
              have hc := pderiv_comm_l 6 v (pderiv 6 Q')
              rw [pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one_l (hma 6)), map_zero] at hc
              exact notMem_vars_of_pderiv_eq_zero_l hc hm
            rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv_6 x 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv_v (update x 6 0) 0]
            exact heq6'
          exact (mul_eq_zero.mp hmul).resolve_left (X_ne_zero 4)
        -- Now `pderiv 6 (pderiv v Q') = 0`, so `pderiv v Q'` is free of `X 6`!
        -- From `hB`, `eval (update x 6 (x 5)) Q' = eval (update (update x v 0) 6 (x 5)) Q'`, so `pderiv v Q' = 0`!
        have hnv6_dv : (6 : Fin 7) ∉ (pderiv v Q').vars := by
          apply notMem_vars_of_pderiv_eq_zero_l
          rw [pderiv_comm_l 6 v Q']; exact hd6v
        refine MvPolynomial.funext fun x => ?_
        rw [map_zero]
        have h1 := hB (update x v 1)
        have h5u : update x v 1 5 = x 5 := by simp [update, hv5.symm]
        rw [h5u, update_idem] at h1
        have hsw1 : update (update x v 1) 6 (x 5) = update (update x 6 (x 5)) v 1 :=
          update_comm hv6 1 (x 5) x
        have hsw0 : update (update x v 0) 6 (x 5) = update (update x 6 (x 5)) v 0 :=
          update_comm hv6 0 (x 5) x
        have hsub : eval (update (update x 6 (x 5)) v 1) Q' -
            eval (update (update x 6 (x 5)) v 0) Q' = 0 := by
          rw [← hsw1, ← hsw0, h1, sub_self]
        rw [ma_eval_sub_l (hma v), sub_zero, one_mul] at hsub
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv6_dv x (x 5),
          ← O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one_l (hma v)) _ 0]
        exact hsub
      refine ⟨hkill 1 (by decide) (by decide) (by decide) (by decide) ?_ ?_,
        hkill 2 (by decide) (by decide) (by decide) (by decide) ?_ ?_,
        hkill 3 (by decide) (by decide) (by decide) (by decide) ?_ ?_⟩
      · intro x
        have h1 := congrArg (MvPolynomial.eval (zA x)) (heq 0 2)
        have h2 := congrArg (MvPolynomial.eval (zA (update x 1 0))) (heq 0 2)
        rw [eval_aeval_subst, eval_aeval_subst, hupA] at h1 h2
        have hr : (fun i => eval (zA x) (upLin ℓ 2 i)) =
            (fun i => eval (zA (update x 1 0)) (upLin ℓ 2 i)) := by
          funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zA, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
        have hu : update (update x 1 0) 6 (update x 1 0 5 - update x 1 0 4) =
            update (update x 1 0) 6 (x 5 - x 4) := by simp [update]
        rw [hu] at h2; rw [h1, hr, ← h2]
      · intro x
        have h1 := congrArg (MvPolynomial.eval (zB x)) (heq 2 3)
        have h2 := congrArg (MvPolynomial.eval (zB (update x 1 0))) (heq 2 3)
        rw [eval_aeval_subst, eval_aeval_subst, hupB] at h1 h2
        have hr : (fun i => eval (zB x) (upLin ℓ 3 i)) =
            (fun i => eval (zB (update x 1 0)) (upLin ℓ 3 i)) := by
          funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zB, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
        have hu : update (update x 1 0) 6 (update x 1 0 5) = update (update x 1 0) 6 (x 5) := by simp [update]
        rw [hu] at h2; rw [h1, hr, ← h2]
      · intro x
        have h1 := congrArg (MvPolynomial.eval (zA x)) (heq 0 1)
        have h2 := congrArg (MvPolynomial.eval (zA (update x 2 0))) (heq 0 1)
        rw [eval_aeval_subst, eval_aeval_subst, hupA] at h1 h2
        have hr : (fun i => eval (zA x) (upLin ℓ 1 i)) =
            (fun i => eval (zA (update x 2 0)) (upLin ℓ 1 i)) := by
          funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zA, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
        have hu : update (update x 2 0) 6 (update x 2 0 5 - update x 2 0 4) =
            update (update x 2 0) 6 (x 5 - x 4) := by simp [update]
        rw [hu] at h2; rw [h1, hr, ← h2]
      · intro x
        have h1 := congrArg (MvPolynomial.eval (zB x)) (heq 2 0)
        have h2 := congrArg (MvPolynomial.eval (zB (update x 2 0))) (heq 2 0)
        rw [eval_aeval_subst, eval_aeval_subst, hupB] at h1 h2
        have hr : (fun i => eval (zB x) (upLin ℓ 0 i)) =
            (fun i => eval (zB (update x 2 0)) (upLin ℓ 0 i)) := by
          funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zB, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
        have hu : update (update x 2 0) 6 (update x 2 0 5) = update (update x 2 0) 6 (x 5) := by simp [update]
        rw [hu] at h2; rw [h1, hr, ← h2]
      · intro x
        have h1 := congrArg (MvPolynomial.eval (zA x)) (heq 0 1)
        have h2 := congrArg (MvPolynomial.eval (zA (update x 3 0))) (heq 0 1)
        rw [eval_aeval_subst, eval_aeval_subst, hupA] at h1 h2
        have hr : (fun i => eval (zA x) (upLin ℓ 1 i)) =
            (fun i => eval (zA (update x 3 0)) (upLin ℓ 1 i)) := by
          funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zA, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
        have hu : update (update x 3 0) 6 (update x 3 0 5 - update x 3 0 4) =
            update (update x 3 0) 6 (x 5 - x 4) := by simp [update]
        rw [hu] at h2; rw [h1, hr, ← h2]
      · intro x
        have h1 := congrArg (MvPolynomial.eval (zB x)) (heq 2 0)
        have h2 := congrArg (MvPolynomial.eval (zB (update x 3 0))) (heq 2 0)
        rw [eval_aeval_subst, eval_aeval_subst, hupB] at h1 h2
        have hr : (fun i => eval (zB x) (upLin ℓ 0 i)) =
            (fun i => eval (zB (update x 3 0)) (upLin ℓ 0 i)) := by
          funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, zB, update, eval_linLow_g g hg0, loIdx, hg4, hg5, hg6]
        have hu : update (update x 3 0) 6 (update x 3 0 5) = update (update x 3 0) 6 (x 5) := by simp [update]
        rw [hu] at h2; rw [h1, hr, ← h2]
  exact prop931_only0456 hg0 hg123 hg3 hg4 hg5 hg6 hn2 hn7 hQ'hom hma h123.1 h123.2.1 h123.2.2 heq

/-! ## Branch B: `g 6 ≠ 0` -/

/-- Shared finish in Branch B whenever `P = pderiv 6 Q'` depends only on `(X 1, X 4, X 5)`
and `(B), (C)` express `pderiv 5 Q'` and `pderiv 4 Q'` in terms of `P`. -/
private theorem prop931_branchB_finish [CharZero K] {g : Fin 7 → K}
    (hg0 : g 0 = 0) (hg456 : g 4 + g 5 + g 6 = 0) (hg6 : g 6 ≠ 0)
    {n : ℕ} (hn2 : 2 ≤ n) {Q' : MvPolynomial (Fin 7) K}
    (hQ'hom : Q'.IsHomogeneous n) (hma : ∀ v : Fin 7, Q'.degreeOf v ≤ 1)
    (heq : ∀ i j : Fin 4,
      aeval (upLin (∑ v : Fin 7, C (g v) * X v) i) Q' =
      aeval (upLin (∑ v : Fin 7, C (g v) * X v) j) Q')
    (hP_0 : (0 : Fin 7) ∉ (pderiv 6 Q').vars)
    (hP_2 : (2 : Fin 7) ∉ (pderiv 6 Q').vars)
    (hP_3 : (3 : Fin 7) ∉ (pderiv 6 Q').vars)
    (hd5_eq : ∀ x : Fin 7 → K,
      eval x (pderiv 5 Q') = (g 5 / g 6) * eval ![0, x 2, 0, 0, x 4, x 6, 0] (pderiv 6 Q'))
    (hd4_eq : ∀ x : Fin 7 → K,
      eval x (pderiv 4 Q') = (g 4 / g 6) * eval ![0, x 3, 0, 0, x 5, x 6, 0] (pderiv 6 Q')) :
    Q' = 0 := by
  have : Infinite K := CharZero.infinite K
  set ℓ : MvPolynomial (Fin 7) K := ∑ v : Fin 7, C (g v) * X v
  set P : MvPolynomial (Fin 7) K := pderiv 6 Q'
  have hP_hom : P.IsHomogeneous (n - 1) := isHomogeneous_pderiv_l hQ'hom 6
  have hP_ma : ∀ v : Fin 7, P.degreeOf v ≤ 1 := fun v => degreeOf_pderiv_le_one_l (hma v)
  have hP_6 : (6 : Fin 7) ∉ P.vars := notMem_vars_pderiv_of_degreeOf_le_one_l (hma 6)
  -- `P` only depends on `X 1, X 4, X 5`:
  have hP_supp : ∀ m ∈ P.support, m 0 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 6 = 0 ∧
      m 1 ≤ 1 ∧ m 4 ≤ 1 ∧ m 5 ≤ 1 ∧ m 1 + m 4 + m 5 = n - 1 := fun m hm => by
    have hm0 : m 0 = 0 := by by_contra h; exact hP_0 ((mem_vars_iff_mem_support 0).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h⟩)
    have hm2 : m 2 = 0 := by by_contra h; exact hP_2 ((mem_vars_iff_mem_support 2).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h⟩)
    have hm3 : m 3 = 0 := by by_contra h; exact hP_3 ((mem_vars_iff_mem_support 3).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h⟩)
    have hm6 : m 6 = 0 := by by_contra h; exact hP_6 ((mem_vars_iff_mem_support 6).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h⟩)
    have hle1 := le_trans (le_degreeOf_of_mem_support 1 hm) (hP_ma 1)
    have hle4 := le_trans (le_degreeOf_of_mem_support 4 hm) (hP_ma 4)
    have hle5 := le_trans (le_degreeOf_of_mem_support 5 hm) (hP_ma 5)
    have hdeg := hP_hom (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
    simp only [Fin.sum_univ_seven, Pi.one_apply, smul_eq_mul, mul_one, hm0, hm2, hm3, hm6, zero_add, add_zero] at hdeg
    exact ⟨hm0, hm2, hm3, hm6, hle1, hle4, hle5, hdeg⟩
  have hP_only145 : ∀ x : Fin 7 → K, eval x P = eval ![0, x 1, 0, 0, x 4, x 5, 0] P := fun x => by
    rw [← O2ConjSInfra.eval_update_of_notMem_vars hP_0 x 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_2 _ 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_3 _ 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hP_6 _ 0]
    congr 2; funext i; fin_cases i <;> simp [update]
  -- Helper: from `P = 0` we immediately get `Q' = 0`!
  have hfinish : P = 0 → Q' = 0 := fun hP0 => by
    have hd4 : pderiv 4 Q' = 0 := MvPolynomial.funext fun x => by rw [map_zero, hd4_eq x, hP0, map_zero, mul_zero]
    have hd5 : pderiv 5 Q' = 0 := MvPolynomial.funext fun x => by rw [map_zero, hd5_eq x, hP0, map_zero, mul_zero]
    exact eq_zero_of_free_456_l hn2 hQ'hom hd4 hd5 hP0 heq
  -- Compatibility `pderiv 5 P = pderiv 6 (pderiv 5 Q')` and `pderiv 4 P = pderiv 6 (pderiv 4 Q')`:
  have hcompat5 : ∀ x : Fin 7 → K,
      eval x (pderiv 5 P) = (g 5 / g 6) * eval ![0, x 2, 0, 0, x 4, 0, 0] (pderiv 5 P) := fun x => by
    have h1 := ma_eval_sub_l (degreeOf_pderiv_le_one_l (v := 5) (hma 6)) x 1 0
    simp only [sub_zero, one_mul] at h1
    rw [hd5_eq, hd5_eq, pderiv_comm_l 6 5 Q'] at h1
    have h2 := ma_eval_sub_l (hP_ma 5) ![0, x 2, 0, 0, x 4, 0, 0] 1 0
    simp only [sub_zero, one_mul] at h2
    have hnv6 : (6 : Fin 7) ∉ (pderiv 5 P).vars := by
      intro hm; have := pderiv_comm_l 6 5 P
      rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
      exact notMem_vars_of_pderiv_eq_zero_l this hm
    have hnv5 : (5 : Fin 7) ∉ (pderiv 5 P).vars := notMem_vars_pderiv_of_degreeOf_le_one_l (hP_ma 5)
    have h2' : eval ![0, x 2, 0, 0, x 4, 1, 0] P - eval ![0, x 2, 0, 0, x 4, 0, 0] P =
        eval ![0, x 2, 0, 0, x 4, 0, 0] (pderiv 5 P) := by
      have hu1 : update (![0, x 2, 0, 0, x 4, 0, 0] : Fin 7 → K) 5 1 = ![0, x 2, 0, 0, x 4, 1, 0] := by
        funext i; fin_cases i <;> simp [update]
      have hu0 : update (![0, x 2, 0, 0, x 4, 0, 0] : Fin 7 → K) 5 0 = ![0, x 2, 0, 0, x 4, 0, 0] := by
        funext i; fin_cases i <;> simp [update]
      rw [hu1, hu0] at h2; exact h2
    have h1' : (g 5 / g 6) * (eval ![0, x 2, 0, 0, x 4, 1, 0] P - eval ![0, x 2, 0, 0, x 4, 0, 0] P) =
        eval (update x 6 0) (pderiv 5 P) := by
      simpa [update, mul_sub] using h1
    rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv6 x 0, ← h1', h2']
  have hcompat4 : ∀ x : Fin 7 → K,
      eval x (pderiv 4 P) = (g 4 / g 6) * eval ![0, x 3, 0, 0, x 5, 0, 0] (pderiv 5 P) := fun x => by
    have h1 := ma_eval_sub_l (degreeOf_pderiv_le_one_l (v := 4) (hma 6)) x 1 0
    simp only [sub_zero, one_mul] at h1
    rw [hd4_eq, hd4_eq, pderiv_comm_l 6 4 Q'] at h1
    have h2 := ma_eval_sub_l (hP_ma 5) ![0, x 3, 0, 0, x 5, 0, 0] 1 0
    simp only [sub_zero, one_mul] at h2
    have hnv6 : (6 : Fin 7) ∉ (pderiv 4 P).vars := by
      intro hm; have := pderiv_comm_l 6 4 P
      rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
      exact notMem_vars_of_pderiv_eq_zero_l this hm
    have h2' : eval ![0, x 3, 0, 0, x 5, 1, 0] P - eval ![0, x 3, 0, 0, x 5, 0, 0] P =
        eval ![0, x 3, 0, 0, x 5, 0, 0] (pderiv 5 P) := by
      have hu1 : update (![0, x 3, 0, 0, x 5, 0, 0] : Fin 7 → K) 5 1 = ![0, x 3, 0, 0, x 5, 1, 0] := by
        funext i; fin_cases i <;> simp [update]
      have hu0 : update (![0, x 3, 0, 0, x 5, 0, 0] : Fin 7 → K) 5 0 = ![0, x 3, 0, 0, x 5, 0, 0] := by
        funext i; fin_cases i <;> simp [update]
      rw [hu1, hu0] at h2; exact h2
    have h1' : (g 4 / g 6) * (eval ![0, x 3, 0, 0, x 5, 1, 0] P - eval ![0, x 3, 0, 0, x 5, 0, 0] P) =
        eval (update x 6 0) (pderiv 4 P) := by
      simpa [update, mul_sub] using h1
    rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv6 x 0, ← h1', h2']
  -- If `n ≥ 5`: `P = 0` immediately since `m 1 + m 4 + m 5 ≤ 3 < n - 1`!
  by_cases hn5 : 5 ≤ n
  · apply hfinish; ext m; rw [AddMonoidAlgebra.coeff_zero]; by_contra hne
    have h := hP_supp m (mem_support_iff.mpr hne); omega
  -- If `n = 4`: `P = C c * X 1 * X 4 * X 5`, so `pderiv 5 P = C c * X 1 * X 4` (depends on `X 1`!),
  -- contradicting `hcompat5` at `x 1 = 1, x 2 = 0, x 4 = 1`!
  by_cases hn4 : n = 4
  · subst hn4
    let m145 : Fin 7 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 4 1 + Finsupp.single 5 1
    let c := P.coeff m145
    have hP_eq : P = C c * X 1 * X 4 * X 5 := by
      ext m
      rw [mul_assoc, mul_assoc, coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.X, monomial_mul, monomial_mul, one_mul, one_mul, ← add_assoc, coeff_monomial]
      by_cases hm : m ∈ P.support
      · obtain ⟨hm0, hm2, hm3, hm6, hle1, hle4, hle5, hsum⟩ := hP_supp m hm
        have hmeq : m145 = m := by ext i; fin_cases i <;> simp [m145, hm0, hm2, hm3, hm6] <;> omega
        subst hmeq; simp [m145, c]
      · rw [notMem_support_iff.mp hm]
        by_cases h : m145 = m
        · subst h; simp [m145, c, notMem_support_iff.mp hm]
        · simp [m145, h]
    have hc := hcompat5 ![0, 1, 0, 0, 1, 0, 0]
    rw [hP_eq] at hc
    simp only [pderiv_mul, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 7) ≠ 5), pderiv_X_of_ne (by decide : (4 : Fin 7) ≠ 5),
      zero_mul, mul_zero, add_zero, zero_add, mul_one, map_mul, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val] at hc
    apply hfinish; rw [hP_eq, hc, map_zero, zero_mul, zero_mul, zero_mul]
  -- If `n = 3`: `P = c14 X1 X4 + c15 X1 X5 + c45 X4 X5`:
  by_cases hn3 : n = 3
  · subst hn3
    let m14 : Fin 7 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 4 1
    let m15 : Fin 7 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 5 1
    let m45 : Fin 7 →₀ ℕ := Finsupp.single 4 1 + Finsupp.single 5 1
    let c14 := P.coeff m14
    let c15 := P.coeff m15
    let c45 := P.coeff m45
    have hP_eq : P = C c14 * X 1 * X 4 + C c15 * X 1 * X 5 + C c45 * X 4 * X 5 := by
      ext m
      have hterm : ∀ (a b : Fin 7) (c : K),
          (C c * X a * X b : MvPolynomial (Fin 7) K).coeff m =
            if m = Finsupp.single a 1 + Finsupp.single b 1 then c else 0 := fun a b c => by
        rw [mul_assoc, coeff_C_mul, MvPolynomial.X, MvPolynomial.X, monomial_mul,
          one_mul, coeff_monomial]
        by_cases h : Finsupp.single a 1 + Finsupp.single b 1 = m
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [MvPolynomial.coeff_add, hterm 1 4 c14, hterm 1 5 c15, hterm 4 5 c45]
      by_cases hm : m ∈ P.support
      · obtain ⟨hm0, hm2, hm3, hm6, hle1, hle4, hle5, hsum⟩ := hP_supp m hm
        have hcases : m = m14 ∨ m = m15 ∨ m = m45 := by
          interval_cases hm1 : m 1 <;> interval_cases hm4 : m 4 <;> interval_cases hm5 : m 5 <;> try omega
          · right; right; ext i; fin_cases i <;> simp [m45, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
          · right; left; ext i; fin_cases i <;> simp [m15, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
          · left; ext i; fin_cases i <;> simp [m14, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
        rcases hcases with rfl | rfl | rfl
        · rw [if_pos (rfl : m14 = m14),
            if_neg (ne_of_eval_ne_l m14 m15 4 (by simp [m14, m15])),
            if_neg (ne_of_eval_ne_l m14 m45 1 (by simp [m14, m45]))]
          simp [c14]
        · rw [if_neg (ne_of_eval_ne_l m15 m14 5 (by simp [m14, m15])),
            if_pos (rfl : m15 = m15),
            if_neg (ne_of_eval_ne_l m15 m45 1 (by simp [m15, m45]))]
          simp [c15]
        · rw [if_neg (ne_of_eval_ne_l m45 m14 1 (by simp [m14, m45])),
            if_neg (ne_of_eval_ne_l m45 m15 1 (by simp [m15, m45])),
            if_pos (rfl : m45 = m45)]
          simp [c45]
      · rw [notMem_support_iff.mp hm]
        have hz : ∀ d : Fin 7 →₀ ℕ, (if m = d then P.coeff d else 0) = 0 := fun d => by
          by_cases h : m = d
          · subst h; simp [notMem_support_iff.mp hm]
          · simp [h]
        simp [c14, c15, c45, m14, m15, m45, hz]
    have hd5P : pderiv 5 P = C c15 * X 1 + C c45 * X 4 := by
      rw [hP_eq]; simp [pderiv_mul, pderiv_X_of_ne]
    have hd4P : pderiv 4 P = C c14 * X 1 + C c45 * X 5 := by
      rw [hP_eq]; simp [pderiv_mul, pderiv_X_of_ne, mul_comm]
    have hc15 : c15 = 0 := by
      have h := hcompat5 ![0, 1, 0, 0, 0, 0, 0]; rw [hd5P] at h; simpa using h
    have hc14 : c14 = 0 := by
      have h := hcompat4 ![0, 1, 0, 0, 0, 0, 0]; rw [hd4P, hd5P] at h; simpa using h
    have hc45_5 : c45 = (g 5 / g 6) * c45 := by
      have h := hcompat5 ![0, 0, 0, 0, 1, 0, 0]; rw [hd5P] at h; simpa using h
    have hc45_4 : c45 = (g 4 / g 6) * c45 := by
      have h := hcompat4 ![0, 0, 0, 0, 0, 1, 0]; rw [hd4P, hd5P] at h; simpa using h
    have hc45 : c45 = 0 := by
      by_contra hne
      have h5 : g 5 = g 6 := by
        have : (1 - g 5 / g 6) * c45 = 0 := by linear_combination hc45_5
        have h1 := (mul_eq_zero.mp this).resolve_right hne
        field_simp [hg6] at h1; linear_combination -h1
      have h4 : g 4 = g 6 := by
        have : (1 - g 4 / g 6) * c45 = 0 := by linear_combination hc45_4
        have h1 := (mul_eq_zero.mp this).resolve_right hne
        field_simp [hg6] at h1; linear_combination -h1
      have h3g : (3 : K) * g 6 = 0 := by linear_combination hg456 - h4 - h5
      exact hg6 ((mul_eq_zero.mp h3g).resolve_left (by norm_num))
    apply hfinish; rw [hP_eq, hc14, hc15, hc45]; simp
  -- Remaining case: `n = 2`, so `P = c1 X1 + c4 X4 + c5 X5`!
  have hn2' : n = 2 := by omega
  subst hn2'
  let c1 := P.coeff (Finsupp.single 1 1)
  let c4 := P.coeff (Finsupp.single 4 1)
  let c5 := P.coeff (Finsupp.single 5 1)
  have hP_eq : P = C c1 * X 1 + C c4 * X 4 + C c5 * X 5 := by
    ext m
    simp only [MvPolynomial.coeff_add, coeff_C_mul, coeff_X]
    by_cases hm : m ∈ P.support
    · obtain ⟨hm0, hm2, hm3, hm6, hle1, hle4, hle5, hsum⟩ := hP_supp m hm
      have hcases : m = Finsupp.single 1 1 ∨ m = Finsupp.single 4 1 ∨ m = Finsupp.single 5 1 := by
        interval_cases hm1 : m 1 <;> interval_cases hm4 : m 4 <;> interval_cases hm5 : m 5 <;> try omega
        · right; right; ext i; fin_cases i <;> simp [hm0, hm1, hm2, hm3, hm4, hm5, hm6]
        · right; left; ext i; fin_cases i <;> simp [hm0, hm1, hm2, hm3, hm4, hm5, hm6]
        · left; ext i; fin_cases i <;> simp [hm0, hm1, hm2, hm3, hm4, hm5, hm6]
      rcases hcases with rfl | rfl | rfl
      · rw [if_pos rfl,
          if_neg (ne_of_eval_ne_l (Finsupp.single 4 1) (Finsupp.single 1 1) 4 (by simp)),
          if_neg (ne_of_eval_ne_l (Finsupp.single 5 1) (Finsupp.single 1 1) 5 (by simp))]
        simp [c1]
      · rw [if_neg (ne_of_eval_ne_l (Finsupp.single 1 1) (Finsupp.single 4 1) 1 (by simp)),
          if_pos rfl,
          if_neg (ne_of_eval_ne_l (Finsupp.single 5 1) (Finsupp.single 4 1) 5 (by simp))]
        simp [c4]
      · rw [if_neg (ne_of_eval_ne_l (Finsupp.single 1 1) (Finsupp.single 5 1) 1 (by simp)),
          if_neg (ne_of_eval_ne_l (Finsupp.single 4 1) (Finsupp.single 5 1) 4 (by simp)),
          if_pos rfl]
        simp [c5]
    · rw [notMem_support_iff.mp hm]
      have hz : ∀ k : Fin 7, P.coeff (Finsupp.single k 1) * (if Finsupp.single k 1 = m then 1 else 0) = 0 := fun k => by
        by_cases h : Finsupp.single k 1 = m
        · subst h; simp [notMem_support_iff.mp hm]
        · simp [h]
      simp [c1, c4, c5, hz]
  have hd5P : pderiv 5 P = C c5 := by rw [hP_eq]; simp [pderiv_X_of_ne]
  have hd4P : pderiv 4 P = C c4 := by rw [hP_eq]; simp [pderiv_X_of_ne]
  have hc5_eq : c5 = (g 5 / g 6) * c5 := by
    have h := hcompat5 0; rw [hd5P] at h; simpa using h
  have hc4_eq : c4 = (g 4 / g 6) * c5 := by
    have h := hcompat4 0; rw [hd4P, hd5P] at h; simpa using h
  -- Compatibility `pderiv 4 (pderiv 5 Q') = pderiv 5 (pderiv 4 Q')` gives `(g 5 / g 6) * c4 = (g 4 / g 6) * c4`:
  have hc4_5 : (g 5 / g 6) * c4 = (g 4 / g 6) * c4 := by
    have h1 := ma_eval_sub_l (degreeOf_pderiv_le_one_l (v := 5) (hma 4)) 0 1 0
    have h2 := ma_eval_sub_l (degreeOf_pderiv_le_one_l (v := 4) (hma 5)) 0 1 0
    simp only [sub_zero, one_mul] at h1 h2
    rw [hd5_eq, hd5_eq, hP_eq] at h1
    rw [hd4_eq, hd4_eq, hP_eq] at h2
    have hcomm : eval (update (0 : Fin 7 → K) 4 0) (pderiv 4 (pderiv 5 Q')) =
        eval (update (0 : Fin 7 → K) 5 0) (pderiv 5 (pderiv 4 Q')) := by
      rw [pderiv_comm_l 4 5 Q']; congr 2; funext i; fin_cases i <;> simp [update]
    rw [hcomm] at h1
    simp [update] at h1 h2
    linear_combination h1 - h2
  have hc5 : c5 = 0 := by
    by_contra hne
    have h5 : g 5 = g 6 := by
      have : (1 - g 5 / g 6) * c5 = 0 := by linear_combination hc5_eq
      have h1 := (mul_eq_zero.mp this).resolve_right hne
      field_simp [hg6] at h1; linear_combination -h1
    have h4 : g 4 = -2 * g 6 := by linear_combination hg456 - h5
    have hc4ne : c4 ≠ 0 := by
      rw [hc4_eq, h4]
      have : -2 * g 6 / g 6 = -2 := by field_simp [hg6]
      rw [this]; exact mul_ne_zero (by norm_num) hne
    have h45 : g 5 = g 4 := by
      have : ((g 5 - g 4) / g 6) * c4 = 0 := by
        have : (g 5 / g 6 - g 4 / g 6) * c4 = 0 := by linear_combination hc4_5
        rwa [← sub_div] at this
      have h1 := (mul_eq_zero.mp this).resolve_right hc4ne
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hg6)
    have h3g : (3 : K) * g 6 = 0 := by linear_combination h45 - h5 + h4
    exact hg6 ((mul_eq_zero.mp h3g).resolve_left (by norm_num))
  have hc4 : c4 = 0 := by rw [hc4_eq, hc5, mul_zero]
  -- Now `P = C c1 * X 1`, `pderiv 5 Q' = C (g 5 / g 6 * c1) * X 2`, `pderiv 4 Q' = C (g 4 / g 6 * c1) * X 3`!
  -- Let `Q₀ := Q' - C c1 * (X 1 * X 6 + C (g 5 / g 6) * X 2 * X 5 + C (g 4 / g 6) * X 3 * X 4)`:
  let Q₀ : MvPolynomial (Fin 7) K :=
    Q' - C c1 * (X 1 * X 6 + C (g 5 / g 6) * X 2 * X 5 + C (g 4 / g 6) * X 3 * X 4)
  have hQ₀_4 : (4 : Fin 7) ∉ Q₀.vars := by
    apply notMem_vars_of_pderiv_eq_zero_l
    refine MvPolynomial.funext fun x => ?_
    simp only [Q₀, map_sub, map_add, pderiv_mul, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 7) ≠ 4), pderiv_X_of_ne (by decide : (6 : Fin 7) ≠ 4),
      pderiv_X_of_ne (by decide : (2 : Fin 7) ≠ 4), pderiv_X_of_ne (by decide : (5 : Fin 7) ≠ 4),
      pderiv_X_of_ne (by decide : (3 : Fin 7) ≠ 4), mul_zero, zero_mul, add_zero, zero_add,
      mul_one, map_mul, eval_C, eval_X, map_zero]
    rw [hd4_eq x, hP_eq, hc4, hc5]; simp; ring
  have hQ₀_5 : (5 : Fin 7) ∉ Q₀.vars := by
    apply notMem_vars_of_pderiv_eq_zero_l
    refine MvPolynomial.funext fun x => ?_
    simp only [Q₀, map_sub, map_add, pderiv_mul, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 7) ≠ 5), pderiv_X_of_ne (by decide : (6 : Fin 7) ≠ 5),
      pderiv_X_of_ne (by decide : (2 : Fin 7) ≠ 5), pderiv_X_of_ne (by decide : (3 : Fin 7) ≠ 5),
      pderiv_X_of_ne (by decide : (4 : Fin 7) ≠ 5), mul_zero, zero_mul, add_zero, zero_add,
      mul_one, map_mul, eval_C, eval_X, map_zero]
    rw [hd5_eq x, hP_eq, hc4, hc5]; simp; ring
  have hQ₀_6 : (6 : Fin 7) ∉ Q₀.vars := by
    apply notMem_vars_of_pderiv_eq_zero_l
    refine MvPolynomial.funext fun x => ?_
    simp only [Q₀, map_sub, map_add, pderiv_mul, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 7) ≠ 6), pderiv_X_of_ne (by decide : (2 : Fin 7) ≠ 6),
      pderiv_X_of_ne (by decide : (5 : Fin 7) ≠ 6), pderiv_X_of_ne (by decide : (3 : Fin 7) ≠ 6),
      pderiv_X_of_ne (by decide : (4 : Fin 7) ≠ 6), mul_zero, zero_mul, add_zero, zero_add,
      mul_one, map_mul, eval_C, eval_X, map_zero]
    change eval x P - c1 * x 1 = 0
    rw [hP_eq, hc4, hc5]; simp
  have hQ'_ev : ∀ x : Fin 7 → K,
      eval x Q' = eval ![x 0, x 1, x 2, x 3, 0, 0, 0] Q₀ +
        c1 * (x 1 * x 6 + (g 5 / g 6) * x 2 * x 5 + (g 4 / g 6) * x 3 * x 4) := fun x => by
    have h1 : Q' = Q₀ + C c1 * (X 1 * X 6 + C (g 5 / g 6) * X 2 * X 5 + C (g 4 / g 6) * X 3 * X 4) := by
      simp [Q₀]
    conv_lhs => rw [h1]
    simp only [map_add, map_mul, eval_C, eval_X]
    congr 1
    rw [← O2ConjSInfra.eval_update_of_notMem_vars hQ₀_4 x 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hQ₀_5 _ 0,
      ← O2ConjSInfra.eval_update_of_notMem_vars hQ₀_6 _ 0]
    congr 2; funext i; fin_cases i <;> simp [update]
  -- Extract `c1 = 0` from two mixed differences: `(z5, z10)` on `up 0 = up 2`, and `(z7, z8)` on `up 0 = up 1`!
  -- 1) `z5 = a, z10 = d` (all other `z = 0`):
  --    On `up 0`: `Q₀(0, a, 0, 0) + c1 * a * (g 6 * d)` -> mixed diff is `c1 * g 6`.
  --    On `up 2`: `Q₀(0, 0, 0, d) + c1 * (g 4 / g 6) * d * (g 4 * a)` -> mixed diff is `c1 * g 4^2 / g 6`.
  let zA : K → K → Fin 11 → K := fun a d => ![0, 0, 0, 0, 0, a, 0, 0, 0, 0, d]
  have hA0 : ∀ a d, eval (zA a d) (aeval (upLin ℓ 0) Q') =
      eval ![0, a, 0, 0, 0, 0, 0] Q₀ + c1 * (a * (g 6 * d)) := fun a d => by
    rw [eval_aeval_subst, hQ'_ev]
    have hb0 : eval (zA a d) (linLow ℓ 0) = g 4 * a := by rw [eval_linLow_g g hg0]; simp [zA, loIdx]
    have hb1 : eval (zA a d) (linLow ℓ 1) = g 4 * a := by rw [eval_linLow_g g hg0]; simp [zA, loIdx]
    have hb2 : eval (zA a d) (linLow ℓ 2) = g 6 * d := by rw [eval_linLow_g g hg0]; simp [zA, loIdx]
    simp [upLin, upIdx, upperLow, zA, hb0, hb1, hb2]
  have hA2 : ∀ a d, eval (zA a d) (aeval (upLin ℓ 2) Q') =
      eval ![0, 0, 0, d, 0, 0, 0] Q₀ + c1 * ((g 4 / g 6) * d * (g 4 * a)) := fun a d => by
    rw [eval_aeval_subst, hQ'_ev]
    have hb0 : eval (zA a d) (linLow ℓ 0) = g 4 * a := by rw [eval_linLow_g g hg0]; simp [zA, loIdx]
    have hb2 : eval (zA a d) (linLow ℓ 2) = g 6 * d := by rw [eval_linLow_g g hg0]; simp [zA, loIdx]
    have hb3 : eval (zA a d) (linLow ℓ 3) = g 6 * d := by rw [eval_linLow_g g hg0]; simp [zA, loIdx]
    simp [upLin, upIdx, upperLow, zA, hb0, hb2, hb3]
  have hA11 := congrArg (MvPolynomial.eval (zA 1 1)) (heq 0 2)
  have hA10 := congrArg (MvPolynomial.eval (zA 1 0)) (heq 0 2)
  have hA01 := congrArg (MvPolynomial.eval (zA 0 1)) (heq 0 2)
  have hA00 := congrArg (MvPolynomial.eval (zA 0 0)) (heq 0 2)
  rw [hA0, hA2] at hA11 hA10 hA01 hA00
  have hrelA : c1 * (g 6 - g 4 ^ 2 / g 6) = 0 := by
    linear_combination hA11 - hA10 - hA01 + hA00
  -- 2) `z7 = a, z8 = d` (all other `z = 0`) on `up 0 = up 1`:
  --    On `up 0`: `Q₀(0, 0, 0, a) + c1 * (g 4 / g 6) * a * (g 6 * d)` -> mixed diff is `c1 * g 4`.
  --    On `up 1`: `Q₀(0, 0, d, 0) + c1 * (g 5 / g 6) * d * (g 5 * a)` -> mixed diff is `c1 * g 5^2 / g 6`.
  let zB : K → K → Fin 11 → K := fun a d => ![0, 0, 0, 0, 0, 0, 0, a, d, 0, 0]
  have hB0 : ∀ a d, eval (zB a d) (aeval (upLin ℓ 0) Q') =
      eval ![0, 0, 0, a, 0, 0, 0] Q₀ + c1 * ((g 4 / g 6) * a * (g 6 * d)) := fun a d => by
    rw [eval_aeval_subst, hQ'_ev]
    have hb0 : eval (zB a d) (linLow ℓ 0) = g 6 * d := by rw [eval_linLow_g g hg0]; simp [zB, loIdx]
    have hb1 : eval (zB a d) (linLow ℓ 1) = g 5 * a := by rw [eval_linLow_g g hg0]; simp [zB, loIdx]
    have hb2 : eval (zB a d) (linLow ℓ 2) = g 5 * a := by rw [eval_linLow_g g hg0]; simp [zB, loIdx]
    simp [upLin, upIdx, upperLow, zB, hb0, hb1, hb2]
  have hB1 : ∀ a d, eval (zB a d) (aeval (upLin ℓ 1) Q') =
      eval ![0, 0, d, 0, 0, 0, 0] Q₀ + c1 * ((g 5 / g 6) * d * (g 5 * a)) := fun a d => by
    rw [eval_aeval_subst, hQ'_ev]
    have hb0 : eval (zB a d) (linLow ℓ 0) = g 6 * d := by rw [eval_linLow_g g hg0]; simp [zB, loIdx]
    have hb1 : eval (zB a d) (linLow ℓ 1) = g 5 * a := by rw [eval_linLow_g g hg0]; simp [zB, loIdx]
    have hb3 : eval (zB a d) (linLow ℓ 3) = g 4 * d := by rw [eval_linLow_g g hg0]; simp [zB, loIdx]
    simp [upLin, upIdx, upperLow, zB, hb0, hb1, hb3]
  have hB11 := congrArg (MvPolynomial.eval (zB 1 1)) (heq 0 1)
  have hB10 := congrArg (MvPolynomial.eval (zB 1 0)) (heq 0 1)
  have hB01 := congrArg (MvPolynomial.eval (zB 0 1)) (heq 0 1)
  have hB00 := congrArg (MvPolynomial.eval (zB 0 0)) (heq 0 1)
  rw [hB0, hB1] at hB11 hB10 hB01 hB00
  have hrelB : c1 * (g 4 - g 5 ^ 2 / g 6) = 0 := by
    have h46 : g 4 / g 6 * 1 * (g 6 * 1) = g 4 := by field_simp [hg6]
    rw [h46] at hB11
    linear_combination hB11 - hB10 - hB01 + hB00
  have hc1 : c1 = 0 := by
    by_contra hne
    have hA' : g 6 ^ 2 = g 4 ^ 2 := by
      have h := (mul_eq_zero.mp hrelA).resolve_left hne
      field_simp [hg6] at h; linear_combination h
    have hB' : g 4 * g 6 = g 5 ^ 2 := by
      have h := (mul_eq_zero.mp hrelB).resolve_left hne
      field_simp [hg6] at h; linear_combination h
    have hsq : (g 6 - g 4) * (g 6 + g 4) = 0 := by linear_combination hA'
    rcases mul_eq_zero.mp hsq with h46 | h46
    · have hg4_eq : g 4 = g 6 := by linear_combination -h46
      have hg5_eq : g 5 = -2 * g 6 := by linear_combination hg456 - hg4_eq
      have : 3 * g 6 ^ 2 = 0 := by rw [hg4_eq, hg5_eq] at hB'; linear_combination -hB'
      exact hg6 (pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left (by norm_num)))
    · have hg4_eq : g 4 = -g 6 := by linear_combination h46
      have hg5_eq : g 5 = 0 := by linear_combination hg456 - h46
      have : g 6 ^ 2 = 0 := by rw [hg4_eq, hg5_eq] at hB'; linear_combination -hB'
      exact hg6 (pow_eq_zero_iff (by norm_num) |>.mp this)
  apply hfinish; rw [hP_eq, hc1, hc4, hc5]; simp

set_option maxHeartbeats 1200000 in
/-- Branch B with `g 6 ≠ 0` and `(g 3 ≠ 0 ∨ g 4 ≠ 0 ∧ g 5 ≠ g 6 ∨ g 4 = 0)`. -/
private theorem prop931_branchB_core [CharZero K] {g : Fin 7 → K}
    (hg0 : g 0 = 0) (hg123 : g 1 + g 2 + g 3 = 0) (hg456 : g 4 + g 5 + g 6 = 0) (hg6 : g 6 ≠ 0)
    (havoid : g 3 ≠ 0 ∨ (g 4 ≠ 0 ∧ g 5 ≠ g 6) ∨ g 4 = 0)
    {n : ℕ} (hn2 : 2 ≤ n) {Q' : MvPolynomial (Fin 7) K}
    (hQ'hom : Q'.IsHomogeneous n) (hma : ∀ v : Fin 7, Q'.degreeOf v ≤ 1)
    (heq : ∀ i j : Fin 4,
      aeval (upLin (∑ v : Fin 7, C (g v) * X v) i) Q' =
      aeval (upLin (∑ v : Fin 7, C (g v) * X v) j) Q') :
    Q' = 0 := by
  have : Infinite K := CharZero.infinite K
  set ℓ : MvPolynomial (Fin 7) K := ∑ v : Fin 7, C (g v) * X v
  set P : MvPolynomial (Fin 7) K := pderiv 6 Q'
  have hP_ma : ∀ v : Fin 7, P.degreeOf v ≤ 1 := fun v => degreeOf_pderiv_le_one_l (hma v)
  have hP_6 : (6 : Fin 7) ∉ P.vars := notMem_vars_pderiv_of_degreeOf_le_one_l (hma 6)
  -- Surjective lift `zOf z2 z3 z4 x` for `upLin ℓ 0`:
  let z8 : K → K → (Fin 7 → K) → K := fun z2 z3 x =>
    (x 4 - g 1 * x 0 - g 2 * z2 - g 3 * z3 - g 4 * x 1 - g 5 * x 2) / g 6
  let z9 : K → K → (Fin 7 → K) → K := fun z2 z4 x =>
    (x 5 - g 1 * x 0 - g 2 * z2 - g 3 * z4 - g 4 * x 1 - g 5 * x 3) / g 6
  let z10 : K → K → (Fin 7 → K) → K := fun z3 z4 x =>
    (x 6 - g 1 * x 0 - g 2 * z3 - g 3 * z4 - g 4 * x 2 - g 5 * x 3) / g 6
  let zOf : K → K → K → (Fin 7 → K) → Fin 11 → K := fun z2 z3 z4 x =>
    ![0, x 0, z2, z3, z4, x 1, x 2, x 3, z8 z2 z3 x, z9 z2 z4 x, z10 z3 z4 x]
  have hl0 : ∀ z2 z3 z4 x, eval (zOf z2 z3 z4 x) (linLow ℓ 0) = x 4 := fun z2 z3 z4 x => by
    rw [eval_linLow_g g hg0]; simp only [zOf, z8, loIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
    field_simp [hg6]; ring
  have hl1 : ∀ z2 z3 z4 x, eval (zOf z2 z3 z4 x) (linLow ℓ 1) = x 5 := fun z2 z3 z4 x => by
    rw [eval_linLow_g g hg0]; simp only [zOf, z9, loIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
    field_simp [hg6]; ring
  have hl2 : ∀ z2 z3 z4 x, eval (zOf z2 z3 z4 x) (linLow ℓ 2) = x 6 := fun z2 z3 z4 x => by
    rw [eval_linLow_g g hg0]; simp only [zOf, z10, loIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
    field_simp [hg6]; ring
  have hup0 : ∀ z2 z3 z4 x, (fun i => eval (zOf z2 z3 z4 x) (upLin ℓ 0 i)) = x := fun z2 z3 z4 x => by
    funext i; fin_cases i <;> simp [upLin, upIdx, upperLow, zOf, hl0, hl1, hl2]
  -- Master Equation (A): `P(x) = P(z2, x 1, z8, z9, x 4, x 5, 0)` (varying `x 6` in `up 0 = up 1`):
  have hA : ∀ z2 z3 z4 (x : Fin 7 → K),
      eval (update x 6 0) P = eval ![z2, x 1, z8 z2 z3 x, z9 z2 z4 x, x 4, x 5, 0] P :=
    fun z2 z3 z4 x => by
      have h1 := congrArg (MvPolynomial.eval (zOf z2 z3 z4 (update x 6 1))) (heq 0 1)
      have h0 := congrArg (MvPolynomial.eval (zOf z2 z3 z4 (update x 6 0))) (heq 0 1)
      rw [eval_aeval_subst, eval_aeval_subst, hup0] at h1 h0
      have hsub : eval (update x 6 1) Q' - eval (update x 6 0) Q' =
          eval (fun i => eval (zOf z2 z3 z4 (update x 6 1)) (upLin ℓ 1 i)) Q' -
          eval (fun i => eval (zOf z2 z3 z4 (update x 6 0)) (upLin ℓ 1 i)) Q' := by rw [h1, h0]
      rw [ma_eval_sub_l (hma 6), sub_zero, one_mul] at hsub
      let y1 : Fin 7 → K := ![z2, x 1, z8 z2 z3 x, z9 z2 z4 x, x 4, x 5, 0]
      have h1_eq : (fun i => eval (zOf z2 z3 z4 (update x 6 1)) (upLin ℓ 1 i)) =
          update y1 6 (eval (zOf z2 z3 z4 (update x 6 1)) (linLow ℓ 3)) := by
        funext i; fin_cases i
        · simp [y1, upLin, upIdx, zOf, update]
        · simp [y1, upLin, upIdx, zOf, update]
        · simp [y1, upLin, upIdx, zOf, z8, update]
        · simp [y1, upLin, upIdx, zOf, z9, update]
        · change eval (zOf z2 z3 z4 (update x 6 1)) (linLow ℓ 0) = _
          rw [hl0]; simp [y1, update]
        · change eval (zOf z2 z3 z4 (update x 6 1)) (linLow ℓ 1) = _
          rw [hl1]; simp [y1, update]
        · simp [upLin, upperLow, update]
      have h0_eq : (fun i => eval (zOf z2 z3 z4 (update x 6 0)) (upLin ℓ 1 i)) =
          update y1 6 (eval (zOf z2 z3 z4 (update x 6 0)) (linLow ℓ 3)) := by
        funext i; fin_cases i
        · simp [y1, upLin, upIdx, zOf, update]
        · simp [y1, upLin, upIdx, zOf, update]
        · simp [y1, upLin, upIdx, zOf, z8, update]
        · simp [y1, upLin, upIdx, zOf, z9, update]
        · change eval (zOf z2 z3 z4 (update x 6 0)) (linLow ℓ 0) = _
          rw [hl0]; simp [y1, update]
        · change eval (zOf z2 z3 z4 (update x 6 0)) (linLow ℓ 1) = _
          rw [hl1]; simp [y1, update]
        · simp [upLin, upperLow, update]
      have hl3_diff : eval (zOf z2 z3 z4 (update x 6 1)) (linLow ℓ 3) -
          eval (zOf z2 z3 z4 (update x 6 0)) (linLow ℓ 3) = 1 := by
        rw [eval_linLow_g g hg0, eval_linLow_g g hg0]
        simp [zOf, z8, z9, z10, loIdx, update]
        field_simp [hg6]; ring
      rw [h1_eq, h0_eq, ma_eval_sub_l (hma 6), hl3_diff, one_mul] at hsub
      have hy1 : update y1 6 0 = y1 := by funext i; fin_cases i <;> simp [y1, update]
      rw [hy1] at hsub; exact hsub
  -- Master Equation (B): `(pderiv 5 Q')(x) = (g 5 / g 6) * P(z3, x 2, z8, z10, x 4, x 6, 0)` (varying `x 5` in `up 0 = up 2`):
  have hB : ∀ z2 z3 z4 (x : Fin 7 → K),
      eval x (pderiv 5 Q') =
        (g 5 / g 6) * eval ![z3, x 2, z8 z2 z3 x, z10 z3 z4 x, x 4, x 6, 0] P :=
    fun z2 z3 z4 x => by
      have h1 := congrArg (MvPolynomial.eval (zOf z2 z3 z4 (update x 5 1))) (heq 0 2)
      have h0 := congrArg (MvPolynomial.eval (zOf z2 z3 z4 (update x 5 0))) (heq 0 2)
      rw [eval_aeval_subst, eval_aeval_subst, hup0] at h1 h0
      have hsub : eval (update x 5 1) Q' - eval (update x 5 0) Q' =
          eval (fun i => eval (zOf z2 z3 z4 (update x 5 1)) (upLin ℓ 2 i)) Q' -
          eval (fun i => eval (zOf z2 z3 z4 (update x 5 0)) (upLin ℓ 2 i)) Q' := by rw [h1, h0]
      rw [ma_eval_sub_l (hma 5), sub_zero, one_mul] at hsub
      let y2 : Fin 7 → K := ![z3, x 2, z8 z2 z3 x, z10 z3 z4 x, x 4, x 6, 0]
      have h1_eq : (fun i => eval (zOf z2 z3 z4 (update x 5 1)) (upLin ℓ 2 i)) =
          update y2 6 (eval (zOf z2 z3 z4 (update x 5 1)) (linLow ℓ 3)) := by
        funext i; fin_cases i
        · simp [y2, upLin, upIdx, zOf, update]
        · simp [y2, upLin, upIdx, zOf, update]
        · simp [y2, upLin, upIdx, zOf, z8, update]
        · simp [y2, upLin, upIdx, zOf, z10, update]
        · change eval (zOf z2 z3 z4 (update x 5 1)) (linLow ℓ 0) = _
          rw [hl0]; simp [y2, update]
        · change eval (zOf z2 z3 z4 (update x 5 1)) (linLow ℓ 2) = _
          rw [hl2]; simp [y2, update]
        · simp [upLin, upperLow, update]
      have h0_eq : (fun i => eval (zOf z2 z3 z4 (update x 5 0)) (upLin ℓ 2 i)) =
          update y2 6 (eval (zOf z2 z3 z4 (update x 5 0)) (linLow ℓ 3)) := by
        funext i; fin_cases i
        · simp [y2, upLin, upIdx, zOf, update]
        · simp [y2, upLin, upIdx, zOf, update]
        · simp [y2, upLin, upIdx, zOf, z8, update]
        · simp [y2, upLin, upIdx, zOf, z10, update]
        · change eval (zOf z2 z3 z4 (update x 5 0)) (linLow ℓ 0) = _
          rw [hl0]; simp [y2, update]
        · change eval (zOf z2 z3 z4 (update x 5 0)) (linLow ℓ 2) = _
          rw [hl2]; simp [y2, update]
        · simp [upLin, upperLow, update]
      have hl3_diff : eval (zOf z2 z3 z4 (update x 5 1)) (linLow ℓ 3) -
          eval (zOf z2 z3 z4 (update x 5 0)) (linLow ℓ 3) = g 5 / g 6 := by
        rw [eval_linLow_g g hg0, eval_linLow_g g hg0]
        simp [zOf, z8, z9, z10, loIdx, update]
        field_simp [hg6]; ring
      rw [h1_eq, h0_eq, ma_eval_sub_l (hma 6), hl3_diff] at hsub
      have hy2 : update y2 6 0 = y2 := by funext i; fin_cases i <;> simp [y2, update]
      rw [hy2] at hsub
      rw [← O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one_l (hma 5)) x 0]
      exact hsub
  -- Master Equation (C): `(pderiv 4 Q')(x) = (g 4 / g 6) * P(z4, x 3, z9, z10, x 5, x 6, 0)` (varying `x 4` in `up 0 = up 3`):
  have hC : ∀ z2 z3 z4 (x : Fin 7 → K),
      eval x (pderiv 4 Q') =
        (g 4 / g 6) * eval ![z4, x 3, z9 z2 z4 x, z10 z3 z4 x, x 5, x 6, 0] P :=
    fun z2 z3 z4 x => by
      have h1 := congrArg (MvPolynomial.eval (zOf z2 z3 z4 (update x 4 1))) (heq 0 3)
      have h0 := congrArg (MvPolynomial.eval (zOf z2 z3 z4 (update x 4 0))) (heq 0 3)
      rw [eval_aeval_subst, eval_aeval_subst, hup0] at h1 h0
      have hsub : eval (update x 4 1) Q' - eval (update x 4 0) Q' =
          eval (fun i => eval (zOf z2 z3 z4 (update x 4 1)) (upLin ℓ 3 i)) Q' -
          eval (fun i => eval (zOf z2 z3 z4 (update x 4 0)) (upLin ℓ 3 i)) Q' := by rw [h1, h0]
      rw [ma_eval_sub_l (hma 4), sub_zero, one_mul] at hsub
      let y3 : Fin 7 → K := ![z4, x 3, z9 z2 z4 x, z10 z3 z4 x, x 5, x 6, 0]
      have h1_eq : (fun i => eval (zOf z2 z3 z4 (update x 4 1)) (upLin ℓ 3 i)) =
          update y3 6 (eval (zOf z2 z3 z4 (update x 4 1)) (linLow ℓ 3)) := by
        funext i; fin_cases i
        · simp [y3, upLin, upIdx, zOf, update]
        · simp [y3, upLin, upIdx, zOf, update]
        · simp [y3, upLin, upIdx, zOf, z9, update]
        · simp [y3, upLin, upIdx, zOf, z10, update]
        · change eval (zOf z2 z3 z4 (update x 4 1)) (linLow ℓ 1) = _
          rw [hl1]; simp [y3, update]
        · change eval (zOf z2 z3 z4 (update x 4 1)) (linLow ℓ 2) = _
          rw [hl2]; simp [y3, update]
        · simp [upLin, upperLow, update]
      have h0_eq : (fun i => eval (zOf z2 z3 z4 (update x 4 0)) (upLin ℓ 3 i)) =
          update y3 6 (eval (zOf z2 z3 z4 (update x 4 0)) (linLow ℓ 3)) := by
        funext i; fin_cases i
        · simp [y3, upLin, upIdx, zOf, update]
        · simp [y3, upLin, upIdx, zOf, update]
        · simp [y3, upLin, upIdx, zOf, z9, update]
        · simp [y3, upLin, upIdx, zOf, z10, update]
        · change eval (zOf z2 z3 z4 (update x 4 0)) (linLow ℓ 1) = _
          rw [hl1]; simp [y3, update]
        · change eval (zOf z2 z3 z4 (update x 4 0)) (linLow ℓ 2) = _
          rw [hl2]; simp [y3, update]
        · simp [upLin, upperLow, update]
      have hl3_diff : eval (zOf z2 z3 z4 (update x 4 1)) (linLow ℓ 3) -
          eval (zOf z2 z3 z4 (update x 4 0)) (linLow ℓ 3) = g 4 / g 6 := by
        rw [eval_linLow_g g hg0, eval_linLow_g g hg0]
        simp [zOf, z8, z9, z10, loIdx, update]
        field_simp [hg6]; ring
      rw [h1_eq, h0_eq, ma_eval_sub_l (hma 6), hl3_diff] at hsub
      have hy3 : update y3 6 0 = y3 := by funext i; fin_cases i <;> simp [y3, update]
      rw [hy3] at hsub
      rw [← O2ConjSInfra.eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one_l (hma 4)) x 0]
      exact hsub
  -- Helper: once `0, 2, 3 ∉ P.vars`, `prop931_branchB_finish` closes everything!
  have hfrom023 : (0 : Fin 7) ∉ P.vars → (2 : Fin 7) ∉ P.vars → (3 : Fin 7) ∉ P.vars → Q' = 0 :=
    fun h0 h2 h3 => by
      have hdropP : ∀ w : Fin 7 → K, eval w P = eval ![0, w 1, 0, 0, w 4, w 5, 0] P := fun w => by
        rw [← O2ConjSInfra.eval_update_of_notMem_vars h0 w 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars h2 _ 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars h3 _ 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars hP_6 _ 0]
        congr 2; funext i; fin_cases i <;> simp [update]
      exact prop931_branchB_finish hg0 hg456 hg6 hn2 hQ'hom hma heq h0 h2 h3
        (fun x => by rw [hB 0 0 0 x, hdropP]; simp [P])
        (fun x => by rw [hC 0 0 0 x, hdropP]; simp [P])
  -- Dispatch on `havoid`:
  rcases havoid with hg3 | ⟨hg4, hg56⟩ | hg4
  · -- Subcase B1: `g 3 ≠ 0`: solve `z3, z4` so `z8 = 0, z9 = 0` and set `z2 = 0` in `hA`!
    have hP_free : ∀ x : Fin 7 → K, eval x P = eval ![0, x 1, 0, 0, x 4, x 5, 0] P := fun x => by
      let z3 := (x 4 - g 1 * x 0 - g 4 * x 1 - g 5 * x 2) / g 3
      let z4 := (x 5 - g 1 * x 0 - g 4 * x 1 - g 5 * x 3) / g 3
      have hz8 : z8 0 z3 x = 0 := by simp only [z8, z3]; field_simp [hg3, hg6]; ring
      have hz9 : z9 0 z4 x = 0 := by simp only [z9, z4]; field_simp [hg3, hg6]; ring
      rw [← O2ConjSInfra.eval_update_of_notMem_vars hP_6 x 0, hA 0 z3 z4 x, hz8, hz9]
    have hP0 : (0 : Fin 7) ∉ P.vars := notMem_vars_of_pderiv_eq_zero_l (pderiv_eq_zero_of_eval_eq_l fun x => by
      rw [hP_free x, hP_free (update x 0 0)]; simp [update])
    have hP2 : (2 : Fin 7) ∉ P.vars := notMem_vars_of_pderiv_eq_zero_l (pderiv_eq_zero_of_eval_eq_l fun x => by
      rw [hP_free x, hP_free (update x 2 0)]; simp [update])
    have hP3 : (3 : Fin 7) ∉ P.vars := notMem_vars_of_pderiv_eq_zero_l (pderiv_eq_zero_of_eval_eq_l fun x => by
      rw [hP_free x, hP_free (update x 3 0)]; simp [update])
    exact hfrom023 hP0 hP2 hP3
  · -- Subcase B2a: `g 4 ≠ 0 ∧ g 5 ≠ g 6` (and we may assume `g 3 = 0`, else B1 already works!):
    by_cases hg3 : g 3 ≠ 0
    · -- Same as B1:
      have hP_free : ∀ x : Fin 7 → K, eval x P = eval ![0, x 1, 0, 0, x 4, x 5, 0] P := fun x => by
        let z3 := (x 4 - g 1 * x 0 - g 4 * x 1 - g 5 * x 2) / g 3
        let z4 := (x 5 - g 1 * x 0 - g 4 * x 1 - g 5 * x 3) / g 3
        have hz8 : z8 0 z3 x = 0 := by simp only [z8, z3]; field_simp [hg3, hg6]; ring
        have hz9 : z9 0 z4 x = 0 := by simp only [z9, z4]; field_simp [hg3, hg6]; ring
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hP_6 x 0, hA 0 z3 z4 x, hz8, hz9]
      exact hfrom023
        (notMem_vars_of_pderiv_eq_zero_l (pderiv_eq_zero_of_eval_eq_l fun x => by
          rw [hP_free x, hP_free (update x 0 0)]; simp [update]))
        (notMem_vars_of_pderiv_eq_zero_l (pderiv_eq_zero_of_eval_eq_l fun x => by
          rw [hP_free x, hP_free (update x 2 0)]; simp [update]))
        (notMem_vars_of_pderiv_eq_zero_l (pderiv_eq_zero_of_eval_eq_l fun x => by
          rw [hP_free x, hP_free (update x 3 0)]; simp [update]))
    push Not at hg3
    -- Since `g 3 = 0` and `g 4 ≠ 0`, `z 4` appears ONLY in `upLin ℓ 3` (slot 0), and `upLin ℓ 3` is surjective!
    let wOf : (Fin 7 → K) → Fin 11 → K := fun x =>
      let z5 := (x 4 - g 5 * x 1 - g 6 * x 2) / g 4
      let z6 := (x 5 - g 5 * x 1 - g 6 * x 3) / g 4
      let z8' := (x 6 - g 5 * x 2 - g 6 * x 3) / g 4
      ![0, 0, 0, 0, x 0, z5, z6, x 1, z8', x 2, x 3]
    have hw3 : ∀ x : Fin 7 → K, (fun i => eval (wOf x) (upLin ℓ 3 i)) = x := fun x => by
      have h1 : eval (wOf x) (linLow ℓ 1) = x 4 := by
        rw [eval_linLow_g g hg0]; simp only [wOf, loIdx, hg3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, mul_zero, zero_mul,
          zero_add, add_zero]; field_simp [hg4]; ring
      have h2 : eval (wOf x) (linLow ℓ 2) = x 5 := by
        rw [eval_linLow_g g hg0]; simp only [wOf, loIdx, hg3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, mul_zero, zero_mul,
          zero_add, add_zero]; field_simp [hg4]; ring
      have h3 : eval (wOf x) (linLow ℓ 3) = x 6 := by
        rw [eval_linLow_g g hg0]; simp only [wOf, loIdx, hg3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val, mul_zero, zero_mul,
          zero_add, add_zero]; field_simp [hg4]; ring
      funext i; fin_cases i <;> simp [upLin, upIdx, upperLow, wOf, h1, h2, h3]
    have hd0Q' : pderiv 0 Q' = 0 := by
      refine pderiv_eq_zero_of_eval_eq_l fun x => ?_
      have h1 := congrArg (MvPolynomial.eval (wOf x)) (heq 3 0)
      have h2 := congrArg (MvPolynomial.eval (wOf (update x 0 0))) (heq 3 0)
      rw [eval_aeval_subst, eval_aeval_subst, hw3] at h1 h2
      have hr : (fun i => eval (wOf x) (upLin ℓ 0 i)) =
          (fun i => eval (wOf (update x 0 0)) (upLin ℓ 0 i)) := by
        funext i; fin_cases i <;> simp [ℓ, upLin, upIdx, upperLow, wOf, update, eval_linLow_g g hg0, loIdx, hg3]
      rw [h1, hr, ← h2]
    have hP0 : (0 : Fin 7) ∉ P.vars := by
      apply notMem_vars_of_pderiv_eq_zero_l; rw [pderiv_comm_l 0 6 Q', hd0Q', map_zero]
    -- Now in `hA` with `z2 = z3 = z4 = 0` and `x 0 = 0`, we have:
    -- `P(0, x1, x2, x3, x4, x5, 0) = P(0, x1, (x4 - g4 x1 - g5 x2)/g6, (x5 - g4 x1 - g5 x3)/g6, x4, x5, 0)`!
    -- Mixed difference in `(x 2, x 3)` gives `(1 - (g 5 / g 6)^2) * pderiv 2 (pderiv 3 P) = 0`:
    have hP23 : pderiv 2 (pderiv 3 P) = 0 := by
      refine MvPolynomial.funext fun x => ?_
      rw [map_zero]
      have hstep : ∀ a b : K,
          eval ![0, x 1, a, b, x 4, x 5, 0] P =
            eval ![0, x 1, (x 4 - g 4 * x 1 - g 5 * a) / g 6,
                   (x 5 - g 4 * x 1 - g 5 * b) / g 6, x 4, x 5, 0] P := fun a b => by
        have h := hA 0 0 0 ![0, x 1, a, b, x 4, x 5, 0]
        have hu : update (![0, x 1, a, b, x 4, x 5, 0] : Fin 7 → K) 6 0 = ![0, x 1, a, b, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        rw [hu] at h; simpa [z8, z9] using h
      -- Take `(1,1) - (1,0) - (0,1) + (0,0)`:
      have h11 := hstep 1 1; have h10 := hstep 1 0; have h01 := hstep 0 1; have h00 := hstep 0 0
      -- LHS mixed diff = `eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 2 (pderiv 3 P))`
      have hlhs : eval ![0, x 1, 1, 1, x 4, x 5, 0] P - eval ![0, x 1, 1, 0, x 4, x 5, 0] P -
          (eval ![0, x 1, 0, 1, x 4, x 5, 0] P - eval ![0, x 1, 0, 0, x 4, x 5, 0] P) =
          eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 2 (pderiv 3 P)) := by
        have h_1 := ma_eval_sub_l (hP_ma 3) ![0, x 1, 1, 0, x 4, x 5, 0] 1 0
        have h_0 := ma_eval_sub_l (hP_ma 3) ![0, x 1, 0, 0, x 4, x 5, 0] 1 0
        have h_2 := ma_eval_sub_l (degreeOf_pderiv_le_one_l (v := 3) (hP_ma 2))
          ![0, x 1, 0, 0, x 4, x 5, 0] 1 0
        have hu11 : update (![0, x 1, 1, 0, x 4, x 5, 0] : Fin 7 → K) 3 1 = ![0, x 1, 1, 1, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu10 : update (![0, x 1, 1, 0, x 4, x 5, 0] : Fin 7 → K) 3 0 = ![0, x 1, 1, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu01 : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 3 1 = ![0, x 1, 0, 1, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu00 : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 3 0 = ![0, x 1, 0, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hv1 : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 2 1 = ![0, x 1, 1, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hv0 : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 2 0 = ![0, x 1, 0, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        rw [hu11, hu10, sub_zero, one_mul] at h_1
        rw [hu01, hu00, sub_zero, one_mul] at h_0
        rw [hv1, hv0, sub_zero, one_mul] at h_2
        rw [h_1, h_0, h_2]
      -- RHS mixed diff = `(g 5 / g 6)^2 * eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 2 (pderiv 3 P))`:
      let a0 := (x 4 - g 4 * x 1) / g 6
      let a1 := (x 4 - g 4 * x 1 - g 5 * 1) / g 6
      let b0 := (x 5 - g 4 * x 1) / g 6
      let b1 := (x 5 - g 4 * x 1 - g 5 * 1) / g 6
      have ha_diff : a1 - a0 = -(g 5 / g 6) := by simp only [a0, a1]; field_simp [hg6]; ring
      have hb_diff : b1 - b0 = -(g 5 / g 6) := by simp only [b0, b1]; field_simp [hg6]; ring
      have hrhs : eval ![0, x 1, a1, b1, x 4, x 5, 0] P - eval ![0, x 1, a1, b0, x 4, x 5, 0] P -
          (eval ![0, x 1, a0, b1, x 4, x 5, 0] P - eval ![0, x 1, a0, b0, x 4, x 5, 0] P) =
          (g 5 / g 6) ^ 2 * eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 2 (pderiv 3 P)) := by
        have h_1 := ma_eval_sub_l (hP_ma 3) ![0, x 1, a1, 0, x 4, x 5, 0] b1 b0
        have h_0 := ma_eval_sub_l (hP_ma 3) ![0, x 1, a0, 0, x 4, x 5, 0] b1 b0
        have h_2 := ma_eval_sub_l (degreeOf_pderiv_le_one_l (v := 3) (hP_ma 2))
          ![0, x 1, 0, 0, x 4, x 5, 0] a1 a0
        have hu11 : update (![0, x 1, a1, 0, x 4, x 5, 0] : Fin 7 → K) 3 b1 = ![0, x 1, a1, b1, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu10 : update (![0, x 1, a1, 0, x 4, x 5, 0] : Fin 7 → K) 3 b0 = ![0, x 1, a1, b0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu1z : update (![0, x 1, a1, 0, x 4, x 5, 0] : Fin 7 → K) 3 0 = ![0, x 1, a1, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu01 : update (![0, x 1, a0, 0, x 4, x 5, 0] : Fin 7 → K) 3 b1 = ![0, x 1, a0, b1, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu00 : update (![0, x 1, a0, 0, x 4, x 5, 0] : Fin 7 → K) 3 b0 = ![0, x 1, a0, b0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu0z : update (![0, x 1, a0, 0, x 4, x 5, 0] : Fin 7 → K) 3 0 = ![0, x 1, a0, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hv1 : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 2 a1 = ![0, x 1, a1, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hv0 : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 2 a0 = ![0, x 1, a0, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hvz : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 2 0 = ![0, x 1, 0, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        rw [hu11, hu10, hu1z, hb_diff] at h_1
        rw [hu01, hu00, hu0z, hb_diff] at h_0
        rw [hv1, hv0, hvz, ha_diff] at h_2
        rw [h_1, h_0, ← mul_sub, h_2]; ring
      have hfactor : (1 - (g 5 / g 6) ^ 2) * eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 2 (pderiv 3 P)) = 0 := by
        have h10' : eval ![0, x 1, 1, 0, x 4, x 5, 0] P = eval ![0, x 1, a1, b0, x 4, x 5, 0] P := by
          simpa [a1, b0] using h10
        have h01' : eval ![0, x 1, 0, 1, x 4, x 5, 0] P = eval ![0, x 1, a0, b1, x 4, x 5, 0] P := by
          simpa [a0, b1] using h01
        have h00' : eval ![0, x 1, 0, 0, x 4, x 5, 0] P = eval ![0, x 1, a0, b0, x 4, x 5, 0] P := by
          simpa [a0, b0] using h00
        have h11' : eval ![0, x 1, 1, 1, x 4, x 5, 0] P = eval ![0, x 1, a1, b1, x 4, x 5, 0] P := by
          simpa [a1, b1] using h11
        linear_combination hlhs.symm + (h11' - h10' - h01' + h00') + hrhs
      have hfnz : 1 - (g 5 / g 6) ^ 2 ≠ 0 := by
        intro h
        have hsq : (g 6 - g 5) * (g 6 + g 5) = 0 := by field_simp [hg6] at h; linear_combination h
        rcases mul_eq_zero.mp hsq with h56' | h56'
        · exact hg56 (by linear_combination -h56')
        · exact hg4 (by linear_combination hg456 - h56')
      have hp0 := (mul_eq_zero.mp hfactor).resolve_left hfnz
      have hnv0 : (0 : Fin 7) ∉ (pderiv 2 (pderiv 3 P)).vars := by
        intro hm; have := pderiv_comm_l 0 2 (pderiv 3 P)
        have h' := pderiv_comm_l 0 3 P
        rw [pderiv_eq_zero_of_notMem_vars hP0, map_zero] at h'
        rw [h', map_zero] at this
        exact notMem_vars_of_pderiv_eq_zero_l this hm
      have hnv2 : (2 : Fin 7) ∉ (pderiv 2 (pderiv 3 P)).vars :=
        notMem_vars_pderiv_of_degreeOf_le_one_l (degreeOf_pderiv_le_one_l (hP_ma 2))
      have hnv3 : (3 : Fin 7) ∉ (pderiv 2 (pderiv 3 P)).vars := by
        intro hm; have := pderiv_comm_l 3 2 (pderiv 3 P)
        rw [pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one_l (hP_ma 3)), map_zero] at this
        exact notMem_vars_of_pderiv_eq_zero_l this hm
      have hnv6 : (6 : Fin 7) ∉ (pderiv 2 (pderiv 3 P)).vars := by
        intro hm; have := pderiv_comm_l 6 2 (pderiv 3 P)
        have h' := pderiv_comm_l 6 3 P
        rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at h'
        rw [h', map_zero] at this
        exact notMem_vars_of_pderiv_eq_zero_l this hm
      rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 x 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
      have hvec : update (update (update (update x 0 0) 2 0) 3 0) 6 0 = ![0, x 1, 0, 0, x 4, x 5, 0] := by
        funext i; fin_cases i <;> simp [update]
      rw [hvec, hp0]
    -- Now `pderiv 2 P` is free of `X 3`, and `pderiv 3 P` is free of `X 2`!
    -- Comparing `x 2 = 1` vs `0` gives `(1 + g 5 / g 6) * pderiv 2 P = 0 ⇒ (-g 4 / g 6) * pderiv 2 P = 0`!
    have hP2 : (2 : Fin 7) ∉ P.vars := by
      apply notMem_vars_of_pderiv_eq_zero_l
      refine MvPolynomial.funext fun x => ?_
      rw [map_zero]
      have h1 := hA 0 0 0 ![0, x 1, 1, 0, x 4, x 5, 0]
      have h0 := hA 0 0 0 ![0, x 1, 0, 0, x 4, x 5, 0]
      have hu1 : update (![0, x 1, 1, 0, x 4, x 5, 0] : Fin 7 → K) 6 0 = ![0, x 1, 1, 0, x 4, x 5, 0] := by
        funext i; fin_cases i <;> simp [update]
      have hu0 : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 6 0 = ![0, x 1, 0, 0, x 4, x 5, 0] := by
        funext i; fin_cases i <;> simp [update]
      rw [hu1] at h1; rw [hu0] at h0
      simp only [z8, z9, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val] at h1 h0
      let a1 := (x 4 - g 1 * 0 - g 2 * 0 - g 3 * 0 - g 4 * x 1 - g 5 * 1) / g 6
      let a0 := (x 4 - g 1 * 0 - g 2 * 0 - g 3 * 0 - g 4 * x 1 - g 5 * 0) / g 6
      let b0 := (x 5 - g 1 * 0 - g 2 * 0 - g 3 * 0 - g 4 * x 1 - g 5 * 0) / g 6
      have hsub : eval ![0, x 1, 1, 0, x 4, x 5, 0] P - eval ![0, x 1, 0, 0, x 4, x 5, 0] P =
          eval ![0, x 1, a1, b0, x 4, x 5, 0] P - eval ![0, x 1, a0, b0, x 4, x 5, 0] P := by
        linear_combination h1 - h0
      have hl : eval ![0, x 1, 1, 0, x 4, x 5, 0] P - eval ![0, x 1, 0, 0, x 4, x 5, 0] P =
          eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 2 P) := by
        have h := ma_eval_sub_l (hP_ma 2) ![0, x 1, 0, 0, x 4, x 5, 0] 1 0
        have hu1' : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 2 1 = ![0, x 1, 1, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu0' : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 2 0 = ![0, x 1, 0, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        rw [hu1', hu0', sub_zero, one_mul] at h; exact h
      have hr : eval ![0, x 1, a1, b0, x 4, x 5, 0] P - eval ![0, x 1, a0, b0, x 4, x 5, 0] P =
          -(g 5 / g 6) * eval ![0, x 1, 0, b0, x 4, x 5, 0] (pderiv 2 P) := by
        have h := ma_eval_sub_l (hP_ma 2) ![0, x 1, 0, b0, x 4, x 5, 0] a1 a0
        have hd : a1 - a0 = -(g 5 / g 6) := by simp only [a1, a0]; field_simp [hg6]; ring
        have hua1 : update (![0, x 1, 0, b0, x 4, x 5, 0] : Fin 7 → K) 2 a1 = ![0, x 1, a1, b0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hua0 : update (![0, x 1, 0, b0, x 4, x 5, 0] : Fin 7 → K) 2 a0 = ![0, x 1, a0, b0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu0' : update (![0, x 1, 0, b0, x 4, x 5, 0] : Fin 7 → K) 2 0 = ![0, x 1, 0, b0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        rw [hd, hua1, hua0, hu0'] at h; exact h
      have hnv3 : (3 : Fin 7) ∉ (pderiv 2 P).vars := by
        apply notMem_vars_of_pderiv_eq_zero_l; rw [pderiv_comm_l 3 2 P]; exact hP23
      have hdrop3 : eval ![0, x 1, 0, b0, x 4, x 5, 0] (pderiv 2 P) =
          eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 2 P) := by
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0]
        congr 2; funext i; fin_cases i <;> simp [update]
      rw [hl, hr, hdrop3] at hsub
      have hfac : (-g 4 / g 6) * eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 2 P) = 0 := by
        have : (1 + g 5 / g 6) * eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 2 P) = 0 := by
          linear_combination hsub
        have hsum : 1 + g 5 / g 6 = -g 4 / g 6 := by
          field_simp [hg6]; linear_combination hg456
        rwa [hsum] at this
      have hp0 := (mul_eq_zero.mp hfac).resolve_left (div_ne_zero (neg_ne_zero.mpr hg4) hg6)
      have hnv0 : (0 : Fin 7) ∉ (pderiv 2 P).vars := by
        intro hm; have := pderiv_comm_l 0 2 P
        rw [pderiv_eq_zero_of_notMem_vars hP0, map_zero] at this
        exact notMem_vars_of_pderiv_eq_zero_l this hm
      have hnv2 : (2 : Fin 7) ∉ (pderiv 2 P).vars := notMem_vars_pderiv_of_degreeOf_le_one_l (hP_ma 2)
      have hnv6 : (6 : Fin 7) ∉ (pderiv 2 P).vars := by
        intro hm; have := pderiv_comm_l 6 2 P
        rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
        exact notMem_vars_of_pderiv_eq_zero_l this hm
      rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 x 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
      have hvec : update (update (update (update x 0 0) 2 0) 3 0) 6 0 = ![0, x 1, 0, 0, x 4, x 5, 0] := by
        funext i; fin_cases i <;> simp [update]
      rw [hvec, hp0]
    have hP3 : (3 : Fin 7) ∉ P.vars := by
      apply notMem_vars_of_pderiv_eq_zero_l
      refine MvPolynomial.funext fun x => ?_
      rw [map_zero]
      have h1 := hA 0 0 0 ![0, x 1, 0, 1, x 4, x 5, 0]
      have h0 := hA 0 0 0 ![0, x 1, 0, 0, x 4, x 5, 0]
      have hu1 : update (![0, x 1, 0, 1, x 4, x 5, 0] : Fin 7 → K) 6 0 = ![0, x 1, 0, 1, x 4, x 5, 0] := by
        funext i; fin_cases i <;> simp [update]
      have hu0 : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 6 0 = ![0, x 1, 0, 0, x 4, x 5, 0] := by
        funext i; fin_cases i <;> simp [update]
      rw [hu1] at h1; rw [hu0] at h0
      simp only [z8, z9, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val] at h1 h0
      let a0 := (x 4 - g 1 * 0 - g 2 * 0 - g 3 * 0 - g 4 * x 1 - g 5 * 0) / g 6
      let b1 := (x 5 - g 1 * 0 - g 2 * 0 - g 3 * 0 - g 4 * x 1 - g 5 * 1) / g 6
      let b0 := (x 5 - g 1 * 0 - g 2 * 0 - g 3 * 0 - g 4 * x 1 - g 5 * 0) / g 6
      have hsub : eval ![0, x 1, 0, 1, x 4, x 5, 0] P - eval ![0, x 1, 0, 0, x 4, x 5, 0] P =
          eval ![0, x 1, a0, b1, x 4, x 5, 0] P - eval ![0, x 1, a0, b0, x 4, x 5, 0] P := by
        linear_combination h1 - h0
      have hl : eval ![0, x 1, 0, 1, x 4, x 5, 0] P - eval ![0, x 1, 0, 0, x 4, x 5, 0] P =
          eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 3 P) := by
        have h := ma_eval_sub_l (hP_ma 3) ![0, x 1, 0, 0, x 4, x 5, 0] 1 0
        have hu1' : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 3 1 = ![0, x 1, 0, 1, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu0' : update (![0, x 1, 0, 0, x 4, x 5, 0] : Fin 7 → K) 3 0 = ![0, x 1, 0, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        rw [hu1', hu0', sub_zero, one_mul] at h; exact h
      have hr : eval ![0, x 1, a0, b1, x 4, x 5, 0] P - eval ![0, x 1, a0, b0, x 4, x 5, 0] P =
          -(g 5 / g 6) * eval ![0, x 1, a0, 0, x 4, x 5, 0] (pderiv 3 P) := by
        have h := ma_eval_sub_l (hP_ma 3) ![0, x 1, a0, 0, x 4, x 5, 0] b1 b0
        have hd : b1 - b0 = -(g 5 / g 6) := by simp only [b1, b0]; field_simp [hg6]; ring
        have hub1 : update (![0, x 1, a0, 0, x 4, x 5, 0] : Fin 7 → K) 3 b1 = ![0, x 1, a0, b1, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hub0 : update (![0, x 1, a0, 0, x 4, x 5, 0] : Fin 7 → K) 3 b0 = ![0, x 1, a0, b0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu0' : update (![0, x 1, a0, 0, x 4, x 5, 0] : Fin 7 → K) 3 0 = ![0, x 1, a0, 0, x 4, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        rw [hd, hub1, hub0, hu0'] at h; exact h
      have hnv2 : (2 : Fin 7) ∉ (pderiv 3 P).vars := notMem_vars_of_pderiv_eq_zero_l hP23
      have hdrop2 : eval ![0, x 1, a0, 0, x 4, x 5, 0] (pderiv 3 P) =
          eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 3 P) := by
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0]
        congr 2; funext i; fin_cases i <;> simp [update]
      rw [hl, hr, hdrop2] at hsub
      have hfac : (-g 4 / g 6) * eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 3 P) = 0 := by
        have : (1 + g 5 / g 6) * eval ![0, x 1, 0, 0, x 4, x 5, 0] (pderiv 3 P) = 0 := by
          linear_combination hsub
        have hsum : 1 + g 5 / g 6 = -g 4 / g 6 := by
          field_simp [hg6]; linear_combination hg456
        rwa [hsum] at this
      have hp0 := (mul_eq_zero.mp hfac).resolve_left (div_ne_zero (neg_ne_zero.mpr hg4) hg6)
      have hnv0 : (0 : Fin 7) ∉ (pderiv 3 P).vars := by
        intro hm; have := pderiv_comm_l 0 3 P
        rw [pderiv_eq_zero_of_notMem_vars hP0, map_zero] at this
        exact notMem_vars_of_pderiv_eq_zero_l this hm
      have hnv3 : (3 : Fin 7) ∉ (pderiv 3 P).vars := notMem_vars_pderiv_of_degreeOf_le_one_l (hP_ma 3)
      have hnv6 : (6 : Fin 7) ∉ (pderiv 3 P).vars := by
        intro hm; have := pderiv_comm_l 6 3 P
        rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
        exact notMem_vars_of_pderiv_eq_zero_l this hm
      rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 x 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
        ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
      have hvec : update (update (update (update x 0 0) 2 0) 3 0) 6 0 = ![0, x 1, 0, 0, x 4, x 5, 0] := by
        funext i; fin_cases i <;> simp [update]
      rw [hvec, hp0]
    exact hfrom023 hP0 hP2 hP3
  · -- Subcase B2b: `g 4 = 0` (so `g 5 = -g 6 ≠ 0`, and we may assume `g 3 = 0`, else B1!):
    by_cases hg3 : g 3 ≠ 0
    · have hP_free : ∀ x : Fin 7 → K, eval x P = eval ![0, x 1, 0, 0, x 4, x 5, 0] P := fun x => by
        let z3 := (x 4 - g 1 * x 0 - g 4 * x 1 - g 5 * x 2) / g 3
        let z4 := (x 5 - g 1 * x 0 - g 4 * x 1 - g 5 * x 3) / g 3
        have hz8 : z8 0 z3 x = 0 := by simp only [z8, z3]; field_simp [hg3, hg6]; ring
        have hz9 : z9 0 z4 x = 0 := by simp only [z9, z4]; field_simp [hg3, hg6]; ring
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hP_6 x 0, hA 0 z3 z4 x, hz8, hz9]
      exact hfrom023
        (notMem_vars_of_pderiv_eq_zero_l (pderiv_eq_zero_of_eval_eq_l fun x => by
          rw [hP_free x, hP_free (update x 0 0)]; simp [update]))
        (notMem_vars_of_pderiv_eq_zero_l (pderiv_eq_zero_of_eval_eq_l fun x => by
          rw [hP_free x, hP_free (update x 2 0)]; simp [update]))
        (notMem_vars_of_pderiv_eq_zero_l (pderiv_eq_zero_of_eval_eq_l fun x => by
          rw [hP_free x, hP_free (update x 3 0)]; simp [update]))
    push Not at hg3
    have hg5 : g 5 = -g 6 := by linear_combination hg456 - hg4
    have hg2 : g 2 = -g 1 := by linear_combination hg123 - hg3
    -- From `(C)`, `pderiv 4 Q' = 0` immediately!
    have hd4Q' : pderiv 4 Q' = 0 := MvPolynomial.funext fun x => by
      rw [map_zero, hC 0 0 0 x, hg4, zero_div, zero_mul]
    have hP4 : (4 : Fin 7) ∉ P.vars := by
      apply notMem_vars_of_pderiv_eq_zero_l; rw [pderiv_comm_l 4 6 Q', hd4Q', map_zero]
    -- From `(A)` with `z2 = 0, z3 = 0, z4 = 0`, `x 2` only appears in `z8` (slot 2 of RHS) and slot 2 of LHS,
    -- wait: `z8 = (x 4 - g 1 x 0 + g 6 x 2)/g 6` — set `x 4 = g 1 x 0 - g 6 x 2` so `z8 = 0`!
    -- Since `4 ∉ P.vars`, `P` is independent of `x 4`, so `z8 = 0` kills `2 ∉ P.vars`!
    have hP2 : (2 : Fin 7) ∉ P.vars := by
      apply notMem_vars_of_pderiv_eq_zero_l
      refine pderiv_eq_zero_of_eval_eq_l fun x => ?_
      have h1 := hA 0 0 0 (update x 4 (g 1 * x 0 + g 5 * x 2))
      have h2 := hA 0 0 0 (update (update x 2 0) 4 (g 1 * x 0))
      have hz8_1 : z8 0 0 (update x 4 (g 1 * x 0 + g 5 * x 2)) = 0 := by
        simp [z8, hg3, hg4, update]
      have hz8_2 : z8 0 0 (update (update x 2 0) 4 (g 1 * x 0)) = 0 := by
        simp [z8, hg3, hg4, update]
      have hz9_eq : z9 0 0 (update x 4 (g 1 * x 0 + g 5 * x 2)) =
          z9 0 0 (update (update x 2 0) 4 (g 1 * x 0)) := by
        simp [z9, update]
      rw [hz8_1] at h1; rw [hz8_2, ← hz9_eq] at h2
      have hdrop46 : ∀ y : Fin 7 → K, ∀ a b : K,
          eval (update (update y 4 a) 6 b) P = eval y P := fun y a b => by
        rw [O2ConjSInfra.eval_update_of_notMem_vars hP_6, O2ConjSInfra.eval_update_of_notMem_vars hP4]
      rw [hdrop46] at h1 h2
      have hr : eval ![0, update x 4 (g 1 * x 0 + g 5 * x 2) 1, 0,
          z9 0 0 (update x 4 (g 1 * x 0 + g 5 * x 2)), update x 4 (g 1 * x 0 + g 5 * x 2) 4,
          update x 4 (g 1 * x 0 + g 5 * x 2) 5, 0] P =
          eval ![0, update (update x 2 0) 4 (g 1 * x 0) 1, 0,
          z9 0 0 (update x 4 (g 1 * x 0 + g 5 * x 2)), update (update x 2 0) 4 (g 1 * x 0) 4,
          update (update x 2 0) 4 (g 1 * x 0) 5, 0] P := by
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hP4 _ 0]
        symm; rw [← O2ConjSInfra.eval_update_of_notMem_vars hP4 _ 0]
        congr 2; funext i; fin_cases i <;> simp [update]
      rw [h1, hr, ← h2]
    -- Now `P` is free of `2, 4, 6`, and `hA` gives for all `z2, x`:
    -- `P(x0, x1, 0, x3, 0, x5, 0) = P(z2, x1, 0, x3 + (x5 - g1*(x0 - z2))/g6, 0, x5, 0)`!
    have hA_red : ∀ (z2 : K) (x : Fin 7 → K),
        eval x P = eval ![z2, x 1, 0, x 3 + (x 5 - g 1 * (x 0 - z2)) / g 6, 0, x 5, 0] P :=
      fun z2 x => by
        have h := hA z2 0 0 x
        have hz9 : z9 z2 0 x = x 3 + (x 5 - g 1 * (x 0 - z2)) / g 6 := by
          simp only [z9, hg2, hg3, hg4, hg5]; field_simp [hg6]; ring
        rw [hz9] at h
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hP_6 x 0, h,
          ← O2ConjSInfra.eval_update_of_notMem_vars hP2 _ 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars hP4 _ 0]
        congr 2; funext i; fin_cases i <;> simp [update]
    by_cases hg1 : g 1 = 0
    · -- `g 1 = 0`: `z2` only appears in slot 0 of RHS (`0 ∉ P.vars`), and shift `x 5 / g 6` kills `3 ∉ P.vars`!
      have hP0 : (0 : Fin 7) ∉ P.vars := by
        apply notMem_vars_of_pderiv_eq_zero_l
        refine pderiv_eq_zero_of_eval_eq_l fun x => ?_
        rw [hA_red 0 x, hA_red 0 (update x 0 0)]
        simp [hg1, update]
      have hP3 : (3 : Fin 7) ∉ P.vars := by
        apply notMem_vars_of_pderiv_eq_zero_l
        have hmul : (X 5 : MvPolynomial (Fin 7) K) * pderiv 3 P = 0 := by
          refine MvPolynomial.funext fun x => ?_
          simp only [map_mul, eval_X, map_zero]
          have h := hA_red 0 x
          simp only [hg1, zero_mul, sub_zero] at h
          have hl : eval x P = eval (update ![0, x 1, 0, 0, 0, x 5, 0] 3 (x 3)) P := by
            rw [← O2ConjSInfra.eval_update_of_notMem_vars hP0 x 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hP2 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hP4 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hP_6 _ 0]
            congr 2; funext i; fin_cases i <;> simp [update]
          have hr : eval ![0, x 1, 0, x 3 + x 5 / g 6, 0, x 5, 0] P =
              eval (update ![0, x 1, 0, 0, 0, x 5, 0] 3 (x 3 + x 5 / g 6)) P := by
            congr 2; funext i; fin_cases i <;> simp [update]
          have hsub : eval (update ![0, x 1, 0, 0, 0, x 5, 0] 3 (x 3 + x 5 / g 6)) P -
              eval (update ![0, x 1, 0, 0, 0, x 5, 0] 3 (x 3)) P = 0 := by
            rw [← hr, ← hl, ← h, sub_self]
          rw [ma_eval_sub_l (hP_ma 3)] at hsub
          have hdiff : x 3 + x 5 / g 6 - x 3 = x 5 / g 6 := by ring
          rw [hdiff] at hsub
          have hnv0 : (0 : Fin 7) ∉ (pderiv 3 P).vars := by
            intro hm; have := pderiv_comm_l 0 3 P; rw [pderiv_eq_zero_of_notMem_vars hP0, map_zero] at this
            exact notMem_vars_of_pderiv_eq_zero_l this hm
          have hnv2 : (2 : Fin 7) ∉ (pderiv 3 P).vars := by
            intro hm; have := pderiv_comm_l 2 3 P; rw [pderiv_eq_zero_of_notMem_vars hP2, map_zero] at this
            exact notMem_vars_of_pderiv_eq_zero_l this hm
          have hnv3 : (3 : Fin 7) ∉ (pderiv 3 P).vars := notMem_vars_pderiv_of_degreeOf_le_one_l (hP_ma 3)
          have hnv4 : (4 : Fin 7) ∉ (pderiv 3 P).vars := by
            intro hm; have := pderiv_comm_l 4 3 P; rw [pderiv_eq_zero_of_notMem_vars hP4, map_zero] at this
            exact notMem_vars_of_pderiv_eq_zero_l this hm
          have hnv6 : (6 : Fin 7) ∉ (pderiv 3 P).vars := by
            intro hm; have := pderiv_comm_l 6 3 P; rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
            exact notMem_vars_of_pderiv_eq_zero_l this hm
          have hdrop : eval (update ![0, x 1, 0, 0, 0, x 5, 0] 3 0) (pderiv 3 P) = eval x (pderiv 3 P) := by
            symm
            rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 x 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv4 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
            congr 2; funext i; fin_cases i <;> simp [update]
          rw [hdrop] at hsub
          have : x 5 * eval x (pderiv 3 P) = 0 := by
            have h1 := congrArg (· * g 6) hsub
            field_simp [hg6] at h1; simpa using h1
          exact this
        exact (mul_eq_zero.mp hmul).resolve_left (X_ne_zero 5)
      exact hfrom023 hP0 hP2 hP3
    · -- `g 1 ≠ 0` (and `g 3 = 0, g 4 = 0, g 5 = -g 6, g 2 = -g 1`):
      -- From `hA_red`, varying `z2` on RHS (`z2 = 2, 1, 0`) kills `pderiv 0 (pderiv 3 P) = 0`
      -- and gives `pderiv 0 P + (g 1 / g 6) * pderiv 3 P = 0`!
      have hP03 : pderiv 0 (pderiv 3 P) = 0 := by
        refine MvPolynomial.funext fun x => ?_
        rw [map_zero]
        -- Let `f t = eval ![t, x 1, 0, x 3 + (x 5 - g 1 * (x 0 - t)) / g 6, 0, x 5, 0] P`.
        -- `f t` is constant in `t` (equal to `eval x P`), and quadratic in `t` with `t^2` coeff `(g 1 / g 6) * pderiv 0 (pderiv 3 P)`!
        let c0 := x 3 + (x 5 - g 1 * x 0) / g 6
        let r := g 1 / g 6
        have hf : ∀ t : K, eval ![t, x 1, 0, c0 + r * t, 0, x 5, 0] P = eval x P := fun t => by
          have h := (hA_red t x).symm
          have harg : x 3 + (x 5 - g 1 * (x 0 - t)) / g 6 = c0 + r * t := by
            simp only [c0, r]; field_simp [hg6]; ring
          rwa [harg] at h
        -- Second difference `f 2 - 2 * f 1 + f 0 = 0`:
        have hd2 : eval ![2, x 1, 0, c0 + r * 2, 0, x 5, 0] P -
            2 * eval ![1, x 1, 0, c0 + r * 1, 0, x 5, 0] P +
            eval ![0, x 1, 0, c0 + r * 0, 0, x 5, 0] P = 0 := by
          rw [hf 2, hf 1, hf 0]; ring
        -- Expand `P` multiaffinely in `X 0` and `X 3`:
        have hexp : ∀ t : K, eval ![t, x 1, 0, c0 + r * t, 0, x 5, 0] P =
            eval ![0, x 1, 0, 0, 0, x 5, 0] P +
            t * eval ![0, x 1, 0, 0, 0, x 5, 0] (pderiv 0 P) +
            (c0 + r * t) * eval ![0, x 1, 0, 0, 0, x 5, 0] (pderiv 3 P) +
            t * (c0 + r * t) * eval ![0, x 1, 0, 0, 0, x 5, 0] (pderiv 0 (pderiv 3 P)) := fun t => by
          have h1 := ma_eval_sub_l (hP_ma 3) ![t, x 1, 0, 0, 0, x 5, 0] (c0 + r * t) 0
          have h2 := ma_eval_sub_l (hP_ma 0) ![0, x 1, 0, 0, 0, x 5, 0] t 0
          have h3 := ma_eval_sub_l (degreeOf_pderiv_le_one_l (v := 3) (hP_ma 0))
            ![0, x 1, 0, 0, 0, x 5, 0] t 0
          have hu1 : update (![t, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 3 (c0 + r * t) =
              ![t, x 1, 0, c0 + r * t, 0, x 5, 0] := by funext i; fin_cases i <;> simp [update]
          have hu1z : update (![t, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 3 0 =
              ![t, x 1, 0, 0, 0, x 5, 0] := by funext i; fin_cases i <;> simp [update]
          have hu2 : update (![0, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 0 t =
              ![t, x 1, 0, 0, 0, x 5, 0] := by funext i; fin_cases i <;> simp [update]
          have hu2z : update (![0, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 0 0 =
              ![0, x 1, 0, 0, 0, x 5, 0] := by funext i; fin_cases i <;> simp [update]
          rw [hu1, hu1z, sub_zero] at h1
          rw [hu2, hu2z, sub_zero] at h2 h3
          linear_combination h1 + h2 + (c0 + r * t) * h3
        rw [hexp 2, hexp 1, hexp 0] at hd2
        have h2r : (2 * r) * eval ![0, x 1, 0, 0, 0, x 5, 0] (pderiv 0 (pderiv 3 P)) = 0 := by
          linear_combination hd2
        have hp0 := (mul_eq_zero.mp h2r).resolve_left (mul_ne_zero (by norm_num) (div_ne_zero hg1 hg6))
        have hnv0 : (0 : Fin 7) ∉ (pderiv 0 (pderiv 3 P)).vars :=
          notMem_vars_pderiv_of_degreeOf_le_one_l (degreeOf_pderiv_le_one_l (hP_ma 0))
        have hnv2 : (2 : Fin 7) ∉ (pderiv 0 (pderiv 3 P)).vars := by
          intro hm; have := pderiv_comm_l 2 0 (pderiv 3 P)
          have h' := pderiv_comm_l 2 3 P; rw [pderiv_eq_zero_of_notMem_vars hP2, map_zero] at h'
          rw [h', map_zero] at this; exact notMem_vars_of_pderiv_eq_zero_l this hm
        have hnv3 : (3 : Fin 7) ∉ (pderiv 0 (pderiv 3 P)).vars := by
          intro hm; have := pderiv_comm_l 3 0 (pderiv 3 P)
          rw [pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one_l (hP_ma 3)), map_zero] at this
          exact notMem_vars_of_pderiv_eq_zero_l this hm
        have hnv4 : (4 : Fin 7) ∉ (pderiv 0 (pderiv 3 P)).vars := by
          intro hm; have := pderiv_comm_l 4 0 (pderiv 3 P)
          have h' := pderiv_comm_l 4 3 P; rw [pderiv_eq_zero_of_notMem_vars hP4, map_zero] at h'
          rw [h', map_zero] at this; exact notMem_vars_of_pderiv_eq_zero_l this hm
        have hnv6 : (6 : Fin 7) ∉ (pderiv 0 (pderiv 3 P)).vars := by
          intro hm; have := pderiv_comm_l 6 0 (pderiv 3 P)
          have h' := pderiv_comm_l 6 3 P; rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at h'
          rw [h', map_zero] at this; exact notMem_vars_of_pderiv_eq_zero_l this hm
        rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 x 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars hnv4 _ 0,
          ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
        have hvec : update (update (update (update (update x 0 0) 2 0) 3 0) 4 0) 6 0 =
            ![0, x 1, 0, 0, 0, x 5, 0] := by funext i; fin_cases i <;> simp [update]
        rw [hvec, hp0]
      -- From `f 1 - f 0 = 0`, `pderiv 0 P + (g 1 / g 6) * pderiv 3 P = 0`!
      have hP0_rel : ∀ x : Fin 7 → K,
          eval x (pderiv 0 P) + (g 1 / g 6) * eval x (pderiv 3 P) = 0 := fun x => by
        let c0 := x 3 + (x 5 - g 1 * x 0) / g 6
        let r := g 1 / g 6
        have hf : ∀ t : K, eval ![t, x 1, 0, c0 + r * t, 0, x 5, 0] P = eval x P := fun t => by
          have h := (hA_red t x).symm
          have harg : x 3 + (x 5 - g 1 * (x 0 - t)) / g 6 = c0 + r * t := by
            simp only [c0, r]; field_simp [hg6]; ring
          rwa [harg] at h
        have hd1 : eval ![1, x 1, 0, c0 + r * 1, 0, x 5, 0] P -
            eval ![0, x 1, 0, c0 + r * 0, 0, x 5, 0] P = 0 := by rw [hf 1, hf 0, sub_self]
        have hexp : ∀ t : K, eval ![t, x 1, 0, c0 + r * t, 0, x 5, 0] P =
            eval ![0, x 1, 0, 0, 0, x 5, 0] P +
            t * eval ![0, x 1, 0, 0, 0, x 5, 0] (pderiv 0 P) +
            (c0 + r * t) * eval ![0, x 1, 0, 0, 0, x 5, 0] (pderiv 3 P) := fun t => by
          have h1 := ma_eval_sub_l (hP_ma 3) ![t, x 1, 0, 0, 0, x 5, 0] (c0 + r * t) 0
          have h2 := ma_eval_sub_l (hP_ma 0) ![0, x 1, 0, 0, 0, x 5, 0] t 0
          have h3 := ma_eval_sub_l (degreeOf_pderiv_le_one_l (v := 3) (hP_ma 0))
            ![0, x 1, 0, 0, 0, x 5, 0] t 0
          have hu1 : update (![t, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 3 (c0 + r * t) =
              ![t, x 1, 0, c0 + r * t, 0, x 5, 0] := by funext i; fin_cases i <;> simp [update]
          have hu1z : update (![t, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 3 0 =
              ![t, x 1, 0, 0, 0, x 5, 0] := by funext i; fin_cases i <;> simp [update]
          have hu2 : update (![0, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 0 t =
              ![t, x 1, 0, 0, 0, x 5, 0] := by funext i; fin_cases i <;> simp [update]
          have hu2z : update (![0, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 0 0 =
              ![0, x 1, 0, 0, 0, x 5, 0] := by funext i; fin_cases i <;> simp [update]
          rw [hu1, hu1z, sub_zero] at h1
          rw [hu2, hu2z, sub_zero] at h2 h3
          rw [hP03, map_zero, mul_zero] at h3
          linear_combination h1 + h2 + (c0 + r * t) * h3
        rw [hexp 1, hexp 0] at hd1
        have hdrop0 : eval x (pderiv 0 P) = eval ![0, x 1, 0, 0, 0, x 5, 0] (pderiv 0 P) := by
          have hnv0 := notMem_vars_pderiv_of_degreeOf_le_one_l (hP_ma 0)
          have hnv2 : (2 : Fin 7) ∉ (pderiv 0 P).vars := by
            intro hm; have := pderiv_comm_l 2 0 P; rw [pderiv_eq_zero_of_notMem_vars hP2, map_zero] at this
            exact notMem_vars_of_pderiv_eq_zero_l this hm
          have hnv3 : (3 : Fin 7) ∉ (pderiv 0 P).vars := by
            apply notMem_vars_of_pderiv_eq_zero_l; rw [pderiv_comm_l 3 0 P]; exact hP03
          have hnv4 : (4 : Fin 7) ∉ (pderiv 0 P).vars := by
            intro hm; have := pderiv_comm_l 4 0 P; rw [pderiv_eq_zero_of_notMem_vars hP4, map_zero] at this
            exact notMem_vars_of_pderiv_eq_zero_l this hm
          have hnv6 : (6 : Fin 7) ∉ (pderiv 0 P).vars := by
            intro hm; have := pderiv_comm_l 6 0 P; rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
            exact notMem_vars_of_pderiv_eq_zero_l this hm
          rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 x 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv4 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
          congr 2; funext i; fin_cases i <;> simp [update]
        have hdrop3 : eval x (pderiv 3 P) = eval ![0, x 1, 0, 0, 0, x 5, 0] (pderiv 3 P) := by
          have hnv0 : (0 : Fin 7) ∉ (pderiv 3 P).vars := notMem_vars_of_pderiv_eq_zero_l hP03
          have hnv2 : (2 : Fin 7) ∉ (pderiv 3 P).vars := by
            intro hm; have := pderiv_comm_l 2 3 P; rw [pderiv_eq_zero_of_notMem_vars hP2, map_zero] at this
            exact notMem_vars_of_pderiv_eq_zero_l this hm
          have hnv3 := notMem_vars_pderiv_of_degreeOf_le_one_l (hP_ma 3)
          have hnv4 : (4 : Fin 7) ∉ (pderiv 3 P).vars := by
            intro hm; have := pderiv_comm_l 4 3 P; rw [pderiv_eq_zero_of_notMem_vars hP4, map_zero] at this
            exact notMem_vars_of_pderiv_eq_zero_l this hm
          have hnv6 : (6 : Fin 7) ∉ (pderiv 3 P).vars := by
            intro hm; have := pderiv_comm_l 6 3 P; rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
            exact notMem_vars_of_pderiv_eq_zero_l this hm
          rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 x 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv4 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
          congr 2; funext i; fin_cases i <;> simp [update]
        rw [hdrop0, hdrop3]; linear_combination hd1
      -- Hence `P(x) = (x 0 - (g 6 / g 1) * x 3) * (pderiv 0 P)(0, x 1, 0, 0, 0, x 5, 0) + P(0, x 1, 0, 0, 0, x 5, 0)`!
      let A : MvPolynomial (Fin 7) K := pderiv 0 P
      let B : MvPolynomial (Fin 7) K := zs 0 (zs 3 P)
      have hP_AB : ∀ x : Fin 7 → K,
          eval x P = (x 0 - (g 6 / g 1) * x 3) * eval ![0, x 1, 0, 0, 0, x 5, 0] A +
            eval ![0, x 1, 0, 0, 0, x 5, 0] B := fun x => by
        have h1 := ma_eval_sub_l (hP_ma 3) ![x 0, x 1, 0, 0, 0, x 5, 0] (x 3) 0
        have h2 := ma_eval_sub_l (hP_ma 0) ![0, x 1, 0, 0, 0, x 5, 0] (x 0) 0
        have h3 := ma_eval_sub_l (degreeOf_pderiv_le_one_l (v := 3) (hP_ma 0))
          ![0, x 1, 0, 0, 0, x 5, 0] (x 0) 0
        have hu1 : update (![x 0, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 3 (x 3) = ![x 0, x 1, 0, x 3, 0, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu1z : update (![x 0, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 3 0 = ![x 0, x 1, 0, 0, 0, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu2 : update (![0, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 0 (x 0) = ![x 0, x 1, 0, 0, 0, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        have hu2z : update (![0, x 1, 0, 0, 0, x 5, 0] : Fin 7 → K) 0 0 = ![0, x 1, 0, 0, 0, x 5, 0] := by
          funext i; fin_cases i <;> simp [update]
        rw [hu1, hu1z, sub_zero] at h1
        rw [hu2, hu2z, sub_zero] at h2 h3
        rw [hP03, map_zero, mul_zero] at h3
        have hdropP : eval x P = eval ![x 0, x 1, 0, x 3, 0, x 5, 0] P := by
          rw [← O2ConjSInfra.eval_update_of_notMem_vars hP2 x 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hP4 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hP_6 _ 0]
          congr 2; funext i; fin_cases i <;> simp [update]
        have hB_ev : eval ![0, x 1, 0, 0, 0, x 5, 0] B = eval ![0, x 1, 0, 0, 0, x 5, 0] P := by
          simp only [B, eval_zs_l]; congr 2; funext i; fin_cases i <;> simp [update]
        have hrel := hP0_rel ![0, x 1, 0, 0, 0, x 5, 0]
        have h3eq : eval ![0, x 1, 0, 0, 0, x 5, 0] (pderiv 3 P) =
            -(g 6 / g 1) * eval ![0, x 1, 0, 0, 0, x 5, 0] A := by
          have : (g 1 / g 6) * eval ![0, x 1, 0, 0, 0, x 5, 0] (pderiv 3 P) =
              -eval ![0, x 1, 0, 0, 0, x 5, 0] A := by linear_combination hrel
          have h' := congrArg ((g 6 / g 1) * ·) this
          field_simp [hg1, hg6] at h' ⊢; linear_combination h'
        rw [hdropP, hB_ev]
        linear_combination h1 + h2 + x 3 * h3 + x 3 * h3eq
      -- Plug into `(B)` (with `z2 = z3 = z4 = 0`):
      -- `g 5 / g 6 = -1`, and `0 - (g 6 / g 1) * z10 = x 0 - (g 6 / g 1) * x 3 - x 6 / g 1`!
      have hd5_AB : ∀ x : Fin 7 → K,
          eval x (pderiv 5 Q') =
            -((x 0 - (g 6 / g 1) * x 3 - x 6 / g 1) * eval ![0, x 2, 0, 0, 0, x 6, 0] A +
              eval ![0, x 2, 0, 0, 0, x 6, 0] B) := fun x => by
        rw [hB 0 0 0 x, hP_AB, hg5]
        have h56 : -g 6 / g 6 = -1 := by field_simp [hg6]
        have hz10 : 0 - (g 6 / g 1) * z10 0 0 x = x 0 - (g 6 / g 1) * x 3 - x 6 / g 1 := by
          simp only [z10, hg2, hg3, hg4, hg5]; field_simp [hg1, hg6]; ring
        rw [h56, neg_one_mul]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
        rw [hz10]
      -- Since `pderiv 5 Q'` is multiaffine in `X 6`, its second difference in `x 6` is `0`,
      -- killing `pderiv 5 A = 0`!
      have hA_d5 : ∀ x1 : K, eval ![0, x1, 0, 0, 0, 0, 0] (pderiv 5 A) = 0 := fun x1 => by
        have hma56 := degreeOf_pderiv_le_one_l (v := 5) (hma 6)
        have h21 := ma_eval_sub_l hma56 ![0, 0, x1, 0, 0, 0, 0] 2 1
        have h10 := ma_eval_sub_l hma56 ![0, 0, x1, 0, 0, 0, 0] 1 0
        have hd2 : eval (update (![0, 0, x1, 0, 0, 0, 0] : Fin 7 → K) 6 2) (pderiv 5 Q') -
            2 * eval (update (![0, 0, x1, 0, 0, 0, 0] : Fin 7 → K) 6 1) (pderiv 5 Q') +
            eval (update (![0, 0, x1, 0, 0, 0, 0] : Fin 7 → K) 6 0) (pderiv 5 Q') = 0 := by
          linear_combination h21 - h10
        rw [hd5_AB, hd5_AB, hd5_AB] at hd2
        simp [update] at hd2
        -- Expand `A` and `B` multiaffinely in slot 5:
        have hA_ma5 : A.degreeOf 5 ≤ 1 := degreeOf_pderiv_le_one_l (hP_ma 5)
        have hB_ma5 : B.degreeOf 5 ≤ 1 := by
          rw [degreeOf_le_iff]; intro m hm
          rw [mem_support_iff] at hm; simp only [B, coeff_zs_l] at hm
          split_ifs at hm with h0 h3
          · exact le_trans (le_degreeOf_of_mem_support 5 (mem_support_iff.mpr hm)) (hP_ma 5)
          · exact absurd rfl hm
          · exact absurd rfl hm
        have hA_ev : ∀ t : K, eval ![0, x1, 0, 0, 0, t, 0] A =
            eval ![0, x1, 0, 0, 0, 0, 0] A + t * eval ![0, x1, 0, 0, 0, 0, 0] (pderiv 5 A) := fun t => by
          have h := ma_eval_sub_l hA_ma5 ![0, x1, 0, 0, 0, 0, 0] t 0
          have hu1 : update (![0, x1, 0, 0, 0, 0, 0] : Fin 7 → K) 5 t = ![0, x1, 0, 0, 0, t, 0] := by
            funext i; fin_cases i <;> simp [update]
          have hu0 : update (![0, x1, 0, 0, 0, 0, 0] : Fin 7 → K) 5 0 = ![0, x1, 0, 0, 0, 0, 0] := by
            funext i; fin_cases i <;> simp [update]
          rw [hu1, hu0, sub_zero] at h; linear_combination h
        have hB_ev : ∀ t : K, eval ![0, x1, 0, 0, 0, t, 0] B =
            eval ![0, x1, 0, 0, 0, 0, 0] B + t * eval ![0, x1, 0, 0, 0, 0, 0] (pderiv 5 B) := fun t => by
          have h := ma_eval_sub_l hB_ma5 ![0, x1, 0, 0, 0, 0, 0] t 0
          have hu1 : update (![0, x1, 0, 0, 0, 0, 0] : Fin 7 → K) 5 t = ![0, x1, 0, 0, 0, t, 0] := by
            funext i; fin_cases i <;> simp [update]
          have hu0 : update (![0, x1, 0, 0, 0, 0, 0] : Fin 7 → K) 5 0 = ![0, x1, 0, 0, 0, 0, 0] := by
            funext i; fin_cases i <;> simp [update]
          rw [hu1, hu0, sub_zero] at h; linear_combination h
        rw [hA_ev 2, hA_ev 1, hA_ev 0, hB_ev 2, hB_ev 1, hB_ev 0] at hd2
        have h2g : (2 / g 1) * eval ![0, x1, 0, 0, 0, 0, 0] (pderiv 5 A) = 0 := by
          linear_combination hd2
        exact (mul_eq_zero.mp h2g).resolve_left (div_ne_zero (by norm_num) hg1)
      -- Now `A(0, x1, 0, 0, 0, t, 0) = A(0, x1, 0, 0, 0, 0, 0)` (independent of `t`)!
      have hA_free5 : ∀ x1 t : K, eval ![0, x1, 0, 0, 0, t, 0] A = eval ![0, x1, 0, 0, 0, 0, 0] A :=
        fun x1 t => by
          have h := ma_eval_sub_l (p := A) (degreeOf_pderiv_le_one_l (hP_ma 5)) ![0, x1, 0, 0, 0, 0, 0] t 0
          have hu1 : update (![0, x1, 0, 0, 0, 0, 0] : Fin 7 → K) 5 t = ![0, x1, 0, 0, 0, t, 0] := by
            funext i; fin_cases i <;> simp [update]
          have hu0 : update (![0, x1, 0, 0, 0, 0, 0] : Fin 7 → K) 5 0 = ![0, x1, 0, 0, 0, 0, 0] := by
            funext i; fin_cases i <;> simp [update]
          rw [hu1, hu0, sub_zero, hA_d5 x1, mul_zero] at h
          exact sub_eq_zero.mp h
      -- Compatibility `pderiv 5 (pderiv 6 Q') = pderiv 6 (pderiv 5 Q')`:
      -- LHS at `(x0, x1, x2, x3, x4, x5, x6)` = `eval ![0, x1, 0, 0, 0, 0, 0] (pderiv 5 B)`
      -- RHS = `(1 / g 1) * eval ![0, x2, 0, 0, 0, 0, 0] A - eval ![0, x2, 0, 0, 0, 0, 0] (pderiv 5 B)`!
      have hcompat56 : ∀ x1 x2 : K,
          eval ![0, x1, 0, 0, 0, 0, 0] (pderiv 5 B) =
            (1 / g 1) * eval ![0, x2, 0, 0, 0, 0, 0] A - eval ![0, x2, 0, 0, 0, 0, 0] (pderiv 5 B) :=
        fun x1 x2 => by
          have h1 := ma_eval_sub_l (hP_ma 5) ![0, x1, x2, 0, 0, 0, 0] 1 0
          have h2 := ma_eval_sub_l (degreeOf_pderiv_le_one_l (v := 5) (hma 6))
            ![0, x1, x2, 0, 0, 0, 0] 1 0
          simp only [sub_zero, one_mul] at h1 h2
          rw [pderiv_comm_l 6 5 Q'] at h2
          have hEq : eval (update (![0, x1, x2, 0, 0, 0, 0] : Fin 7 → K) 5 0) (pderiv 5 P) =
              eval (update (![0, x1, x2, 0, 0, 0, 0] : Fin 7 → K) 6 0) (pderiv 5 P) := by
            congr 2; funext i; fin_cases i <;> simp [update]
          rw [hP_AB, hP_AB] at h1
          rw [hd5_AB, hd5_AB] at h2
          simp [update] at h1 h2
          rw [hA_free5 x2 1] at h2
          have hB_ma5 : B.degreeOf 5 ≤ 1 := by
            rw [degreeOf_le_iff]; intro m hm
            rw [mem_support_iff] at hm; simp only [B, coeff_zs_l] at hm
            split_ifs at hm with h0 h3
            · exact le_trans (le_degreeOf_of_mem_support 5 (mem_support_iff.mpr hm)) (hP_ma 5)
            · exact absurd rfl hm
            · exact absurd rfl hm
          have hB1 : eval ![0, x1, 0, 0, 0, 1, 0] B - eval ![0, x1, 0, 0, 0, 0, 0] B =
              eval ![0, x1, 0, 0, 0, 0, 0] (pderiv 5 B) := by
            have h := ma_eval_sub_l hB_ma5 ![0, x1, 0, 0, 0, 0, 0] 1 0
            have hu1 : update (![0, x1, 0, 0, 0, 0, 0] : Fin 7 → K) 5 1 = ![0, x1, 0, 0, 0, 1, 0] := by
              funext i; fin_cases i <;> simp [update]
            have hu0 : update (![0, x1, 0, 0, 0, 0, 0] : Fin 7 → K) 5 0 = ![0, x1, 0, 0, 0, 0, 0] := by
              funext i; fin_cases i <;> simp [update]
            rw [hu1, hu0, sub_zero, one_mul] at h; exact h
          have hB2 : eval ![0, x2, 0, 0, 0, 1, 0] B - eval ![0, x2, 0, 0, 0, 0, 0] B =
              eval ![0, x2, 0, 0, 0, 0, 0] (pderiv 5 B) := by
            have h := ma_eval_sub_l hB_ma5 ![0, x2, 0, 0, 0, 0, 0] 1 0
            have hu1 : update (![0, x2, 0, 0, 0, 0, 0] : Fin 7 → K) 5 1 = ![0, x2, 0, 0, 0, 1, 0] := by
              funext i; fin_cases i <;> simp [update]
            have hu0 : update (![0, x2, 0, 0, 0, 0, 0] : Fin 7 → K) 5 0 = ![0, x2, 0, 0, 0, 0, 0] := by
              funext i; fin_cases i <;> simp [update]
            rw [hu1, hu0, sub_zero, one_mul] at h; exact h
          change _ = eval (update ![0, x1, x2, 0, 0, 0, 0] 6 0) (pderiv 5 P) at h2
          rw [one_div]
          linear_combination h1 + hEq - h2 - hB1 - hB2
      -- Since LHS depends only on `x1` and RHS only on `x2`, BOTH are constant!
      let b0 : K := eval ![0, 0, 0, 0, 0, 0, 0] (pderiv 5 B)
      let a0 : K := eval ![0, 0, 0, 0, 0, 0, 0] A
      have hB5_const : ∀ x1 : K, eval ![0, x1, 0, 0, 0, 0, 0] (pderiv 5 B) = b0 := fun x1 => by
        have h1 := hcompat56 x1 0; have h2 := hcompat56 0 0; linear_combination h1 - h2
      have hA_const : ∀ x2 : K, eval ![0, x2, 0, 0, 0, 0, 0] A = 2 * g 1 * b0 := fun x2 => by
        have h := hcompat56 0 x2; rw [hB5_const x2] at h
        have h' : (1 / g 1) * eval ![0, x2, 0, 0, 0, 0, 0] A = 2 * b0 := by linear_combination -h
        have h'' := congrArg (g 1 * ·) h'
        field_simp [hg1] at h'' ⊢; linear_combination h''
      -- If `n ≥ 3`, `A = pderiv 0 P` is homogeneous of degree `n - 2 ≥ 1`, so `eval 0 A = 0 ⇒ b0 = 0 ⇒ A = 0`!
      by_cases hn3 : 3 ≤ n
      · have hA_hom : A.IsHomogeneous (n - 2) := by
          simpa [A, Nat.sub_sub] using isHomogeneous_pderiv_l (isHomogeneous_pderiv_l hQ'hom 6) 0
        have ha0_zero : a0 = 0 := by
          have : eval (0 : Fin 7 → K) A = 0 := by
            rw [eval_zero]; by_contra hne; have := hA_hom hne; simp at this; omega
          have h0vec : (![0, 0, 0, 0, 0, 0, 0] : Fin 7 → K) = 0 := by funext i; fin_cases i <;> rfl
          simpa [a0, h0vec] using this
        have hb0_zero : b0 = 0 := by
          have h := hA_const 0
          have : 2 * g 1 * b0 = 0 := by linear_combination -h + ha0_zero
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hg1)
        have hA0 : ∀ x1 t : K, eval ![0, x1, 0, 0, 0, t, 0] A = 0 := fun x1 t => by
          rw [hA_free5, hA_const, hb0_zero, mul_zero]
        have hP0 : (0 : Fin 7) ∉ P.vars := by
          apply notMem_vars_of_pderiv_eq_zero_l
          refine MvPolynomial.funext fun x => ?_
          rw [map_zero]
          have hdropA : eval x A = eval ![0, x 1, 0, 0, 0, x 5, 0] A := by
            have hnv0 := notMem_vars_pderiv_of_degreeOf_le_one_l (hP_ma 0)
            have hnv2 : (2 : Fin 7) ∉ A.vars := by
              intro hm; have := pderiv_comm_l 2 0 P; rw [pderiv_eq_zero_of_notMem_vars hP2, map_zero] at this
              exact notMem_vars_of_pderiv_eq_zero_l this hm
            have hnv3 : (3 : Fin 7) ∉ A.vars := by
              apply notMem_vars_of_pderiv_eq_zero_l; rw [pderiv_comm_l 3 0 P]; exact hP03
            have hnv4 : (4 : Fin 7) ∉ A.vars := by
              intro hm; have := pderiv_comm_l 4 0 P; rw [pderiv_eq_zero_of_notMem_vars hP4, map_zero] at this
              exact notMem_vars_of_pderiv_eq_zero_l this hm
            have hnv6 : (6 : Fin 7) ∉ A.vars := by
              intro hm; have := pderiv_comm_l 6 0 P; rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
              exact notMem_vars_of_pderiv_eq_zero_l this hm
            rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 x 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv4 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
            congr 2; funext i; fin_cases i <;> simp [update]
          rw [hdropA, hA0]
        have hP3 : (3 : Fin 7) ∉ P.vars := by
          apply notMem_vars_of_pderiv_eq_zero_l
          refine MvPolynomial.funext fun x => ?_
          rw [map_zero]
          have h := hP0_rel x
          rw [pderiv_eq_zero_of_notMem_vars hP0, map_zero, zero_add] at h
          exact (mul_eq_zero.mp h).resolve_left (div_ne_zero hg1 hg6)
        exact hfrom023 hP0 hP2 hP3
      · -- `n = 2`: `b0` is killed by the mixed difference in `(z7, z10)` of `up 0 = up 1`!
        have hn2' : n = 2 := by omega
        subst hn2'
        -- Expand `P` and `pderiv 5 Q'` explicitly using `hA_const` and `hB5_const`:
        let c1 := eval ![0, 1, 0, 0, 0, 0, 0] B
        have hB_hom : B.IsHomogeneous 1 := by
          intro m hm
          simp only [B, coeff_zs_l] at hm
          split_ifs at hm with h0 h3
          · exact isHomogeneous_pderiv_l hQ'hom 6 hm
          · exact absurd rfl hm
          · exact absurd rfl hm
        have hB_eval0 : eval ![0, 0, 0, 0, 0, 0, 0] B = 0 := by
          have : eval (0 : Fin 7 → K) B = 0 := by
            rw [eval_zero]; by_contra hne; have := hB_hom hne; simp at this
          have h0vec : (![0, 0, 0, 0, 0, 0, 0] : Fin 7 → K) = 0 := by funext i; fin_cases i <;> rfl
          simpa [h0vec] using this
        have hB_ev : ∀ x1 x5 : K, eval ![0, x1, 0, 0, 0, x5, 0] B = c1 * x1 + b0 * x5 := fun x1 x5 => by
          have hB_ma5 : B.degreeOf 5 ≤ 1 := by
            rw [degreeOf_le_iff]; intro m hm; rw [mem_support_iff] at hm; simp only [B, coeff_zs_l] at hm
            split_ifs at hm with h0 h3
            · exact le_trans (le_degreeOf_of_mem_support 5 (mem_support_iff.mpr hm)) (hP_ma 5)
            · exact absurd rfl hm
            · exact absurd rfl hm
          have hB_ma1 : B.degreeOf 1 ≤ 1 := by
            rw [degreeOf_le_iff]; intro m hm; rw [mem_support_iff] at hm; simp only [B, coeff_zs_l] at hm
            split_ifs at hm with h0 h3
            · exact le_trans (le_degreeOf_of_mem_support 1 (mem_support_iff.mpr hm)) (hP_ma 1)
            · exact absurd rfl hm
            · exact absurd rfl hm
          have h1 := ma_eval_sub_l hB_ma5 ![0, x1, 0, 0, 0, 0, 0] x5 0
          have h2 := ma_eval_sub_l hB_ma1 ![0, 0, 0, 0, 0, 0, 0] x1 0
          have h3 := ma_eval_sub_l hB_ma1 ![0, 0, 0, 0, 0, 0, 0] 1 0
          have hu1 : update (![0, x1, 0, 0, 0, 0, 0] : Fin 7 → K) 5 x5 = ![0, x1, 0, 0, 0, x5, 0] := by
            funext i; fin_cases i <;> simp [update]
          have hu0 : update (![0, x1, 0, 0, 0, 0, 0] : Fin 7 → K) 5 0 = ![0, x1, 0, 0, 0, 0, 0] := by
            funext i; fin_cases i <;> simp [update]
          have hv1 : update (![0, 0, 0, 0, 0, 0, 0] : Fin 7 → K) 1 x1 = ![0, x1, 0, 0, 0, 0, 0] := by
            funext i; fin_cases i <;> simp [update]
          have hv0 : update (![0, 0, 0, 0, 0, 0, 0] : Fin 7 → K) 1 0 = ![0, 0, 0, 0, 0, 0, 0] := by
            funext i; fin_cases i <;> simp [update]
          have hw1 : update (![0, 0, 0, 0, 0, 0, 0] : Fin 7 → K) 1 1 = ![0, 1, 0, 0, 0, 0, 0] := by
            funext i; fin_cases i <;> simp [update]
          rw [hu1, hu0, sub_zero, hB5_const x1] at h1
          rw [hv1, hv0, sub_zero, hB_eval0, sub_zero] at h2
          rw [hw1, hv0, sub_zero, one_mul, hB_eval0, sub_zero] at h3
          linear_combination h1 + h2 - x1 * h3
        -- Write `Q₀ := Q' - (2*g1*b0 * (X0 - (g6/g1)*X3) * (X6 - X5) + c1 * (X1*X6 - X2*X5) + b0 * X5 * X6)`:
        -- Then `Q₀` is free of `X 4, X 5, X 6`!
        let corr : MvPolynomial (Fin 7) K :=
          C (2 * g 1 * b0) * (X 0 - C (g 6 / g 1) * X 3) * (X 6 - X 5) +
          C c1 * (X 1 * X 6 - X 2 * X 5) + C b0 * X 5 * X 6
        let Q₀ : MvPolynomial (Fin 7) K := Q' - corr
        have hQ₀_4 : (4 : Fin 7) ∉ Q₀.vars := by
          apply notMem_vars_of_pderiv_eq_zero_l
          simp only [Q₀, corr, map_sub, hd4Q', zero_sub, neg_eq_zero]
          simp [pderiv_mul, pderiv_X_of_ne]
        have hQ₀_5 : (5 : Fin 7) ∉ Q₀.vars := by
          apply notMem_vars_of_pderiv_eq_zero_l
          refine MvPolynomial.funext fun x => ?_
          rw [map_zero]; simp only [Q₀, corr, map_sub, map_add, pderiv_mul, pderiv_C, pderiv_X_self,
            pderiv_X_of_ne (by decide : (0 : Fin 7) ≠ 5), pderiv_X_of_ne (by decide : (1 : Fin 7) ≠ 5),
            pderiv_X_of_ne (by decide : (2 : Fin 7) ≠ 5), pderiv_X_of_ne (by decide : (3 : Fin 7) ≠ 5),
            pderiv_X_of_ne (by decide : (6 : Fin 7) ≠ 5), mul_zero, zero_mul, add_zero, zero_add,
            sub_zero, zero_sub, mul_one, map_mul, map_neg, map_one, eval_C, eval_X]
          rw [hd5_AB x, hA_free5, hA_const, hB_ev]
          field_simp [hg1]; ring
        have hQ₀_6 : (6 : Fin 7) ∉ Q₀.vars := by
          apply notMem_vars_of_pderiv_eq_zero_l
          refine MvPolynomial.funext fun x => ?_
          rw [map_zero]; simp only [Q₀, corr, map_sub, map_add, pderiv_mul, pderiv_C, pderiv_X_self,
            pderiv_X_of_ne (by decide : (0 : Fin 7) ≠ 6), pderiv_X_of_ne (by decide : (1 : Fin 7) ≠ 6),
            pderiv_X_of_ne (by decide : (2 : Fin 7) ≠ 6), pderiv_X_of_ne (by decide : (3 : Fin 7) ≠ 6),
            pderiv_X_of_ne (by decide : (5 : Fin 7) ≠ 6), mul_zero, zero_mul, add_zero, zero_add,
            sub_zero, zero_sub, mul_one, map_mul, map_neg, map_one, eval_C, eval_X]
          change eval x P - _ = 0
          rw [hP_AB x, hA_free5, hA_const, hB_ev]; ring
        have hQ'_ev : ∀ x : Fin 7 → K,
            eval x Q' = eval ![x 0, x 1, x 2, x 3, 0, 0, 0] Q₀ +
              (2 * g 1 * b0 * (x 0 - (g 6 / g 1) * x 3) * (x 6 - x 5) +
               c1 * (x 1 * x 6 - x 2 * x 5) + b0 * x 5 * x 6) := fun x => by
          have h1 : Q' = Q₀ + corr := by simp [Q₀]
          conv_lhs => rw [h1]
          simp only [corr, map_add, map_sub, map_mul, eval_C, eval_X]
          congr 1
          rw [← O2ConjSInfra.eval_update_of_notMem_vars hQ₀_4 x 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hQ₀_5 _ 0,
            ← O2ConjSInfra.eval_update_of_notMem_vars hQ₀_6 _ 0]
          congr 2; funext i; fin_cases i <;> simp [update]
        -- Mixed difference in `(z7, z10)` on `up 0 = up 1`:
        -- `z(a, d) = ![0, 0, 0, 0, 0, 0, 0, a, 0, 0, d]`!
        -- `y0 = 0`, `y1 = -g6 * a`, `y2 = g6 * (d - a)`, `y3 = g6 * d`.
        -- On `up 0`: `Q₀(0, 0, 0, a) + (-2 * b0 * g 6 ^ 2 * a * d - b0 * g 6 ^ 2 * a * (d - a))` -> mixed diff `-3 * b0 * g 6 ^ 2`!
        -- On `up 1`: `Q₀(0, 0, 0, 0) + b0 * (-g 6 * a) * (g 6 * d)` -> mixed diff `-b0 * g 6 ^ 2`!
        let zM : K → K → Fin 11 → K := fun a d => ![0, 0, 0, 0, 0, 0, 0, a, 0, 0, d]
        have hM0 : ∀ a d, eval (zM a d) (aeval (upLin ℓ 0) Q') =
            eval ![0, 0, 0, a, 0, 0, 0] Q₀ +
              (2 * g 1 * b0 * (0 - (g 6 / g 1) * a) * (g 6 * (d - a) - (-g 6 * a)) +
               b0 * (-g 6 * a) * (g 6 * (d - a))) := fun a d => by
          rw [eval_aeval_subst, hQ'_ev]
          have hb0 : eval (zM a d) (linLow ℓ 0) = 0 := by rw [eval_linLow_g g hg0]; simp [zM, loIdx]
          have hb1 : eval (zM a d) (linLow ℓ 1) = -g 6 * a := by rw [eval_linLow_g g hg0]; simp [zM, loIdx, hg5]
          have hb2 : eval (zM a d) (linLow ℓ 2) = g 6 * (d - a) := by
            rw [eval_linLow_g g hg0]; simp [zM, loIdx, hg5]; ring
          simp [upLin, upIdx, upperLow, zM, hb0, hb1, hb2]
        have hM1 : ∀ a d, eval (zM a d) (aeval (upLin ℓ 1) Q') =
            eval ![0, 0, 0, 0, 0, 0, 0] Q₀ + b0 * (-g 6 * a) * (g 6 * d) := fun a d => by
          rw [eval_aeval_subst, hQ'_ev]
          have hb0 : eval (zM a d) (linLow ℓ 0) = 0 := by rw [eval_linLow_g g hg0]; simp [zM, loIdx]
          have hb1 : eval (zM a d) (linLow ℓ 1) = -g 6 * a := by rw [eval_linLow_g g hg0]; simp [zM, loIdx, hg5]
          have hb3 : eval (zM a d) (linLow ℓ 3) = g 6 * d := by rw [eval_linLow_g g hg0]; simp [zM, loIdx]
          simp [upLin, upIdx, upperLow, zM, hb0, hb1, hb3]
        have h11 := congrArg (MvPolynomial.eval (zM 1 1)) (heq 0 1)
        have h10 := congrArg (MvPolynomial.eval (zM 1 0)) (heq 0 1)
        have h01 := congrArg (MvPolynomial.eval (zM 0 1)) (heq 0 1)
        have h00 := congrArg (MvPolynomial.eval (zM 0 0)) (heq 0 1)
        rw [hM0, hM1] at h11 h10 h01 h00
        have hb0_zero : b0 = 0 := by
          have h : 2 * b0 * g 6 ^ 2 = 0 := by
            have hg1cancel : g 1 * (g 6 / g 1) = g 6 := mul_div_cancel₀ (g 6) hg1
            linear_combination -(h11 - h10 - h01 + h00) - 2 * b0 * g 6 * hg1cancel
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hg6))).resolve_left (by norm_num)
        -- Now `b0 = 0`, so `A = 0` (`0, 3 ∉ P.vars`), and `hfrom023` closes!
        have hP0 : (0 : Fin 7) ∉ P.vars := by
          apply notMem_vars_of_pderiv_eq_zero_l
          refine MvPolynomial.funext fun x => ?_
          rw [map_zero]
          have hdropA : eval x A = eval ![0, x 1, 0, 0, 0, x 5, 0] A := by
            have hnv0 := notMem_vars_pderiv_of_degreeOf_le_one_l (hP_ma 0)
            have hnv2 : (2 : Fin 7) ∉ A.vars := by
              intro hm; have := pderiv_comm_l 2 0 P; rw [pderiv_eq_zero_of_notMem_vars hP2, map_zero] at this
              exact notMem_vars_of_pderiv_eq_zero_l this hm
            have hnv3 : (3 : Fin 7) ∉ A.vars := by
              apply notMem_vars_of_pderiv_eq_zero_l; rw [pderiv_comm_l 3 0 P]; exact hP03
            have hnv4 : (4 : Fin 7) ∉ A.vars := by
              intro hm; have := pderiv_comm_l 4 0 P; rw [pderiv_eq_zero_of_notMem_vars hP4, map_zero] at this
              exact notMem_vars_of_pderiv_eq_zero_l this hm
            have hnv6 : (6 : Fin 7) ∉ A.vars := by
              intro hm; have := pderiv_comm_l 6 0 P; rw [pderiv_eq_zero_of_notMem_vars hP_6, map_zero] at this
              exact notMem_vars_of_pderiv_eq_zero_l this hm
            rw [← O2ConjSInfra.eval_update_of_notMem_vars hnv0 x 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv2 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv3 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv4 _ 0,
              ← O2ConjSInfra.eval_update_of_notMem_vars hnv6 _ 0]
            congr 2; funext i; fin_cases i <;> simp [update]
          rw [hdropA, hA_free5, hA_const, hb0_zero, mul_zero]
        have hP3 : (3 : Fin 7) ∉ P.vars := by
          apply notMem_vars_of_pderiv_eq_zero_l
          refine MvPolynomial.funext fun x => ?_
          rw [map_zero]
          have h := hP0_rel x
          rw [pderiv_eq_zero_of_notMem_vars hP0, map_zero, zero_add] at h
          exact (mul_eq_zero.mp h).resolve_left (div_ne_zero hg1 hg6)
        exact hfrom023 hP0 hP2 hP3

/-! ## Main Theorem: Proposition 93.1 (`Prop931`) -/

/-- **Proposition 93.1** (unconditional algebraic proof over any characteristic-zero field `K`). -/
theorem prop931 [CharZero K] : Prop931 (K := K) := by
  intro g hg hg0 hg123 hg456 n hn2 hn7 Q' hQ'hom hma heq
  -- Helper: apply `rev7` symmetry to `(g, Q')`:
  have hrev_step :
      (∀ (g' : Fin 7 → K), g' = g ∘ rev7 →
        (∀ i j : Fin 4,
          aeval (upLin (∑ v : Fin 7, C (g' v) * X v) i) (rename rev7 Q') =
          aeval (upLin (∑ v : Fin 7, C (g' v) * X v) j) (rename rev7 Q')) →
        rename rev7 Q' = 0) → Q' = 0 := fun h => by
    have heq' : ∀ i j : Fin 4,
        aeval (upLin (∑ v : Fin 7, C ((g ∘ rev7) v) * X v) i) (rename rev7 Q') =
        aeval (upLin (∑ v : Fin 7, C ((g ∘ rev7) v) * X v) j) (rename rev7 Q') := by
      intro i j
      simp only [Function.comp_apply]
      rw [← rename_rev7_lin g]
      have h' := congrArg (rename rev11) (heq (rev4 i) (rev4 j))
      rwa [rename_rev11_upLin, rename_rev11_upLin, rev4_invol_l, rev4_invol_l] at h'
    have h0 := h (g ∘ rev7) rfl heq'
    have hback := congrArg (rename rev7) h0
    rw [rename_rename, show rev7 ∘ rev7 = id from funext rev7_invol_l, rename_id, map_zero] at hback
    exact hback
  -- Branch A: `g 4 = 0 ∧ g 5 = 0 ∧ g 6 = 0`
  by_cases hA : g 4 = 0 ∧ g 5 = 0 ∧ g 6 = 0
  · obtain ⟨hg4, hg5, hg6⟩ := hA
    by_cases hg3 : g 3 ≠ 0
    · exact prop931_branchA hg0 hg123 hg3 hg4 hg5 hg6 hn2 hn7 hQ'hom hma heq
    · push Not at hg3
      have hg1 : g 1 ≠ 0 := by
        intro h1
        have h2 : g 2 = 0 := by linear_combination hg123 - h1 - hg3
        apply hg; funext v; fin_cases v <;> simp [hg0, h1, h2, hg3, hg4, hg5, hg6]
      refine hrev_step fun g' hg' heq' => ?_
      have hg'0 : g' 0 = 0 := by simp [hg', rev7, hg0]
      have hg'123 : g' 1 + g' 2 + g' 3 = 0 := by simp [hg', rev7]; linear_combination hg123
      have hg'3 : g' 3 ≠ 0 := by simpa [hg', rev7] using hg1
      have hg'4 : g' 4 = 0 := by simp [hg', rev7, hg6]
      have hg'5 : g' 5 = 0 := by simp [hg', rev7, hg5]
      have hg'6 : g' 6 = 0 := by simp [hg', rev7, hg4]
      exact prop931_branchA hg'0 hg'123 hg'3 hg'4 hg'5 hg'6 hn2 hn7
        (isHomogeneous_rename_rev7 hQ'hom) (degreeOf_rename_rev7_l hma) heq'
  -- Branch B: `(g 4, g 5, g 6) ≠ (0, 0, 0)`, so `g 6 ≠ 0 ∨ g 4 ≠ 0`!
  · by_cases hg6 : g 6 ≠ 0
    · by_cases havoid : g 3 ≠ 0 ∨ (g 4 ≠ 0 ∧ g 5 ≠ g 6) ∨ g 4 = 0
      · exact prop931_branchB_core hg0 hg123 hg456 hg6 havoid hn2 hQ'hom hma heq
      · -- Only remaining case: `g 3 = 0, g 4 ≠ 0, g 5 = g 6`, so `g 4 = -2 * g 6`.
        -- Under `rev7`, `g' 6 = g 4 = -2 * g 6 ≠ 0`, `g' 5 = g 6 ≠ -2 * g 6 = g' 6`, `g' 4 = g 6 ≠ 0`!
        push Not at havoid
        obtain ⟨hg3, h56_or, hg4⟩ := havoid
        have hg56 : g 5 = g 6 := h56_or hg4
        refine hrev_step fun g' hg' heq' => ?_
        have hg'0 : g' 0 = 0 := by simp [hg', rev7, hg0]
        have hg'123 : g' 1 + g' 2 + g' 3 = 0 := by simp [hg', rev7]; linear_combination hg123
        have hg'456 : g' 4 + g' 5 + g' 6 = 0 := by simp [hg', rev7]; linear_combination hg456
        have hg'6 : g' 6 ≠ 0 := by simpa [hg', rev7] using hg4
        have hg'4 : g' 4 ≠ 0 := by simpa [hg', rev7] using hg6
        have hg'56 : g' 5 ≠ g' 6 := by
          simp only [hg', Function.comp_apply, rev7, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
          intro h
          have : (3 : K) * g 6 = 0 := by linear_combination hg456 - hg56 + (hg56.symm.trans h)
          exact hg6 ((mul_eq_zero.mp this).resolve_left (by norm_num))
        exact prop931_branchB_core hg'0 hg'123 hg'456 hg'6 (Or.inr (Or.inl ⟨hg'4, hg'56⟩)) hn2
          (isHomogeneous_rename_rev7 hQ'hom) (degreeOf_rename_rev7_l hma) heq'
    · -- `g 6 = 0`, so `g 4 ≠ 0` (since `(g 4, g 5, g 6) ≠ (0, 0, 0)` and `g 4 + g 5 + g 6 = 0`).
      -- Under `rev7`, `g' 6 = g 4 ≠ 0` and `g' 4 = g 6 = 0`!
      push Not at hg6
      have hg4 : g 4 ≠ 0 := by
        intro h4
        have h5 : g 5 = 0 := by linear_combination hg456 - h4 - hg6
        exact hA ⟨h4, h5, hg6⟩
      refine hrev_step fun g' hg' heq' => ?_
      have hg'0 : g' 0 = 0 := by simp [hg', rev7, hg0]
      have hg'123 : g' 1 + g' 2 + g' 3 = 0 := by simp [hg', rev7]; linear_combination hg123
      have hg'456 : g' 4 + g' 5 + g' 6 = 0 := by simp [hg', rev7]; linear_combination hg456
      have hg'6 : g' 6 ≠ 0 := by simpa [hg', rev7] using hg4
      have hg'4 : g' 4 = 0 := by simp [hg', rev7, hg6]
      exact prop931_branchB_core hg'0 hg'123 hg'456 hg'6 (Or.inr (Or.inr hg'4)) hn2
        (isHomogeneous_rename_rev7 hQ'hom) (degreeOf_rename_rev7_l hma) heq'

end
end IntegrableSystems.CubeType.O2ResidualRReg
