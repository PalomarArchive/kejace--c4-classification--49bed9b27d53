module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm55Lin

/-!
# Theorem 55.1: Steps 0 and 1 (O2F-75)

Jet tower `docs/conjectures/o2-jet-tower.md` §55. Under `Hyp` (the hypotheses of Theorem 55.1 on
the lower rule, and `λ ∤ S`, i.e. `λ_c ∤ S_c` for every cube):

* `res_τ`: along `H_c` the lower values of the other cubes are regular;
* `onH_k`, `onH_lin` ("an expression `lin(ξ) + Σ k_y η_y` vanishes on `H_c`"): then `k_a = 0` for
  `a ≠ c` (the poles of `η_a` along `H_a ∩ H_c`, Step 0 (c) and Lemma 55.0), and `lin` is a
  multiple of `λ_c`;
* `step0b`: the denominator of the upper cube without `c` does not vanish on `H_c` (Step 0 (b));
  `step0a`: no denominator `D_l` vanishes (Step 0 (a)); `allPairs`: the tops of all four upper
  cubes agree in cleared form;
* `step1`: if cube `c` sits in slot `s` of upper cubes `i` and `i₂`, the linear forms
  `n_s(w^i)`, `n_s(w^{i₂})` agree on `H_c` (Step 1, both cases `λ′_s ≠ 0` and `λ′_s = 0`).

Not claimed: Theorem 55.1 itself.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1.T55

open Function MvPolynomial
open SymmetricOctic (lowerVecVal)

set_option linter.unusedSectionVars false

noncomputable section

variable {K : Type*} [Field K] {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}

/-- The hypotheses of Theorem 55.1 on the lower rule, and `λ_c ∤ S_c` (not (L)). -/
structure Hyp (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) : Prop where
  hl : l 2 ≠ 0 ∨ l 3 ≠ 0
  h34 : ¬ (lam6 l 2 = 0 ∧ lam6 l 3 = 0)
  h16 : ¬ (lam6 l 0 = 0 ∧ lam6 l 5 = 0)
  hS : ∀ c, ¬ Lp l c ∣ Sp l e κ c

/-- `ρ` is `K`-linear on constants. -/
def FixC (ρ : Rz K →+* Rz K) : Prop := ∀ k, ρ (C k) = C k

variable {ρ : Rz K →+* Rz K} {c : Fin 4}

theorem fixC_elim (w : Fin 11 → K) (i : Fin 11) : FixC (elim w i).toRingHom := fun k ↦ elim_C w i k

theorem kills_cf {i : Fin 11} (hi : cf l c i ≠ 0) : Kills (elim (cf l c) i).toRingHom (Lp l c) := by
  rw [Lp_eq]; exact kills_elim hi

theorem res_ι (hC : FixC ρ) (k : K) : Res ρ (ιz k) (ιz k) := by
  have := Res.alg (F := Fz K) ρ (C k)
  rw [hC] at this; exact this

theorem res_one (ρ : Rz K →+* Rz K) : Res ρ (1 : Fz K) 1 := by
  simpa using Res.alg (F := Fz K) ρ 1

theorem Lp_ne (H : Hyp l e κ) (c : Fin 4) : Lp l c ≠ 0 := by
  rw [Lp_eq]; exact lf_cf_ne H.hl c

theorem kills_ne (H : Hyp l e κ) (hK : Kills ρ (Lp l c)) {y : Fin 4} (hy : y ≠ c) :
    ρ (Lp l y) ≠ 0 := by
  intro h
  have hd := (hK _).mp h
  rw [Lp_eq, Lp_eq] at hd
  obtain ⟨i, hi⟩ := cf_ne H.hl c
  exact pairInd H.hl (Ne.symm hy) _ (sub_eq_zero.mpr (eq_smul_of_dvd hi hd))

theorem kills_S (H : Hyp l e κ) (hK : Kills ρ (Lp l c)) : ρ (Sp l e κ c) ≠ 0 :=
  fun h ↦ H.hS c ((hK _).mp h)

theorem kills_L (hK : Kills ρ (Lp l c)) : ρ (Lp l c) = 0 := (hK _).mpr dvd_rfl

/-- The restriction of a lower value. -/
def τb (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (ρ : Rz K →+* Rz K) (y : Fin 4) :
    Fz K :=
  αz (ρ (Sp l e κ y)) / αz (ρ (Lp l y))

theorem res_τ (H : Hyp l e κ) (hK : Kills ρ (Lp l c)) {y : Fin 4} (hy : y ≠ c) :
    Res ρ (τz l e κ y) (τb l e κ ρ y) :=
  Res.frac ρ _ _ (kills_ne H hK hy)

/-! ## Expressions `lin(ξ) + Σ k_y η_y` on `H_c` -/

/-- `lin(z) + Σ_y k_y η_y`. -/
def E (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (lin : Fin 11 → K) (k : Fin 4 → K) :
    Fz K :=
  αz (lf lin) + ∑ y, ιz (k y) * τz l e κ y

/-- Its restriction. -/
def Eb (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (ρ : Rz K →+* Rz K)
    (lin : Fin 11 → K) (k : Fin 4 → K) : Fz K :=
  αz (ρ (lf lin)) + ∑ y, ιz (k y) * τb l e κ ρ y

theorem res_E (H : Hyp l e κ) (hK : Kills ρ (Lp l c)) (hC : FixC ρ) {lin : Fin 11 → K}
    {k : Fin 4 → K} (hk : k c = 0) : Res ρ (E l e κ lin k) (Eb l e κ ρ lin k) := by
  refine (Res.alg ρ _).add (Res.sum _ fun y _ ↦ ?_)
  by_cases hy : y = c
  · subst hy; simpa [hk] using Res.zero (F := Fz K) ρ
  · exact (res_ι hC _).mul (res_τ H hK hy)

/-- **Poles along `H_a ∩ H_c`**: if `lin + Σ k_y η_y` (with `k_c = 0`) vanishes on `H_c`, then
`k_a = 0` for every `a ≠ c`. -/
theorem onH_k (H : Hyp l e κ) (hK : Kills ρ (Lp l c)) (hC : FixC ρ) {lin : Fin 11 → K}
    {k : Fin 4 → K} (hk : k c = 0) (h0 : Res ρ (E l e κ lin k) 0) {a : Fin 4} (hac : a ≠ c) :
    k a = 0 := by
  obtain ⟨i, hi, hia⟩ := avoid H.hl (Ne.symm hac)
  set ρ2 := (elim (cf l c) i).toRingHom with hρ2
  have hK2 : Kills ρ2 (Lp l c) := kills_cf hi
  have hE := (res_E H hK2 (fixC_elim _ _) hk).unique (h0.transfer_zero hK hK2)
  obtain ⟨j, hj⟩ := cf_ne H.hl a
  set ρ' := (elim (cf l a) j).toRingHom with hρ'
  have hK' : Kills ρ' (Lp l a) := kills_cf hj
  have hsplit : Eb l e κ ρ2 lin k = ιz (k a) * (αz (Sp l e κ a) / αz (Lp l a)) +
      (αz (ρ2 (lf lin)) + ∑ y ∈ Finset.univ.erase a, ιz (k y) * τb l e κ ρ2 y) := by
    rw [Eb, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), τb]
    have h1 : ρ2 (Sp l e κ a) = Sp l e κ a := elim_Sp _ hia e κ
    have h2 : ρ2 (Lp l a) = Lp l a := elim_Lp _ hia
    rw [h1, h2]; ring
  have hW : Res ρ' (αz (ρ2 (lf lin)) + ∑ y ∈ Finset.univ.erase a, ιz (k y) * τb l e κ ρ2 y)
      (αz (ρ' (ρ2 (lf lin))) + ∑ y ∈ Finset.univ.erase a,
        ιz (k y) * (αz (ρ' (ρ2 (Sp l e κ y))) / αz (ρ' (ρ2 (Lp l y))))) := by
    refine (Res.alg ρ' _).add (Res.sum _ fun y hy ↦ ?_)
    have hya : y ≠ a := Finset.ne_of_mem_erase hy
    by_cases hyc : y = c
    · subst hyc; simpa [hk] using Res.zero (F := Fz K) ρ'
    · refine (res_ι (fixC_elim _ _) _).mul (Res.frac ρ' _ _ ?_)
      intro h
      have h' : ρ' (lf (cf l y - (cf l y i / cf l c i) • cf l c)) = 0 := by
        rw [← elim_lf, ← Lp_eq]; exact h
      have hd := (hK' _).mp h'
      rw [Lp_eq] at hd
      exact tripleInd H.hl H.h34 H.h16 (Ne.symm hac) (Ne.symm hyc) (Ne.symm hya) _ _
        (sub_eq_zero.mpr (eq_smul_of_dvd hj hd))
  have hpole : Res ρ' (ιz (k a) * (αz (Sp l e κ a) / αz (Lp l a)) +
      (αz (ρ2 (lf lin)) + ∑ y ∈ Finset.univ.erase a, ιz (k y) * τb l e κ ρ2 y)) 0 := by
    rw [← hsplit, hE]; exact Res.zero ρ'
  have := Res.pole (Lp_ne H a) (kills_L hK') (kills_S H hK') (res_ι (fixC_elim _ _) (k a)) hW hpole
  exact ιz.injective (by rw [this, map_zero])

/-- **The linear part**: if `lin` vanishes on `H_c` (all `k = 0`), then `lin` is a multiple of
`λ_c`. -/
theorem onH_lin (H : Hyp l e κ) (hK : Kills ρ (Lp l c)) {lin : Fin 11 → K} {k : Fin 4 → K}
    (hk : ∀ y, k y = 0) (h0 : Res ρ (E l e κ lin k) 0) : ∃ t : K, lin = t • cf l c := by
  have hE : E l e κ lin k = αz (lf lin) := by simp [E, hk]
  rw [hE] at h0
  have := (Res.alg ρ (lf lin)).unique h0
  have hρ : ρ (lf lin) = 0 := IsFractionRing.injective (Rz K) (Fz K) (by rw [this, map_zero])
  have hd := (hK _).mp hρ
  rw [Lp_eq] at hd
  obtain ⟨i, hi⟩ := cf_ne H.hl c
  exact ⟨_, eq_smul_of_dvd hi hd⟩

/-- Both parts. -/
theorem onH (H : Hyp l e κ) (hK : Kills ρ (Lp l c)) (hC : FixC ρ) {lin : Fin 11 → K}
    {k : Fin 4 → K} (hk : k c = 0) (h0 : Res ρ (E l e κ lin k) 0) :
    (∀ a, k a = 0) ∧ ∃ t : K, lin = t • cf l c := by
  have hk' : ∀ a, k a = 0 := fun a ↦ by
    by_cases ha : a = c
    · rw [ha, hk]
    · exact onH_k H hK hC hk h0 ha
  exact ⟨hk', onH_lin H hK hk' h0⟩


/-! ## Step 0 -/

/-- The upper cube that does not contain cube `c`. -/
def opp : Fin 4 → Fin 4 := ![3, 2, 1, 0]

/-- Coefficients of `D_i` on `z`. -/
def dlin (l' : Fin 4 → K) (i : Fin 4) : Fin 11 → K := fun j ↦
  (if j = (![5, 5, 6, 7] : Fin 4 → Fin 11) i then l' 0 else 0) +
    (if j = (![6, 8, 8, 9] : Fin 4 → Fin 11) i then l' 1 else 0) -
    (if j = (![7, 9, 10, 10] : Fin 4 → Fin 11) i then l' 0 + l' 1 else 0)

/-- Coefficients of `D_i` on the lower values. -/
def dk (l' : Fin 4 → K) (i : Fin 4) : Fin 4 → K := fun y ↦
  (if y = upLow i 0 then l' 2 else 0) + (if y = upLow i 1 then l' 3 else 0) -
    (if y = upLow i 2 then l' 2 + l' 3 else 0)

theorem Dz_eq (l' : Fin 4 → K) (i : Fin 4) :
    Dz l' (τz l e κ) i = E l e κ (dlin l' i) (dk l' i) := by
  fin_cases i <;>
    simp [Dz, E, uv, lin55, lf, Fin.sum_univ_succ, dlin, dk, upLow, xz] <;> ring

/-- **Step 0 (b)**: the denominator of the upper cube without `c` does not vanish on `H_c`. -/
theorem step0b (H : Hyp l e κ) (hl' : l' ≠ 0) (hK : Kills ρ (Lp l c)) (hC : FixC ρ) :
    ∃ d, d ≠ 0 ∧ Res ρ (Dz l' (τz l e κ) (opp c)) d := by
  have hk : dk l' (opp c) c = 0 := by fin_cases c <;> simp [dk, opp, upLow]
  rw [Dz_eq]
  refine ⟨_, fun h0 ↦ hl' ?_, res_E H hK hC hk⟩
  obtain ⟨hka, t, ht⟩ := onH H hK hC hk ((res_E H hK hC hk).congr rfl h0)
  have e2 := hka (upLow (opp c) 0)
  have e3 := hka (upLow (opp c) 1)
  have f1 := congrFun ht ((![5, 5, 6, 7] : Fin 4 → Fin 11) (opp c))
  have f2 := congrFun ht ((![6, 8, 8, 9] : Fin 4 → Fin 11) (opp c))
  have : l' 0 = 0 ∧ l' 1 = 0 ∧ l' 2 = 0 ∧ l' 3 = 0 := by
    fin_cases c <;> simp [dk, dlin, opp, upLow, cf, cubeForm] at e2 e3 f1 f2 <;> grind
  ext j; fin_cases j <;> simp [this]

theorem opp_opp (i : Fin 4) : opp (opp i) = i := by fin_cases i <;> rfl

/-- **Step 0 (a)**: no upper denominator vanishes. -/
theorem step0a (H : Hyp l e κ) (hl' : l' ≠ 0) (i : Fin 4) : Dz l' (τz l e κ) i ≠ 0 := by
  obtain ⟨j, hj⟩ := cf_ne H.hl (opp i)
  obtain ⟨d, hd, hD⟩ := step0b H hl' (kills_cf hj) (fixC_elim _ _)
  rw [opp_opp] at hD
  intro h0
  rw [h0] at hD
  exact hd (hD.unique (Res.zero _))

/-- All pairs of tops agree in cleared form. -/
theorem allPairs (H : Hyp l e κ) (hl' : l' ≠ 0) (h : PairCons (bRule l e κ) (bRule l' e' κ'))
    (i j : Fin 4) :
    Nz l' e' κ' (τz l e κ) i * Dz l' (τz l e κ) j = Nz l' e' κ' (τz l e κ) j * Dz l' (τz l e κ) i := by
  have hi := rel0 h (Lp_ne H) i
  have hj := rel0 h (Lp_ne H) j
  apply mul_right_cancel₀ (step0a H hl' 0)
  linear_combination Dz l' (τz l e κ) j * hi.symm - Dz l' (τz l e κ) i * hj.symm

/-! ## Step 1 -/

/-- `n_s` at the values of upper cube `i`. -/
def nn (l' : Fin 4 → K) (e' : Fin 3 → K) (κ' : Fin 2 → Fin 2 → K) (τ : Fin 4 → Fz K) (i : Fin 4)
    (s : Fin 8) : Fz K :=
  sv55 (ιz ∘ l') (ιz ∘ e') (fun a b ↦ ιz (κ' a b)) (update (uv τ i) s 1) -
    sv55 (ιz ∘ l') (ιz ∘ e') (fun a b ↦ ιz (κ' a b)) (update (uv τ i) s 0)

/-- The restricted values of upper cube `i`. -/
def ubar (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (ρ : Rz K →+* Rz K) (i : Fin 4) :
    Fin 8 → Fz K :=
  ![αz (ρ (X ((![1, 2, 3, 4] : Fin 4 → Fin 11) i))), αz (ρ (X ((![5, 5, 6, 7] : Fin 4 → Fin 11) i))),
    αz (ρ (X ((![6, 8, 8, 9] : Fin 4 → Fin 11) i))), αz (ρ (X ((![7, 9, 10, 10] : Fin 4 → Fin 11) i))),
    τb l e κ ρ (upLow i 0), τb l e κ ρ (upLow i 1), τb l e κ ρ (upLow i 2), 0]

theorem res_uv (H : Hyp l e κ) (hK : Kills ρ (Lp l c)) (i : Fin 4) (k : Fin 8)
    (h4 : k = 4 → upLow i 0 ≠ c) (h5 : k = 5 → upLow i 1 ≠ c) (h6 : k = 6 → upLow i 2 ≠ c) :
    Res ρ (uv (τz l e κ) i k) (ubar l e κ ρ i k) := by
  fin_cases k
  · exact Res.alg ρ _
  · exact Res.alg ρ _
  · exact Res.alg ρ _
  · exact Res.alg ρ _
  · exact res_τ H hK (h4 rfl)
  · exact res_τ H hK (h5 rfl)
  · exact res_τ H hK (h6 rfl)
  · exact Res.zero ρ

theorem res_sv (hC : FixC ρ) {v w : Fin 8 → Fz K} (hv : ∀ k, Res ρ (v k) (w k)) :
    Res ρ (sv55 (ιz ∘ l') (ιz ∘ e') (fun a b ↦ ιz (κ' a b)) v)
      (sv55 (ιz ∘ l') (ιz ∘ e') (fun a b ↦ ιz (κ' a b)) w) := by
  simp only [sv55, lin55, comp_apply]
  repeat' (first | apply Res.add | apply Res.sub | apply Res.mul | apply Res.neg | apply hv | apply res_ι hC)

theorem res_lin (hC : FixC ρ) {v w : Fin 8 → Fz K} (hv : ∀ k, Res ρ (v k) (w k)) :
    Res ρ (lin55 (ιz ∘ l') v) (lin55 (ιz ∘ l') w) := by
  simp only [lin55, comp_apply]
  repeat' (first | apply Res.add | apply Res.sub | apply Res.mul | apply Res.neg | apply hv | apply res_ι hC)

theorem res_update {v w : Fin 8 → Fz K} {s : Fin 8} (hv : ∀ k, k ≠ s → Res ρ (v k) (w k))
    {t : Fz K} (ht : Res ρ t t) (k : Fin 8) : Res ρ (update v s t k) (update w s t k) := by
  by_cases hk : k = s
  · subst hk; simpa using ht
  · simpa [hk] using hv k hk

/-- `λ′_s`. -/
def lamS (l' : Fin 4 → K) (s : Fin 8) : K := lin55 l' (Pi.single s 1)

theorem lin_single (l' : Fin 4 → K) (s : Fin 8) :
    lin55 (ιz ∘ l') (Pi.single s (1 : Fz K)) = ιz (lamS l' s) := by
  rw [lamS, map_lin55]
  congr 1
  funext k
  by_cases hk : k = s
  · subst hk; simp
  · simp [Pi.single_apply, hk]

/-- **Step 1 of Theorem 55.1**: if cube `c` is in slot `s` of upper cubes `i` and `i₂`, then
`n_s(w^i) = n_s(w^{i₂})` on `H_c`. -/
theorem step1 (H : Hyp l e κ) (hl' : l' ≠ 0) (hK : Kills ρ (Lp l c)) (hC : FixC ρ) {s : Fin 8}
    {i i₂ : Fin 4} (hi : uv (τz l e κ) i s = τz l e κ c) (hi₂ : uv (τz l e κ) i₂ s = τz l e κ c)
    (hv : ∀ k, k ≠ s → Res ρ (uv (τz l e κ) i k) (ubar l e κ ρ i k))
    (hv₂ : ∀ k, k ≠ s → Res ρ (uv (τz l e κ) i₂ k) (ubar l e κ ρ i₂ k))
    (hv4 : ∀ k, Res ρ (uv (τz l e κ) (opp c) k) (ubar l e κ ρ (opp c) k))
    (hrel : ∀ i j, Nz l' e' κ' (τz l e κ) i * Dz l' (τz l e κ) j =
      Nz l' e' κ' (τz l e κ) j * Dz l' (τz l e κ) i) :
    Res ρ (nn l' e' κ' (τz l e κ) i s - nn l' e' κ' (τz l e κ) i₂ s) 0 := by
  set τ := τz l e κ
  have hL := Lp_ne H c
  have hρL := kills_L hK
  have hρS := kills_S H hK
  have hn := (res_sv (l' := l') (e' := e') (κ' := κ') hC (res_update hv (res_one ρ))).sub
    (res_sv (l' := l') (e' := e') (κ' := κ') hC (res_update hv (Res.zero ρ)))
  have hn₂ := (res_sv (l' := l') (e' := e') (κ' := κ') hC (res_update hv₂ (res_one ρ))).sub
    (res_sv (l' := l') (e' := e') (κ' := κ') hC (res_update hv₂ (Res.zero ρ)))
  have hm := res_sv (l' := l') (e' := e') (κ' := κ') hC (res_update hv (Res.zero ρ))
  have hm₂ := res_sv (l' := l') (e' := e') (κ' := κ') hC (res_update hv₂ (Res.zero ρ))
  have hδ := res_lin (l' := l') hC (res_update hv (Res.zero ρ))
  have hδ₂ := res_lin (l' := l') hC (res_update hv₂ (Res.zero ρ))
  have hN : ∀ j, Nz l' e' κ' τ j = uv τ j s * nn l' e' κ' τ j s +
      sv55 (ιz ∘ l') (ιz ∘ e') (fun a b ↦ ιz (κ' a b)) (update (uv τ j) s 0) := fun j ↦ by
    rw [Nz, nn, sv55_affine _ _ _ (uv τ j) s]
  have hD : ∀ j, Dz l' τ j = ιz (lamS l' s) * uv τ j s + lin55 (ιz ∘ l') (update (uv τ j) s 0) :=
    fun j ↦ by rw [Dz, lin55_affine _ (uv τ j) s, lin_single]
  have hNi := hN i; have hNi₂ := hN i₂
  have hDi := hD i; have hDi₂ := hD i₂
  rw [hi] at hDi hNi; rw [hi₂] at hDi₂ hNi₂
  suffices hr : ∀ r r₂, Res ρ (nn l' e' κ' τ i s) r → Res ρ (nn l' e' κ' τ i₂ s) r₂ → r = r₂ by
    have := hn.sub hn₂
    rwa [hr _ _ hn hn₂, sub_self] at this
  intro r r₂ hr hr₂
  by_cases hlam : lamS l' s = 0
  · rw [hlam, map_zero, zero_mul, zero_add] at hDi hDi₂
    obtain ⟨d, hd, hD4⟩ := step0b (e := e) (κ := κ) H hl' hK hC
    have hN4 := res_sv (l' := l') (e' := e') (κ' := κ') hC hv4
    have z1 : r = 0 := by
      have h := hrel i (opp c)
      rw [hNi, hDi] at h
      exact Res.step1_zero hL hρL hρS hr hm hD4 hd hN4 hδ h
    have z2 : r₂ = 0 := by
      have h := hrel i₂ (opp c)
      rw [hNi₂, hDi₂] at h
      exact Res.step1_zero hL hρL hρS hr₂ hm₂ hD4 hd hN4 hδ₂ h
    rw [z1, z2]
  · have h := hrel i i₂
    rw [hNi, hNi₂, hDi, hDi₂] at h
    exact Res.step1_ne hL hρL hρS hr hr₂ hm hm₂ hδ hδ₂ (res_ι hC _)
      (fun h0 ↦ hlam (ιz.injective (by rw [h0, map_zero]))) h

end

end IntegrableSystems.CubeType.O2ConjS1.T55
