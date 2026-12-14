/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2Base

/-!
# O2 Direct-Proof Phase 3 — separated transport gives split rank `≤ 2` (lane P4, Lemma 6.2)

Pure polynomial algebra, no 4-cube.  Let `P ∈ K[X₀..X₇]` be irreducible, multiaffine, with
full support, and let `L ⊔ H = Fin 8` be a partition.  Suppose

  `P · S = A' · C' - B' · D'`

with `A', B' ∈ K[X_L]`, `C', D' ∈ K[X_H]`, `S ≠ 0` free of a variable `s ∈ L` for which the
Wronskian `A' ∂_s B' - ∂_s A' · B'` is nonzero.  Then `SplitRankLE2 L H P`.

Proof (`docs/conjectures/o2-direct-phase3.md` §6.2, in a point-free form):
1. No prime factor `p` of `S` involves both an `L`- and an `H`-variable: `p` divides
   `D' · W = ∂_s A' · R - A' · ∂_s R` and `C' · W`, and divides neither `W` nor `C'`, `D'`
   unless these vanish (degree count).
2. Hence `S = σ · τ` with `σ ∈ K[X_L]`, `τ ∈ K[X_H]` (induction on prime factors).
3. Specialising the `H`-variables at two points (`specAt`) expresses `A', B'` through
   `σ · P(·, t₁)`, `σ · P(·, t₂)`; this cancels `σ`.  The same step on the `L`-side cancels `τ`
   and gives `P = A C - B D` with `A, B, C, D` linear combinations of specialisations of `P`,
   hence multiaffine.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Degree helpers -/

private lemma not_dvd_of_mem_vars {p W : MvPolynomial (Fin 8) K} (hW : W ≠ 0) {v : Fin 8}
    (hv : v ∈ p.vars) (hvW : v ∉ W.vars) : ¬ p ∣ W := by
  rintro ⟨g, rfl⟩
  have hp0 : p ≠ 0 := fun h ↦ hW (by rw [h, zero_mul])
  have hg0 : g ≠ 0 := fun h ↦ hW (by rw [h, mul_zero])
  have h1 := mem_vars_iff_degreeOf_ne_zero.mp hv
  have h2 : (p * g).degreeOf v = 0 := by
    by_contra h; exact hvW (mem_vars_iff_degreeOf_ne_zero.mpr h)
  rw [degreeOf_mul_eq_add hp0 hg0] at h2
  omega

private lemma vars_subset_of_dvd {p S : MvPolynomial (Fin 8) K} (hS : S ≠ 0) (h : p ∣ S) :
    p.vars ⊆ S.vars := by
  obtain ⟨g, rfl⟩ := h
  have hp0 : p ≠ 0 := fun h ↦ hS (by rw [h, zero_mul])
  have hg0 : g ≠ 0 := fun h ↦ hS (by rw [h, mul_zero])
  intro v hv
  apply mem_vars_iff_degreeOf_ne_zero.mpr
  rw [degreeOf_mul_eq_add hp0 hg0]
  have := mem_vars_iff_degreeOf_ne_zero.mp hv
  omega

private lemma eq_zero_of_dvd {p W : MvPolynomial (Fin 8) K} {v : Fin 8}
    (hv : v ∈ p.vars) (hvW : v ∉ W.vars) (h : p ∣ W) : W = 0 := by
  by_contra hW; exact not_dvd_of_mem_vars hW hv hvW h

private lemma vMul {A B : MvPolynomial (Fin 8) K} {L : Finset (Fin 8)}
    (hA : A.vars ⊆ L) (hB : B.vars ⊆ L) : (A * B).vars ⊆ L :=
  (vars_mul A B).trans (Finset.union_subset hA hB)

private lemma vAdd {A B : MvPolynomial (Fin 8) K} {L : Finset (Fin 8)}
    (hA : A.vars ⊆ L) (hB : B.vars ⊆ L) : (A + B).vars ⊆ L :=
  (vars_add_subset A B).trans (Finset.union_subset hA hB)

private lemma vSub {A B : MvPolynomial (Fin 8) K} {L : Finset (Fin 8)}
    (hA : A.vars ⊆ L) (hB : B.vars ⊆ L) : (A - B).vars ⊆ L :=
  fun _ hv ↦ Finset.union_subset hA hB (MvPolynomial.vars_sub_subset (p := A) (q := B) hv)

private lemma vars_C_subset (c : K) (L : Finset (Fin 8)) : (C c : MvPolynomial (Fin 8) K).vars ⊆ L := by
  rw [vars_C]; exact Finset.empty_subset _

private lemma vars_pderiv_subset' {A : MvPolynomial (Fin 8) K} {L : Finset (Fin 8)} (s : Fin 8)
    (hA : A.vars ⊆ L) : (pderiv s A).vars ⊆ L :=
  (vars_pderiv_subset s A).trans hA

private lemma polyMA_add' {A B : MvPolynomial (Fin 8) K} (hA : PolyMA A) (hB : PolyMA B) :
    PolyMA (A + B) := fun v ↦ (degreeOf_add_le v A B).trans (max_le (hA v) (hB v))

private lemma polyMA_C_mul' {A : MvPolynomial (Fin 8) K} (hA : PolyMA A) (c : K) :
    PolyMA (C c * A) := fun w ↦
  (degreeOf_mul_le w _ _).trans (by rw [degreeOf_C, zero_add]; exact hA w)

/-! ## §2. Rank one is impossible -/

/-- A prime `P` with a variable outside `L` and one outside `H` divides no product
`E · F` with `E ∈ K[X_L]`, `F ∈ K[X_H]` unless the product vanishes. -/
private lemma eq_zero_of_dvd_mul {P E F : MvPolynomial (Fin 8) K} (hP : Prime P)
    {L H : Finset (Fin 8)} {a b : Fin 8} (ha : a ∈ P.vars) (haL : a ∉ L) (hb : b ∈ P.vars)
    (hbH : b ∉ H) (hE : E.vars ⊆ L) (hF : F.vars ⊆ H) (h : P ∣ E * F) : E = 0 ∨ F = 0 := by
  rcases hP.dvd_or_dvd h with h | h
  · exact Or.inl (eq_zero_of_dvd ha (fun hm ↦ haL (hE hm)) h)
  · exact Or.inr (eq_zero_of_dvd hb (fun hm ↦ hbH (hF hm)) h)

/-! ## §3. No mixed prime factor -/

private lemma prime_factor_one_sided {P S A' B' C' D' : MvPolynomial (Fin 8) K}
    (hP0 : P ≠ 0) {L H : Finset (Fin 8)} (hcov : ∀ v, v ∈ L ∨ v ∈ H) (hdisj : Disjoint L H)
    (hS0 : S ≠ 0) (hA : A'.vars ⊆ L) (hB : B'.vars ⊆ L) (hC : C'.vars ⊆ H) (hD : D'.vars ⊆ H)
    {s : Fin 8} (hsL : s ∈ L) (hsS : s ∉ S.vars)
    (hW : A' * pderiv s B' - pderiv s A' * B' ≠ 0)
    (heq : P * S = A' * C' - B' * D') {p : MvPolynomial (Fin 8) K} (hp : Prime p) (hpS : p ∣ S) :
    p.vars ⊆ L ∨ p.vars ⊆ H := by
  by_contra hcon
  rw [not_or, Finset.not_subset, Finset.not_subset] at hcon
  obtain ⟨⟨a, ha, haL⟩, ⟨b, hb, hbH⟩⟩ := hcon
  have hsH : s ∉ H := Finset.disjoint_left.mp hdisj hsL
  have hdC : pderiv s C' = 0 := pderiv_eq_zero_of_notMem_vars (fun h ↦ hsH (hC h))
  have hdD : pderiv s D' = 0 := pderiv_eq_zero_of_notMem_vars (fun h ↦ hsH (hD h))
  have hdS : pderiv s S = 0 := pderiv_eq_zero_of_notMem_vars hsS
  set R := A' * C' - B' * D' with hR
  have hpR : p ∣ R := heq ▸ dvd_mul_of_dvd_right hpS P
  have hdR : pderiv s R = pderiv s P * S := by
    rw [← heq, Derivation.leibniz, hdS, smul_zero, zero_add, smul_eq_mul, mul_comm]
  have hpdR : p ∣ pderiv s R := hdR ▸ dvd_mul_of_dvd_right hpS _
  have hdR' : pderiv s R = pderiv s A' * C' - pderiv s B' * D' := by
    rw [hR, map_sub, Derivation.leibniz, Derivation.leibniz, hdC, hdD]
    simp only [smul_zero, zero_add, smul_eq_mul]; ring
  have hDW : D' * (A' * pderiv s B' - pderiv s A' * B') = pderiv s A' * R - A' * pderiv s R := by
    rw [hdR', hR]; ring
  have hCW : C' * (A' * pderiv s B' - pderiv s A' * B') = pderiv s B' * R - B' * pderiv s R := by
    rw [hdR', hR]; ring
  have haH : a ∈ H := (hcov a).resolve_left haL
  have hbL : b ∈ L := (hcov b).resolve_right hbH
  have hWL : (A' * pderiv s B' - pderiv s A' * B').vars ⊆ L :=
    vSub (vMul hA (vars_pderiv_subset' s hB))
      (vMul (vars_pderiv_subset' s hA) hB)
  have hpW : ¬ p ∣ (A' * pderiv s B' - pderiv s A' * B') :=
    not_dvd_of_mem_vars hW ha (fun h ↦ Finset.disjoint_left.mp hdisj (hWL h) haH)
  have hpD : p ∣ D' := by
    have : p ∣ D' * (A' * pderiv s B' - pderiv s A' * B') :=
      hDW ▸ dvd_sub (dvd_mul_of_dvd_right hpR _) (dvd_mul_of_dvd_right hpdR _)
    exact (hp.dvd_or_dvd this).resolve_right hpW
  have hpC : p ∣ C' := by
    have : p ∣ C' * (A' * pderiv s B' - pderiv s A' * B') :=
      hCW ▸ dvd_sub (dvd_mul_of_dvd_right hpR _) (dvd_mul_of_dvd_right hpdR _)
    exact (hp.dvd_or_dvd this).resolve_right hpW
  have hbH' : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ H → b ∉ Q.vars := fun Q hQ h ↦ hbH (hQ h)
  have hC0 : C' = 0 := eq_zero_of_dvd hb (hbH' C' hC) hpC
  have hD0 : D' = 0 := eq_zero_of_dvd hb (hbH' D' hD) hpD
  rw [hR, hC0, hD0] at heq
  simp only [mul_zero, sub_zero] at heq
  exact (mul_ne_zero hP0 hS0) heq

/-! ## §4. Splitting `S` -/

private lemma split_of_one_sided {L H : Finset (Fin 8)} (S : MvPolynomial (Fin 8) K)
    (hS0 : S ≠ 0) (hone : ∀ p, Prime p → p ∣ S → p.vars ⊆ L ∨ p.vars ⊆ H) :
    ∃ σ τ : MvPolynomial (Fin 8) K, σ.vars ⊆ L ∧ τ.vars ⊆ H ∧ S = σ * τ := by
  induction S using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hS0
  | h₂ x hx =>
    refine ⟨x, 1, ?_, ?_, (mul_one x).symm⟩
    · rw [vars_eq_empty_of_isUnit hx]; exact Finset.empty_subset _
    · rw [vars_one]; exact Finset.empty_subset _
  | h₃ a p ha hp ih =>
    obtain ⟨σ, τ, hσ, hτ, rfl⟩ := ih ha fun q hq hqa ↦ hone q hq (dvd_mul_of_dvd_right hqa p)
    rcases hone p hp (dvd_mul_right p _) with h | h
    · exact ⟨p * σ, τ, vMul h hσ, hτ, by ring⟩
    · exact ⟨σ, p * τ, hσ, vMul h hτ, by ring⟩

/-! ## §5. Partial specialisation -/

/-- Specialise the variables in `H` at the point `x`, keeping the others. -/
private def specAt (H : Finset (Fin 8)) (x : Fin 8 → K) :
    MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
  aeval fun v ↦ if v ∈ H then C (x v) else X v

private lemma vars_specAt_subset (H : Finset (Fin 8)) (x : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) :
    (specAt H x Q).vars ⊆ Q.vars \ H := by
  classical
  rw [specAt, aeval_eq_bind₁]
  refine (vars_bind₁ _ Q).trans ?_
  intro v hv
  obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
  by_cases hiH : i ∈ H
  · simp [hiH, vars_C] at hvi
  · simp only [hiH, if_false, vars_X, Finset.mem_singleton] at hvi
    subst hvi
    exact Finset.mem_sdiff.mpr ⟨hi, hiH⟩

private lemma specAt_of_vars_disj {H L : Finset (Fin 8)} (hdisj : Disjoint L H) (x : Fin 8 → K)
    {Q : MvPolynomial (Fin 8) K} (hQ : Q.vars ⊆ L) : specAt H x Q = Q := by
  rw [specAt]
  conv_rhs => rw [← aeval_X_left_apply (R := K) Q]
  refine aeval_congr_vars fun v hv ↦ ?_
  have : v ∉ H := Finset.disjoint_left.mp hdisj (hQ hv)
  simp [this]

private lemma aeval_C_comp_eq (x : Fin 8 → K) (Q : MvPolynomial (Fin 8) K) :
    aeval (fun v ↦ (C (x v) : MvPolynomial (Fin 8) K)) Q = C (MvPolynomial.eval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s ih => simp only [map_mul, aeval_X, eval_X, ih]

private lemma specAt_of_vars_sub {H : Finset (Fin 8)} (x : Fin 8 → K)
    {Q : MvPolynomial (Fin 8) K} (hQ : Q.vars ⊆ H) :
    specAt H x Q = C (MvPolynomial.eval x Q) := by
  rw [specAt, ← aeval_C_comp_eq]
  exact aeval_congr_vars fun v hv ↦ by simp [hQ hv]

private lemma polyMA_specAt {H : Finset (Fin 8)} (x : Fin 8 → K) {Q : MvPolynomial (Fin 8) K}
    (hQ : PolyMA Q) : PolyMA (specAt H x Q) := by
  classical
  intro v
  by_cases hvH : v ∈ H
  · have : v ∉ (specAt H x Q).vars := fun h ↦
      (Finset.mem_sdiff.mp (vars_specAt_subset H x Q h)).2 hvH
    have h0 : (specAt H x Q).degreeOf v = 0 := by
      by_contra h; exact this (mem_vars_iff_degreeOf_ne_zero.mpr h)
    omega
  · have hsplit := eq_pderiv_mul_X_add_of_deg_le_one (hQ v)
    have hfree : ∀ R : MvPolynomial (Fin 8) K, v ∉ R.vars → (specAt H x R).degreeOf v = 0 := by
      intro R hR
      by_contra h
      exact hR (Finset.mem_sdiff.mp
        (vars_specAt_subset H x R (mem_vars_iff_degreeOf_ne_zero.mpr h))).1
    have hX : specAt H x (X v) = X v := by simp [specAt, hvH]
    rw [hsplit, map_add, map_mul, hX]
    refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le v _ _).trans ?_
      rw [hfree _ (notMem_vars_pderiv_of_deg_le_one (hQ v)), degreeOf_X]
      simp
    · rw [hfree _ (notMem_vars_evalVarZero v Q)]; omega

private lemma exists_eval_ne_zero [Infinite K] {F : MvPolynomial (Fin 8) K} (hF : F ≠ 0) :
    ∃ x : Fin 8 → K, MvPolynomial.eval x F ≠ 0 := by
  by_contra h
  push_neg at h
  exact hF (MvPolynomial.funext fun x ↦ by rw [h x, map_zero])

/-! ## §6. The half step -/

/-- One half of the cancellation: from `P σ τ = A'C' - B'D'` (`σ` on the `L`-side, `τ` on the
`H`-side), `σ` cancels, at the price of replacing `A', B'` by two specialisations of `P` on the
`H`-variables and `C', D'` by `K`-linear combinations of `C', D'`. -/
private lemma half_step [Infinite K] {P σ τ A' B' C' D' : MvPolynomial (Fin 8) K}
    (hP : Prime P) {L H : Finset (Fin 8)} (hdisj : Disjoint L H)
    {a b : Fin 8} (ha : a ∈ P.vars) (haL : a ∉ L) (hb : b ∈ P.vars) (hbH : b ∉ H)
    (hσ0 : σ ≠ 0) (hτ0 : τ ≠ 0) (hσ : σ.vars ⊆ L) (hτ : τ.vars ⊆ H)
    (hA : A'.vars ⊆ L) (hB : B'.vars ⊆ L) (hC : C'.vars ⊆ H) (hD : D'.vars ⊆ H)
    (heq : P * σ * τ = A' * C' - B' * D') :
    ∃ (x1 x2 : Fin 8 → K) (Δ α β γ δ : K), Δ ≠ 0 ∧
      P * (C Δ * τ) = specAt H x1 P * (C α * C' + C β * D') -
        specAt H x2 P * (C γ * C' + C δ * D') := by
  classical
  have hP0 : P ≠ 0 := hP.ne_zero
  have hR0 : A' * C' - B' * D' ≠ 0 := heq ▸ mul_ne_zero (mul_ne_zero hP0 hσ0) hτ0
  have hPR : P ∣ A' * C' - B' * D' := heq ▸ (dvd_mul_right P σ).mul_right τ
  -- Step 1: a point `x1` with `τ(x1) ≠ 0` and `(C'(x1), D'(x1)) ≠ 0`.
  have hCD : C' ≠ 0 ∨ D' ≠ 0 := by
    by_contra h; push_neg at h; apply hR0; rw [h.1, h.2]; ring
  obtain ⟨x1, hx1⟩ : ∃ x1 : Fin 8 → K, MvPolynomial.eval x1 τ ≠ 0 ∧
      (MvPolynomial.eval x1 C' ≠ 0 ∨ MvPolynomial.eval x1 D' ≠ 0) := by
    rcases hCD with h | h
    · obtain ⟨x, hx⟩ := exists_eval_ne_zero (mul_ne_zero hτ0 h)
      rw [map_mul] at hx
      exact ⟨x, left_ne_zero_of_mul hx, Or.inl (right_ne_zero_of_mul hx)⟩
    · obtain ⟨x, hx⟩ := exists_eval_ne_zero (mul_ne_zero hτ0 h)
      rw [map_mul] at hx
      exact ⟨x, left_ne_zero_of_mul hx, Or.inr (right_ne_zero_of_mul hx)⟩
  set c1 := MvPolynomial.eval x1 C'
  set d1 := MvPolynomial.eval x1 D'
  set t1 := MvPolynomial.eval x1 τ
  -- Step 2: `d1 C' - c1 D' ≠ 0` (rank-one exclusion).
  have hG : C d1 * C' - C c1 * D' ≠ 0 := by
    intro hG
    have hrel : C d1 * C' = C c1 * D' := sub_eq_zero.mp hG
    rcases eq_or_ne d1 0 with hd1 | hd1
    · have hc1 : c1 ≠ 0 := hx1.2.resolve_right (by rw [not_not]; exact hd1)
      have hD0 : D' = 0 := by
        rw [hd1, map_zero, zero_mul] at hrel
        exact (mul_eq_zero.mp hrel.symm).resolve_left (by simpa using hc1)
      rw [hD0, mul_zero, sub_zero] at hPR hR0
      rcases eq_zero_of_dvd_mul hP ha haL hb hbH hA hC hPR with h | h
      · exact hR0 (by rw [h, zero_mul])
      · exact hR0 (by rw [h, mul_zero])
    · have hkey : C d1 * (A' * C' - B' * D') = (C c1 * A' - C d1 * B') * D' := by
        linear_combination A' * hrel
      have hdvd : P ∣ (C c1 * A' - C d1 * B') * D' := hkey ▸ dvd_mul_of_dvd_right hPR _
      rcases eq_zero_of_dvd_mul hP ha haL hb hbH
          (vSub (vMul (vars_C_subset _ _) hA)
            (vMul (vars_C_subset _ _) hB)) hD hdvd with h | h
      · have : C d1 * (A' * C' - B' * D') = 0 := by rw [hkey, h, zero_mul]
        exact hR0 ((mul_eq_zero.mp this).resolve_left (by simpa using hd1))
      · have hC0 : C' = 0 := by
          rw [h, mul_zero] at hrel
          exact (mul_eq_zero.mp hrel).resolve_left (by simpa using hd1)
        exact hR0 (by rw [hC0, h]; ring)
  obtain ⟨x2, hx2⟩ := exists_eval_ne_zero (mul_ne_zero hτ0 hG)
  rw [map_mul] at hx2
  set c2 := MvPolynomial.eval x2 C'
  set d2 := MvPolynomial.eval x2 D'
  set t2 := MvPolynomial.eval x2 τ
  have ht2 : t2 ≠ 0 := left_ne_zero_of_mul hx2
  have hΔ' : d1 * c2 - c1 * d2 ≠ 0 := by
    have := right_ne_zero_of_mul hx2
    simpa [map_sub, map_mul, eval_C] using this
  -- Step 3: specialise.
  have hspec : ∀ x : Fin 8 → K, specAt H x P * σ * C (MvPolynomial.eval x τ) =
      A' * C (MvPolynomial.eval x C') - B' * C (MvPolynomial.eval x D') := by
    intro x
    have := congrArg (specAt H x) heq
    simp only [map_mul, map_sub] at this
    rwa [specAt_of_vars_disj hdisj x hσ, specAt_of_vars_sub x hτ, specAt_of_vars_disj hdisj x hA,
      specAt_of_vars_disj hdisj x hB, specAt_of_vars_sub x hC, specAt_of_vars_sub x hD] at this
  have e1 : specAt H x1 P * σ * C t1 = A' * C c1 - B' * C d1 := hspec x1
  have e2 : specAt H x2 P * σ * C t2 = A' * C c2 - B' * C d2 := hspec x2
  set Δ := d1 * c2 - c1 * d2
  refine ⟨x1, x2, Δ, -(d2 * t1), c2 * t1, -(d1 * t2), c1 * t2, hΔ', ?_⟩
  -- `A' Δ = σ (d1 t2 P2 - d2 t1 P1)` and `B' Δ = σ (c1 t2 P2 - c2 t1 P1)`.
  have hAΔ : A' * C Δ = σ * (C (d1 * t2) * specAt H x2 P - C (d2 * t1) * specAt H x1 P) := by
    simp only [Δ, map_sub, map_mul]
    linear_combination (C d2) * e1 - (C d1) * e2
  have hBΔ : B' * C Δ = σ * (C (c1 * t2) * specAt H x2 P - C (c2 * t1) * specAt H x1 P) := by
    simp only [Δ, map_sub, map_mul]
    linear_combination (C c2) * e1 - (C c1) * e2
  have hmain : σ * (P * (C Δ * τ)) = σ * (specAt H x1 P * (C (-(d2 * t1)) * C' + C (c2 * t1) * D') -
      specAt H x2 P * (C (-(d1 * t2)) * C' + C (c1 * t2) * D')) := by
    have : σ * (P * (C Δ * τ)) = (A' * C Δ) * C' - (B' * C Δ) * D' := by
      linear_combination (C Δ) * heq
    rw [this, hAΔ, hBΔ]
    simp only [map_neg, map_mul]; ring
  exact mul_left_cancel₀ hσ0 hmain

/-! ## §7. Main theorem -/

/-- **Separated transport gives split rank `≤ 2`** (Lemma 6.2).  If
`P · S = A' C' - B' D'` with `A', B' ∈ K[X_L]`, `C', D' ∈ K[X_H]`, `S ≠ 0` free of some `s ∈ L`
with nonzero Wronskian `A' ∂_s B' - ∂_s A' · B'`, then `SplitRankLE2 L H P`. -/
theorem splitRankLE2_of_mul_eq_sub [Infinite K] {P S A' B' C' D' : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    {L H : Finset (Fin 8)} (hcov : ∀ v, v ∈ L ∨ v ∈ H) (hdisj : Disjoint L H)
    (hLne : L.Nonempty) (hHne : H.Nonempty)
    (hS0 : S ≠ 0) (hA : A'.vars ⊆ L) (hB : B'.vars ⊆ L) (hC : C'.vars ⊆ H) (hD : D'.vars ⊆ H)
    {s : Fin 8} (hsL : s ∈ L) (hsS : s ∉ S.vars)
    (hW : A' * pderiv s B' - pderiv s A' * B' ≠ 0)
    (heq : P * S = A' * C' - B' * D') : SplitRankLE2 L H P := by
  classical
  have hP : Prime P := hirr.prime
  have hP0 : P ≠ 0 := hP.ne_zero
  obtain ⟨a, haH⟩ := hHne
  obtain ⟨b, hbL⟩ := hLne
  have ha : a ∈ P.vars := hvars ▸ Finset.mem_univ a
  have hb : b ∈ P.vars := hvars ▸ Finset.mem_univ b
  have haL : a ∉ L := fun h ↦ Finset.disjoint_left.mp hdisj h haH
  have hbH : b ∉ H := Finset.disjoint_left.mp hdisj hbL
  obtain ⟨σ, τ, hσ, hτ, rfl⟩ := split_of_one_sided S hS0 fun p hp hpS ↦
    prime_factor_one_sided hP0 hcov hdisj hS0 hA hB hC hD hsL hsS hW heq hp hpS
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul hS0
  have hτ0 : τ ≠ 0 := right_ne_zero_of_mul hS0
  -- First half: cancel `σ`.
  obtain ⟨x1, x2, Δ, α, β, γ, δ, hΔ, h1⟩ :=
    half_step hP hdisj ha haL hb hbH hσ0 hτ0 hσ hτ hA hB hC hD (by rw [← mul_assoc] at heq; exact heq)
  -- Second half (roles of `L`, `H` exchanged): cancel `C Δ * τ`.
  set P1 := specAt H x1 P
  set P2 := specAt H x2 P
  have hP1 : P1.vars ⊆ L := fun v hv ↦ by
    have := Finset.mem_sdiff.mp (vars_specAt_subset H x1 P hv)
    exact (hcov v).resolve_right this.2
  have hP2 : P2.vars ⊆ L := fun v hv ↦ by
    have := Finset.mem_sdiff.mp (vars_specAt_subset H x2 P hv)
    exact (hcov v).resolve_right this.2
  have hG1 : (C α * C' + C β * D').vars ⊆ H :=
    vAdd (vMul (vars_C_subset _ _) hC) (vMul (vars_C_subset _ _) hD)
  have hG2 : (C γ * C' + C δ * D').vars ⊆ H :=
    vAdd (vMul (vars_C_subset _ _) hC) (vMul (vars_C_subset _ _) hD)
  have hτ' : (C Δ * τ).vars ⊆ H := vMul (vars_C_subset _ _) hτ
  have hτ'0 : C Δ * τ ≠ 0 := mul_ne_zero (by simpa using hΔ) hτ0
  obtain ⟨y1, y2, Δ', α', β', γ', δ', hΔ', h2⟩ :=
    half_step hP hdisj.symm hb hbH ha haL hτ'0 one_ne_zero hτ' (by rw [vars_one]; exact Finset.empty_subset _)
      hG1 hG2 hP1 hP2 (by rw [mul_one, h1]; ring)
  -- Assemble.
  refine ⟨C Δ'⁻¹ * (C α' * P1 + C β' * P2), C Δ'⁻¹ * (C γ' * P1 + C δ' * P2),
    specAt L y1 P, specAt L y2 P, ?_, ?_, polyMA_specAt y1 hMA, polyMA_specAt y2 hMA, ?_, ?_, ?_, ?_, ?_⟩
  · exact polyMA_C_mul' (polyMA_add' (polyMA_C_mul' (polyMA_specAt x1 hMA) _)
      (polyMA_C_mul' (polyMA_specAt x2 hMA) _)) _
  · exact polyMA_C_mul' (polyMA_add' (polyMA_C_mul' (polyMA_specAt x1 hMA) _)
      (polyMA_C_mul' (polyMA_specAt x2 hMA) _)) _
  · exact vMul (vars_C_subset _ _)
      (vAdd (vMul (vars_C_subset _ _) hP1) (vMul (vars_C_subset _ _) hP2))
  · exact vMul (vars_C_subset _ _)
      (vAdd (vMul (vars_C_subset _ _) hP1) (vMul (vars_C_subset _ _) hP2))
  · intro v hv
    exact (hcov v).resolve_left (Finset.mem_sdiff.mp (vars_specAt_subset L y1 P hv)).2
  · intro v hv
    exact (hcov v).resolve_left (Finset.mem_sdiff.mp (vars_specAt_subset L y2 P hv)).2
  · have hΔC : (C Δ' : MvPolynomial (Fin 8) K) * C Δ'⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hΔ', map_one]
    calc P = P * (C Δ' * C Δ'⁻¹) := by rw [hΔC, mul_one]
      _ = (P * (C Δ' * 1)) * C Δ'⁻¹ := by ring
      _ = _ := by rw [h2]; ring

end

end IntegrableSystems.CubeType.O2DirectPhase3
