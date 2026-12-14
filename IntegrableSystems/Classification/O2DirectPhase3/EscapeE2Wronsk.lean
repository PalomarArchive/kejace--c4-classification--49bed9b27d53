/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Branches

/-!
# O2 Direct-Proof Phase 3 — the dichotomy from the cocycle Wronskian identities (lane P4)

`docs/conjectures/o2-direct-phase3.md` §6.8, step 4 (pure algebra, no 4-cube).

Six variables `(q₀, q₁, p₀, p₁, u, v)` (`Fin 6`).  `M(q; w)` is `M` at `(q₀, q₁, u, v)`
(`rename cocWq`), `M(p; w)` at `(p₀, p₁, u, v)` (`rename cocWp`), and the transport quotient is
`B°(q, p; w) = adj(M(p; w))ᵀ · M(q; w)ᵀ` (`cocB`).  The cocycle argument of §6.3–§6.4 (on the
4-cube) yields the identities `CocycleWronsk`: for all entries `B_ij, B_kl` of `B°`,

  `W₃(p) · Wr_u(B_ij, B_kl) - W₂(p) · Wr_v(B_ij, B_kl) = 0` and the same with `q` for `p`,

where `Wr_u(f, g) = ∂_u f · g - f · ∂_u g`.  Proved here (`sepTransport_or_baseFree`):

* if `Δ = W₂(p) W₃(q) - W₃(p) W₂(q) = 0`, specialising `q` gives `BaseFreeSlope`;
* otherwise all `u`- and `v`-Wronskians vanish, so the entries of `B°` are proportional with
  ratios free of `w` (characteristic 0), and specialising `p` gives `SepTransport`.

The `q`-half of the identities follows from the `p`-half by the swap `p ↔ q`, which sends `B°` to
`adj B°` (`cocycleWronsk_of_P`).  Hence the orbit-1 and orbit-3 dichotomies reduce to the exact
Props `E2Orbit1Wronsk`, `E2Orbit3Wronsk` (`CocycleWronskP`: the 4-cube cocycle part).

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. The six-variable setting -/

/-- `(Y₀, Y₁, Y₂, Y₃) ↦ (q₀, q₁, u, v)`. -/
def cocWq : Fin 4 → Fin 6 := ![0, 1, 4, 5]
/-- `(Y₀, Y₁, Y₂, Y₃) ↦ (p₀, p₁, u, v)`. -/
def cocWp : Fin 4 → Fin 6 := ![2, 3, 4, 5]

/-- The matrix `M = [[aM, bM], [cM, dM]]`. -/
def matM (aM bM cM dM : MvPolynomial (Fin 4) K) : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K :=
  ![![aM, bM], ![cM, dM]]

/-- Entries of `B°(q, p; w) = adj(M(p; w))ᵀ · M(q; w)ᵀ`. -/
def cocB (aM bM cM dM : MvPolynomial (Fin 4) K) : Fin 2 → Fin 2 → MvPolynomial (Fin 6) K :=
  ![![rename cocWp dM * rename cocWq aM - rename cocWp cM * rename cocWq bM,
      rename cocWp dM * rename cocWq cM - rename cocWp cM * rename cocWq dM],
    ![rename cocWp aM * rename cocWq bM - rename cocWp bM * rename cocWq aM,
      rename cocWp aM * rename cocWq dM - rename cocWp bM * rename cocWq cM]]

/-- Wronskian in the variable `u`. -/
def wr6 (u : Fin 6) (f g : MvPolynomial (Fin 6) K) : MvPolynomial (Fin 6) K :=
  pderiv u f * g - f * pderiv u g

/-- `W₂ = ∂₂N₀ · D₀ - N₀ · ∂₂D₀`. -/
def e2W2 (N0 D0 : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  pderiv 2 N0 * D0 - N0 * pderiv 2 D0

/-- `W₃ = ∂₃N₀ · D₀ - N₀ · ∂₃D₀`. -/
def e2W3 (N0 D0 : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  pderiv 3 N0 * D0 - N0 * pderiv 3 D0

/-- **The cocycle Wronskian identities** (output of §6.3–§6.4 / §6.8 steps 1–3). -/
def CocycleWronsk (N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K) : Prop :=
  ∀ i j k l : Fin 2,
    rename cocWp (e2W3 N0 D0) * wr6 4 (cocB aM bM cM dM i j) (cocB aM bM cM dM k l) -
        rename cocWp (e2W2 N0 D0) * wr6 5 (cocB aM bM cM dM i j) (cocB aM bM cM dM k l) = 0 ∧
    rename cocWq (e2W3 N0 D0) * wr6 4 (cocB aM bM cM dM i j) (cocB aM bM cM dM k l) -
        rename cocWq (e2W2 N0 D0) * wr6 5 (cocB aM bM cM dM i j) (cocB aM bM cM dM k l) = 0

/-- **The `p`-half of the cocycle Wronskian identities** (`D_p` kills the ratios of `B°`); the
`q`-half follows by the swap `p ↔ q` (`cocycleWronsk_of_P`). -/
def CocycleWronskP (N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K) : Prop :=
  ∀ i j k l : Fin 2,
    rename cocWp (e2W3 N0 D0) * wr6 4 (cocB aM bM cM dM i j) (cocB aM bM cM dM k l) -
        rename cocWp (e2W2 N0 D0) * wr6 5 (cocB aM bM cM dM i j) (cocB aM bM cM dM k l) = 0

/-! ## §2. Helpers -/

private lemma cocWq_injective : Injective cocWq := by decide
private lemma cocWp_injective : Injective cocWp := by decide

private lemma rename_ne_zero6 {f : Fin 4 → Fin 6} (hf : Injective f) {Q : MvPolynomial (Fin 4) K}
    (hQ : Q ≠ 0) : rename f Q ≠ 0 := fun h ↦
  hQ (rename_injective f hf (h.trans (map_zero _).symm))

/-- A nonzero polynomial stays nonzero under a specialisation of two of the six variables at a
suitable point. -/
private lemma exists_spec_ne_zero [Infinite K] (g : K → K → Fin 6 → MvPolynomial (Fin 4) K)
    (y : (Fin 6 → K) → Fin 4 → K) (i0 i1 : Fin 6)
    (hg : ∀ x : Fin 6 → K, (fun i ↦ MvPolynomial.eval (y x) (g (x i0) (x i1) i)) = x)
    {F : MvPolynomial (Fin 6) K} (hF : F ≠ 0) : ∃ a b : K, aeval (g a b) F ≠ 0 := by
  by_contra h
  push_neg at h
  apply hF
  refine MvPolynomial.funext fun x ↦ ?_
  have := congrArg (MvPolynomial.eval (y x)) (h (x i0) (x i1))
  rw [eval_aeval_eq, hg x, map_zero] at this
  rw [this, map_zero]

/-- Specialise `q` at `(a, b)`; `(p, u, v) ↦ (Y₀, Y₁, Y₂, Y₃)`. -/
private def specQ (a b : K) : Fin 6 → MvPolynomial (Fin 4) K := ![C a, C b, X 0, X 1, X 2, X 3]

/-- Specialise `p` at `(a, b)`; `(q, u, v) ↦ (Y₀, Y₁, Y₂, Y₃)`. -/
private def specP (a b : K) : Fin 6 → MvPolynomial (Fin 4) K := ![X 0, X 1, C a, C b, X 2, X 3]

private lemma aeval_X_four (Q : MvPolynomial (Fin 4) K) :
    aeval (fun i : Fin 4 ↦ (X i : MvPolynomial (Fin 4) K)) Q = Q := aeval_X_left_apply Q

private lemma specQ_cocWp (a b : K) (Q : MvPolynomial (Fin 4) K) : aeval (specQ a b) (rename cocWp Q) = Q := by
  rw [aeval_rename]
  conv_rhs => rw [← aeval_X_four Q]
  refine congrArg (fun f ↦ aeval f Q) ?_; funext i; fin_cases i <;> rfl

private lemma specP_cocWq (a b : K) (Q : MvPolynomial (Fin 4) K) : aeval (specP a b) (rename cocWq Q) = Q := by
  rw [aeval_rename]
  conv_rhs => rw [← aeval_X_four Q]
  refine congrArg (fun f ↦ aeval f Q) ?_; funext i; fin_cases i <;> rfl

private lemma specQ_cocWq (a b : K) (Q : MvPolynomial (Fin 4) K) :
    aeval (specQ a b) (rename cocWq Q) = aeval ![C a, C b, X 2, X 3] Q := by
  rw [aeval_rename]; refine congrArg (fun f ↦ aeval f Q) ?_; funext i; fin_cases i <;> rfl

private lemma specP_cocWp (a b : K) (Q : MvPolynomial (Fin 4) K) :
    aeval (specP a b) (rename cocWp Q) = aeval ![C a, C b, X 2, X 3] Q := by
  rw [aeval_rename]; refine congrArg (fun f ↦ aeval f Q) ?_; funext i; fin_cases i <;> rfl

private lemma exists_specQ_ne_zero [Infinite K] {F : MvPolynomial (Fin 6) K} (hF : F ≠ 0) :
    ∃ a b : K, aeval (specQ a b) F ≠ 0 :=
  exists_spec_ne_zero specQ (fun x ↦ ![x 2, x 3, x 4, x 5]) 0 1
    (fun x ↦ by funext i; fin_cases i <;> simp [specQ]) hF

private lemma exists_specP_ne_zero [Infinite K] {F : MvPolynomial (Fin 6) K} (hF : F ≠ 0) :
    ∃ a b : K, aeval (specP a b) F ≠ 0 :=
  exists_spec_ne_zero specP (fun x ↦ ![x 0, x 1, x 4, x 5]) 2 3
    (fun x ↦ by funext i; fin_cases i <;> simp [specP]) hF

/-- Vars of `aeval g Q` lie in the union of the vars of the `g i`, `i ∈ Q.vars`. -/
private lemma vars_aeval_subset {σ : Type*} (g : σ → MvPolynomial (Fin 4) K)
    (Q : MvPolynomial σ K) {T : Finset (Fin 4)} (h : ∀ i ∈ Q.vars, (g i).vars ⊆ T) :
    (aeval g Q).vars ⊆ T := by
  classical
  rw [aeval_eq_bind₁]
  refine (vars_bind₁ _ Q).trans ?_
  intro v hv
  obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
  exact h i hi hvi

private lemma vars_C' (c : K) : (C c : MvPolynomial (Fin 4) K).vars = ∅ := vars_C

/-- `aeval ![C a, C b, X 2, X 3] Q` has vars in `{2, 3}`. -/
private lemma vars_spec01 (a b : K) (Q : MvPolynomial (Fin 4) K) :
    (aeval ![C a, C b, (X 2 : MvPolynomial (Fin 4) K), X 3] Q).vars ⊆ {2, 3} :=
  vars_aeval_subset _ Q fun i _ ↦ by
    fin_cases i <;> simp [vars_C, vars_X]

/-- A polynomial in one variable `j` is the lift of a univariate polynomial. -/
private lemma eq_aeval_uni {f : MvPolynomial (Fin 4) K} {j : Fin 4} (hf : f.vars ⊆ {j}) :
    Polynomial.aeval (X j) (aeval (fun _ ↦ (Polynomial.X : Polynomial K)) f) = f := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [Polynomial.aeval_X]
  conv_rhs => rw [← aeval_X_four f]
  refine aeval_congr_vars fun v hv ↦ ?_
  rw [Finset.mem_singleton.mp (hf hv)]

/-! ## §3. The dichotomy -/

private lemma ratio_of_wr [CharZero K] {f g : MvPolynomial (Fin 6) K} (hg : g ≠ 0)
    (h4 : wr6 4 f g = 0) (h5 : wr6 5 f g = 0) :
    ∃ r s : MvPolynomial (Fin 6) K, s ≠ 0 ∧ r.vars ⊆ {0, 1, 2, 3} ∧ s.vars ⊆ {0, 1, 2, 3} ∧
      f * s = g * r := by
  have hfz : ∀ u, u ∉ ({0, 1, 2, 3} : Finset (Fin 6)) → pderivFrac u (toRat f / toRat g) = 0 := by
    intro u hu
    rw [pderivFrac_div_toRat u f g hg]
    have hu' : u = 4 ∨ u = 5 := by fin_cases u <;> simp_all
    rcases hu' with rfl | rfl
    · rw [← toRat_mul, ← toRat_mul, ← toRat_sub,
        show pderiv 4 f * g - f * pderiv 4 g = 0 from h4, toRat_zero, zero_div]
    · rw [← toRat_mul, ← toRat_mul, ← toRat_sub,
        show pderiv 5 f * g - f * pderiv 5 g = 0 from h5, toRat_zero, zero_div]
  obtain ⟨r, s, hs0, -, hr, hs, hrs⟩ := exists_vars_subset_of_pderivFrac_eq_zero hfz
  refine ⟨r, s, hs0, hr, hs, toRat_injective ?_⟩
  have hg' : toRat g ≠ 0 := toRat_ne_zero_iff.mpr hg
  have hs' : toRat s ≠ 0 := toRat_ne_zero_iff.mpr hs0
  rw [toRat_mul, toRat_mul]
  field_simp at hrs
  linear_combination hrs

/-- `det B° = det M(p) · det M(q)`. -/
private lemma cocB_det (aM bM cM dM : MvPolynomial (Fin 4) K) :
    cocB aM bM cM dM 0 0 * cocB aM bM cM dM 1 1 - cocB aM bM cM dM 0 1 * cocB aM bM cM dM 1 0 =
      rename cocWp (aM * dM - bM * cM) * rename cocWq (aM * dM - bM * cM) := by
  simp only [cocB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_sub, map_mul]
  ring

/-- `det M(p) · M(q)_{ji} = Σ_k B°_{kj} M(p)_{ki}`. -/
private lemma cocB_inv (aM bM cM dM : MvPolynomial (Fin 4) K) (j i : Fin 2) :
    rename cocWp (aM * dM - bM * cM) * rename cocWq (matM aM bM cM dM j i) =
      cocB aM bM cM dM 0 j * rename cocWp (matM aM bM cM dM 0 i) +
        cocB aM bM cM dM 1 j * rename cocWp (matM aM bM cM dM 1 i) := by
  fin_cases j <;> fin_cases i <;>
    simp only [cocB, matM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, map_sub, map_mul] <;> ring

/-- **Step 4 of §6.8.** The cocycle Wronskian identities give separated transport or a
base-free slope. -/
theorem sepTransport_or_baseFree [CharZero K] [Infinite K]
    {N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (hN : ∀ j : Fin 4, N0.degreeOf j ≤ 1) (hD : ∀ j : Fin 4, D0.degreeOf j ≤ 1)
    (hW2 : e2W2 N0 D0 ≠ 0) (hW3 : e2W3 N0 D0 ≠ 0) (hdet : aM * dM - bM * cM ≠ 0)
    (h : CocycleWronsk N0 D0 aM bM cM dM) :
    SepTransport aM bM cM dM ∨ BaseFreeSlope N0 D0 := by
  classical
  set W2 := e2W2 N0 D0
  set W3 := e2W3 N0 D0
  set Δ := rename cocWp W2 * rename cocWq W3 - rename cocWp W3 * rename cocWq W2 with hΔdef
  by_cases hΔ : Δ = 0
  · -- (D): specialise `q`.
    right
    obtain ⟨a, b, hab⟩ := exists_specQ_ne_zero (rename_ne_zero6 cocWq_injective (mul_ne_zero hW2 hW3))
    rw [specQ_cocWq, map_mul] at hab
    set W2c := aeval ![C a, C b, (X 2 : MvPolynomial (Fin 4) K), X 3] W2
    set W3c := aeval ![C a, C b, (X 2 : MvPolynomial (Fin 4) K), X 3] W3
    have hrel : W2 * W3c = W3 * W2c := by
      have := congrArg (aeval (specQ a b)) hΔ
      rw [hΔdef, map_sub, map_mul, map_mul, specQ_cocWp, specQ_cocWp, specQ_cocWq, specQ_cocWq, map_zero] at this
      exact sub_eq_zero.mp this
    have h2free : (3 : Fin 4) ∉ W3.vars := notMem_vars_wronsk4 hN hD 3
    have h3free : (2 : Fin 4) ∉ W2.vars := notMem_vars_wronsk4 hN hD 2
    have hV : W3c.vars ⊆ {2} := by
      refine vars_aeval_subset _ W3 fun i hi ↦ ?_
      fin_cases i
      · simp [vars_C]
      · simp [vars_C]
      · simp [vars_X]
      · exact absurd hi h2free
    have hU : W2c.vars ⊆ {3} := by
      refine vars_aeval_subset _ W2 fun i hi ↦ ?_
      fin_cases i
      · simp [vars_C]
      · simp [vars_C]
      · exact absurd hi h3free
      · simp [vars_X]
    refine ⟨aeval (fun _ ↦ (Polynomial.X : Polynomial K)) W2c,
      aeval (fun _ ↦ (Polynomial.X : Polynomial K)) W3c, ?_, ?_, ?_⟩
    · intro h0
      have := eq_aeval_uni hU
      rw [h0, map_zero] at this
      exact left_ne_zero_of_mul hab this.symm
    · intro h0
      have := eq_aeval_uni hV
      rw [h0, map_zero] at this
      exact right_ne_zero_of_mul hab this.symm
    · rw [eq_aeval_uni hV, eq_aeval_uni hU]; exact hrel
  · -- (ND): all Wronskians vanish.
    left
    set B := cocB aM bM cM dM
    have hwr : ∀ i j k l : Fin 2, wr6 4 (B i j) (B k l) = 0 ∧ wr6 5 (B i j) (B k l) = 0 := by
      intro i j k l
      obtain ⟨hp, hq⟩ := h i j k l
      constructor
      · have : Δ * wr6 4 (B i j) (B k l) = 0 := by
          linear_combination (rename cocWp W2) * hq - (rename cocWq W2) * hp
        exact (mul_eq_zero.mp this).resolve_left hΔ
      · have : Δ * wr6 5 (B i j) (B k l) = 0 := by
          linear_combination (rename cocWp W3) * hq - (rename cocWq W3) * hp
        exact (mul_eq_zero.mp this).resolve_left hΔ
    -- a nonzero entry
    have hdetB : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by
      rw [cocB_det]
      exact mul_ne_zero (rename_ne_zero6 cocWp_injective hdet) (rename_ne_zero6 cocWq_injective hdet)
    obtain ⟨k, l, hkl⟩ : ∃ k l : Fin 2, B k l ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hdetB (by rw [hc 0 0, hc 0 1]; ring)
    -- ratios
    have hrat : ∀ i j : Fin 2, ∃ r s : MvPolynomial (Fin 6) K, s ≠ 0 ∧ r.vars ⊆ {0, 1, 2, 3} ∧
        s.vars ⊆ {0, 1, 2, 3} ∧ B i j * s = B k l * r := fun i j ↦
      ratio_of_wr hkl (hwr i j k l).1 (hwr i j k l).2
    choose r s hs0 hr hs hrs using hrat
    -- common denominator
    set S := s 0 0 * s 0 1 * s 1 0 * s 1 1
    have hS0 : S ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hs0 0 0) (hs0 0 1)) (hs0 1 0)) (hs0 1 1)
    set R : Fin 2 → Fin 2 → MvPolynomial (Fin 6) K :=
      ![![r 0 0 * s 0 1 * s 1 0 * s 1 1, s 0 0 * r 0 1 * s 1 0 * s 1 1],
        ![s 0 0 * s 0 1 * r 1 0 * s 1 1, s 0 0 * s 0 1 * s 1 0 * r 1 1]]
    have hSB : ∀ i j : Fin 2, S * B i j = B k l * R i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [S, R, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
      · linear_combination (s 0 1 * s 1 0 * s 1 1) * hrs 0 0
      · linear_combination (s 0 0 * s 1 0 * s 1 1) * hrs 0 1
      · linear_combination (s 0 0 * s 0 1 * s 1 1) * hrs 1 0
      · linear_combination (s 0 0 * s 0 1 * s 1 0) * hrs 1 1
    have hRv : ∀ i j : Fin 2, (R i j).vars ⊆ {0, 1, 2, 3} := by
      have hm : ∀ {A B' : MvPolynomial (Fin 6) K}, A.vars ⊆ {0, 1, 2, 3} → B'.vars ⊆ {0, 1, 2, 3} →
          (A * B').vars ⊆ {0, 1, 2, 3} := fun hA hB ↦ (vars_mul _ _).trans (Finset.union_subset hA hB)
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
      · exact hm (hm (hm (hr 0 0) (hs 0 1)) (hs 1 0)) (hs 1 1)
      · exact hm (hm (hm (hs 0 0) (hr 0 1)) (hs 1 0)) (hs 1 1)
      · exact hm (hm (hm (hs 0 0) (hs 0 1)) (hr 1 0)) (hs 1 1)
      · exact hm (hm (hm (hs 0 0) (hs 0 1)) (hs 1 0)) (hr 1 1)
    -- the separated identity in six variables
    have hsix : ∀ j i : Fin 2, (S * rename cocWp (aM * dM - bM * cM)) * rename cocWq (matM aM bM cM dM j i) =
        B k l * (R 0 j * rename cocWp (matM aM bM cM dM 0 i) + R 1 j * rename cocWp (matM aM bM cM dM 1 i)) := by
      intro j i
      have e := cocB_inv aM bM cM dM j i
      linear_combination S * e + (rename cocWp (matM aM bM cM dM 0 i)) * hSB 0 j +
        (rename cocWp (matM aM bM cM dM 1 i)) * hSB 1 j
    -- specialise `p`
    obtain ⟨a, b, hab⟩ := exists_specP_ne_zero
      (mul_ne_zero (mul_ne_zero hS0 (rename_ne_zero6 cocWp_injective hdet)) hkl)
    rw [map_mul] at hab
    set φ : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 4) K := aeval (specP a b)
    have hvP : ∀ Q : MvPolynomial (Fin 6) K, Q.vars ⊆ {0, 1, 2, 3} → (φ Q).vars ⊆ {0, 1} := by
      intro Q hQ
      refine vars_aeval_subset _ Q fun i hi ↦ ?_
      have hi' := hQ hi
      fin_cases i <;> simp_all [specP, vars_C, vars_X]
    have hvG : ∀ Q : MvPolynomial (Fin 4) K, (φ (rename cocWp Q)).vars ⊆ {2, 3} := fun Q ↦ by
      simp only [φ]; rw [specP_cocWp]; exact vars_spec01 a b Q
    have hφ : ∀ j i : Fin 2, φ (S * rename cocWp (aM * dM - bM * cM)) * matM aM bM cM dM j i =
        φ (B k l) * (φ (R 0 j) * φ (rename cocWp (matM aM bM cM dM 0 i)) +
          φ (R 1 j) * φ (rename cocWp (matM aM bM cM dM 1 i))) := by
      intro j i
      have := congrArg φ (hsix j i)
      simp only [map_mul, map_add] at this ⊢
      rwa [show φ (rename cocWq (matM aM bM cM dM j i)) = matM aM bM cM dM j i from
        specP_cocWq a b _] at this
    refine ⟨φ (R 0 0), φ (R 1 0), φ (R 0 1), φ (R 1 1),
      φ (rename cocWp aM), φ (rename cocWp bM), φ (rename cocWp cM), φ (rename cocWp dM),
      φ (S * rename cocWp (aM * dM - bM * cM)), φ (B k l),
      left_ne_zero_of_mul hab, right_ne_zero_of_mul hab,
      hvP _ (hRv 0 0), hvP _ (hRv 1 0), hvP _ (hRv 0 1), hvP _ (hRv 1 1),
      hvG _, hvG _, hvG _, hvG _, ?_, ?_, ?_, ?_⟩
    · have := hφ 0 0; simpa [matM] using this
    · have := hφ 0 1; simpa [matM] using this
    · have := hφ 1 0; simpa [matM] using this
    · have := hφ 1 1; simpa [matM] using this

/-! ## §3b. The swap `p ↔ q` -/

/-- The swap `(q₀, q₁) ↔ (p₀, p₁)` of `Fin 6`. -/
private def swapPQ : Fin 6 → Fin 6 := ![2, 3, 0, 1, 4, 5]

private lemma swapPQ_injective : Injective swapPQ := by decide

private lemma swapPQ_comp_cocWp : swapPQ ∘ cocWp = cocWq := by
  funext i; fin_cases i <;> rfl

private lemma swapPQ_comp_cocWq : swapPQ ∘ cocWq = cocWp := by
  funext i; fin_cases i <;> rfl

private lemma rename_swap_cocWp (Q : MvPolynomial (Fin 4) K) :
    rename swapPQ (rename cocWp Q) = rename cocWq Q := by
  rw [rename_rename, swapPQ_comp_cocWp]

private lemma rename_swap_cocWq (Q : MvPolynomial (Fin 4) K) :
    rename swapPQ (rename cocWq Q) = rename cocWp Q := by
  rw [rename_rename, swapPQ_comp_cocWq]

private lemma rename_swap_wr6 (u : Fin 6) (hu : swapPQ u = u) (f g : MvPolynomial (Fin 6) K) :
    rename swapPQ (wr6 u f g) = wr6 u (rename swapPQ f) (rename swapPQ g) := by
  simp only [wr6, map_sub, map_mul, rename_pderiv_of_injective swapPQ_injective, hu]

/-- Index map of `adj`: diagonal entries swap, off-diagonal entries stay. -/
private def adjI (i j : Fin 2) : Fin 2 := if i = j then 1 - i else i
private def adjJ (i j : Fin 2) : Fin 2 := if i = j then 1 - j else j
/-- Sign of `adj`. -/
private def adjS (i j : Fin 2) : K := if i = j then 1 else -1

/-- The swap sends `B°(q, p)` to `adj B°(q, p)`. -/
private lemma rename_swap_cocB (aM bM cM dM : MvPolynomial (Fin 4) K) (i j : Fin 2) :
    rename swapPQ (cocB aM bM cM dM (adjI i j) (adjJ i j)) = C (adjS i j) * cocB aM bM cM dM i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [adjI, adjJ, adjS, cocB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, map_sub, map_mul, rename_swap_cocWp, rename_swap_cocWq] <;>
    simp [rename_rename, swapPQ_comp_cocWp, swapPQ_comp_cocWq] <;> ring

private lemma wr6_C_mul (u : Fin 6) (a b : K) (f g : MvPolynomial (Fin 6) K) :
    wr6 u (C a * f) (C b * g) = C (a * b) * wr6 u f g := by
  simp only [wr6, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero, map_mul]
  ring

private lemma adjS_ne_zero (i j : Fin 2) : (adjS i j : K) ≠ 0 := by
  unfold adjS; split_ifs <;> simp

/-- The `q`-half of the identities follows from the `p`-half. -/
theorem cocycleWronsk_of_P {N0 D0 aM bM cM dM : MvPolynomial (Fin 4) K}
    (h : CocycleWronskP N0 D0 aM bM cM dM) : CocycleWronsk N0 D0 aM bM cM dM := by
  intro i j k l
  refine ⟨h i j k l, ?_⟩
  have e := congrArg (rename swapPQ) (h (adjI i j) (adjJ i j) (adjI k l) (adjJ k l))
  rw [map_sub, map_mul, map_mul, rename_swap_cocWp, rename_swap_cocWp,
    rename_swap_wr6 4 rfl, rename_swap_wr6 5 rfl, rename_swap_cocB, rename_swap_cocB,
    wr6_C_mul, wr6_C_mul, map_zero] at e
  have hc : (C (adjS i j * adjS k l) : MvPolynomial (Fin 6) K) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact mul_ne_zero (adjS_ne_zero i j) (adjS_ne_zero k l)
  have : C (adjS i j * adjS k l) * (rename cocWq (e2W3 N0 D0) *
      wr6 4 (cocB aM bM cM dM i j) (cocB aM bM cM dM k l) - rename cocWq (e2W2 N0 D0) *
      wr6 5 (cocB aM bM cM dM i j) (cocB aM bM cM dM k l)) = 0 := by
    linear_combination e
  exact (mul_eq_zero.mp this).resolve_left hc

/-! ## §4. The orbit Props reduced to the Wronskian identities -/

/-- **Orbit 1 cocycle identities (open).** §6.3 (cocycle, cubes `123, 124, T₄(123), T₃(124)`)
and §6.4 / §6.8 step 3 (derivative along `x₃₄` on cube `134`, then `p ↔ q`). -/
def E2Orbit1Wronsk (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K} {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K},
    Irreducible P → PolyMA P → P.vars = Finset.univ → GenericAgree (evalP P) →
    BilinWit face12LoMap face12HiMap P N0 D0 K0 aM bM cM dM → CocycleWronskP N0 D0 aM bM cM dM

/-- **Orbit 3 cocycle identities (open).** §6.3 (cubes `124, 134`, `T₃(124)`, `T₂(134)`) and the
derivative along `x₂₃` on cube `123`. -/
def E2Orbit3Wronsk (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ {P : MvPolynomial (Fin 8) K} {N0 D0 K0 aM bM cM dM : MvPolynomial (Fin 4) K},
    Irreducible P → PolyMA P → P.vars = Finset.univ → GenericAgree (evalP P) →
    BilinWit face13LoMap face13HiMap P N0 D0 K0 aM bM cM dM → CocycleWronskP N0 D0 aM bM cM dM

theorem e2Orbit1Dichotomy_of_wronsk [IsAlgClosed K] [CharZero K] (h : E2Orbit1Wronsk K) :
    E2Orbit1Dichotomy K := by
  intro P N0 D0 K0 aM bM cM dM hirr hMA hvars hGA hB
  have : Infinite K := IsAlgClosed.instInfinite
  exact sepTransport_or_baseFree hB.maN hB.maD hB.hW2 hB.hW3 hB.hdet
    (cocycleWronsk_of_P (h hirr hMA hvars hGA hB))

theorem e2Orbit3Dichotomy_of_wronsk [IsAlgClosed K] [CharZero K] (h : E2Orbit3Wronsk K) :
    E2Orbit3Dichotomy K := by
  intro P N0 D0 K0 aM bM cM dM hirr hMA hvars hGA hB
  have : Infinite K := IsAlgClosed.instInfinite
  exact sepTransport_or_baseFree hB.maN hB.maD hB.hW2 hB.hW3 hB.hdet
    (cocycleWronsk_of_P (h hirr hMA hvars hGA hB))

/-- **`E2CocycleStep K`** from the two cocycle-identity Props and the orbit-2 separation. -/
theorem e2CocycleStep_of_wronsk [IsAlgClosed K] [CharZero K]
    (h1 : E2Orbit1Wronsk K) (h2 : E2Orbit2Sep K) (h3 : E2Orbit3Wronsk K) : E2CocycleStep K :=
  e2CocycleStep_of_open (e2Orbit1Dichotomy_of_wronsk h1) h2 (e2Orbit3Dichotomy_of_wronsk h3)

end

end IntegrableSystems.CubeType.O2DirectPhase3
