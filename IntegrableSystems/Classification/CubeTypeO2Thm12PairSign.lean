module

import IntegrableSystems.Classification.CubeTypeO2CandidateAgree
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairA
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairStage
public import IntegrableSystems.Classification.CubeTypeO2Thm5SignCaseCore

/-!
# Theorem 10 (c)-(e): the shared layer for the sign classes (tickets O2F-21, 22, 23)

Notes `docs/conjectures/o2-thm12-lean.md` §6; certificates `docs/conjectures/o2-thm10-exact.md`.

The pair analogue of `O2Thm5SignCase.irrClass_signChar`, for the sign classes whose pair has `P₂ = 0`
after `G₅` and `P₃ = w·e₃(c_v X_v)` on both sides (Theorem 10 (c), and the binomial branches of (d),
(e)). The candidate is the diagonal pair `(oddP cZ σ, oddP cZ σ)`.

* `pairNormN_diag`: a diagonal pair `(R, R)` is in the form (N) when `R` is generically agreeing.
* `pair_rig`: pair rigidity from `PairKerHi`: agreement on supports of size `≤ 3` gives equality.
* `cf_low_eq`: from the pair stage tables (lower code `n`, upper code `256 + n`, valuation `cfOf2`), the
  coefficients of size `≤ 3` of the pair are those of `oddP cZ σ`, `σ² = c₀c₁c₂ · w`.
* `g5_normalise`: `G₅` brings the five pivot coordinates (lower `{0,1}, {0,b}, {0,4}, {0,7}`, upper
  `{0,7}`) to `0`, when `c₀ ≠ 0` and `c₁ ≠ c_b` (gauge determinant `±2`).
* `oddP_rep`: `oddP cZ σ` as `C c * cubePull (irrPoly a) (const μ₀)` with `T10Rep a`.
* **`pair_sign_case`**: the assembly, with the stage facts as hypotheses.

Not claimed: any stage fact (see `CubeTypeO2Thm12PairC`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairSign

open O2CandidateAgree
open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase O2Thm5ParamRig O2SepIrr O2PairTower
  O2Thm12Pair O2Thm12 O2Thm12Rigidity O2Thm12PairParam O2Thm12PairGauge O2Thm12PairRig
  O2Thm12PairA O2Thm12PairStage QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-! ## Diagonal pairs and rigidity -/

/-- A generically agreeing diagonal pair is in the form (N). -/
theorem pairNormN_diag [IsAlgClosed K] [CharZero K] {R : MvPolynomial (Fin 8) K} {p q : K}
    (hR : PolyMA R) (hI : GenericAgree (evalP R)) (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) R = 0)
    (hg : grad R 0 = segreVec p q 1) (hp : p ≠ 0) (hq : q ≠ 0) : PairNormN R R p q := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hT := pairTower_of_frame hR hI (fun _ ↦ 0) (by simpa using h0)
    (by simpa using h0)
  have e : trAt (fun _ ↦ (0 : K)) R = R := by
    rw [trAt]; simpa using cubePull_id hR
  rw [e] at hT
  exact ⟨hR, hR, h0, h0, hg, hg, hp, hq, hT⟩

/-- **Pair rigidity from `PairKerHi`**: two pairs in the form (N) with the same `p, q`, the second
diagonal-free of any assumption, agreeing on supports of size `≤ 3`, are equal. -/
theorem pair_rig [Infinite K] (hHi : PairKerHi (K := K)) {Plo Pup R Ru : MvPolynomial (Fin 8) K}
    {p q : K} (hN : PairNormN Plo Pup p q) (hR : PairNormN R Ru p q)
    (hag : ∀ T : Finset (Fin 8), T.card ≤ 3 → cf Plo T = cf R T ∧ cf Pup T = cf Ru T) :
    Plo = R ∧ Pup = Ru := by
  have hpq : p * q ≠ 0 := mul_ne_zero hN.2.2.2.2.2.2.1 hN.2.2.2.2.2.2.2.1
  set θ := thetaPQ p q
  have hθ : θ 256 = p ∧ θ 257 = q := by simp [θ, thetaPQ]
  have hgC : ∀ P : MvPolynomial (Fin 8) K, grad P 0 = segreVec p q 1 →
      ∀ v, grad P 0 v = FPoly.eval (segre2F v) θ := fun P h v ↦ by rw [h, eval_segre2F]
  have hgl := hgC _ hR.2.2.2.2.1
  have hgu := hgC _ hR.2.2.2.2.2.1
  have hk : ∀ k, 3 < k → k ≤ 8 → PairKernelZero R Ru k := by
    intro k hk3 hk8
    obtain ⟨piv, hpm, hk⟩ := hHi θ k (by omega) hk8 (by rw [hθ.1, hθ.2]; exact hpq) R Ru hgl hgu
    obtain rfl : piv = [] := by simpa using hpm
    exact pairKernelZero_of_pairKernelPiv hk
  exact pair_eq_of_agree hN.1 hN.2.1 hR.1 hR.2.1 hN.2.2.2.2.2.2.2.2 hR.2.2.2.2.2.2.2.2
    (n₀ := 3) (by norm_num) (hcomp_eq_of_cf hN.1 hR.1 fun T hT ↦ (hag T hT).1)
    (hcomp_eq_of_cf hN.2.1 hR.2.1 fun T hT ↦ (hag T hT).2) hk

/-! ## The coefficients of size `≤ 3` from the stage tables -/

theorem code_ks2_lt : ∀ l ∈ ks2, code l < 256 := by decide +kernel

theorem code_ks3_lt : ∀ l ∈ ks3, code l < 256 := by decide +kernel

theorem cfOf2_lo (Plo Pup : MvPolynomial (Fin 8) K) {n : ℕ} (hn : n < 256) :
    cfOf2 Plo Pup n = cfOf Plo n := by
  simp [cfOf2, hn]

theorem cfOf2_up (Plo Pup : MvPolynomial (Fin 8) K) (n : ℕ) :
    cfOf2 Plo Pup (256 + n) = cfOf Pup n := by
  simp [cfOf2]

theorem cfOf2_lo_set (Plo Pup : MvPolynomial (Fin 8) K) {n : ℕ} (hn : n < 256) {T : Finset (Fin 8)}
    (h : decodeSet n = T) : cfOf2 Plo Pup n = cf Plo T := by
  rw [cfOf2_lo _ _ hn, cfOf, h]

theorem cfOf2_up_set (Plo Pup : MvPolynomial (Fin 8) K) {n : ℕ} {T : Finset (Fin 8)}
    (h : decodeSet n = T) : cfOf2 Plo Pup (256 + n) = cf Pup T := by
  rw [cfOf2_up, cfOf, h]

theorem eval_entry3 (cZ : Fin 8 → ℤ) (l : List (Fin 8)) (c : ℕ → K) :
    FPoly.eval (entry3 cZ l) c = (((l.map cZ).prod * (cZ 0 * cZ 1 * cZ 2) : ℤ) : K) * c 7 := by
  simp [entry3, FPoly.eval, FMono.eval]

/-- **Degree `≤ 3` agreement with `oddP`.** If the tables vanish on `ks2` and are `w·c_T c₀c₁c₂`
on `ks3` (lower and upper), the pair has the coefficients of `oddP cZ σ` up to size `3`,
`σ² = c₀c₁c₂ · w`. -/
theorem cf_low_eq [Infinite K] {cZ : Fin 8 → ℤ} {tbl : List (ℕ × FPoly)}
    (h2 : ∀ l ∈ ks2, subst tbl l = [] ∧ substU tbl l = [])
    (h3 : ∀ l ∈ ks3, subst tbl l = entry3 cZ l ∧ substU tbl l = entry3 cZ l)
    {Plo Pup : MvPolynomial (Fin 8) K} (hPl : PolyMA Plo) (hPu : PolyMA Pup)
    (h0l : MvPolynomial.eval (fun _ ↦ (0 : K)) Plo = 0)
    (h0u : MvPolynomial.eval (fun _ ↦ (0 : K)) Pup = 0)
    (hgl : ∀ v, grad Plo 0 v = (cZ v : K)) (hgu : ∀ v, grad Pup 0 v = (cZ v : K))
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) {σ : K}
    (hσ : σ ^ 2 = ((cZ 0 * cZ 1 * cZ 2 : ℤ) : K) * cfOf2 Plo Pup 7) (T : Finset (Fin 8))
    (hT : T.card ≤ 3) : cf Plo T = oddCoef cZ σ T ∧ cf Pup T = oddCoef cZ σ T := by
  have hlo : ∀ l ∈ ks2 ++ ks3, cf Plo l.toFinset = FPoly.eval (subst tbl l) (cfOf2 Plo Pup) ∧
      cf Pup l.toFinset = FPoly.eval (substU tbl l) (cfOf2 Plo Pup) := by
    intro l hl
    have hdec : decodeSet (code l) = l.toFinset := by
      rcases List.mem_append.mp hl with hl | hl
      · exact (ksOk2.2.2 l hl).2.2
      · exact (ksOk3.2.2 l hl).2.2
    have hlt : code l < 256 := by
      rcases List.mem_append.mp hl with hl | hl
      · exact code_ks2_lt l hl
      · exact code_ks3_lt l hl
    refine ⟨?_, ?_⟩
    · rw [eval_subst htbl, cfOf2_lo _ _ hlt, cfOf, hdec]
    · rw [eval_substU htbl, cfOf2_up, cfOf, hdec]
  interval_cases hc : T.card
  · obtain rfl := Finset.card_eq_zero.mp hc
    rw [cf_empty_of_zero hPl h0l, cf_empty_of_zero hPu h0u]
    simp [oddCoef]
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    rw [cf, cf, ← grad_zero_eq_coeff, ← grad_zero_eq_coeff, hgl, hgu]
    simp [oddCoef]
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk2.2.1 T).mpr hc)
    obtain ⟨e1, e2⟩ := hlo l (List.mem_append_left _ hl)
    obtain ⟨s1, s2⟩ := h2 l hl
    rw [e1, e2, s1, s2]
    simp [oddCoef, hc, FPoly.eval]
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk3.2.1 T).mpr hc)
    obtain ⟨e1, e2⟩ := hlo l (List.mem_append_right _ hl)
    obtain ⟨s1, s2⟩ := h3 l hl
    obtain ⟨hnd, -, -⟩ := ksOk3.2.2 l hl
    have hp : (((l.map cZ).prod : ℤ) : K) = ∏ v ∈ l.toFinset, (cZ v : K) := by
      rw [List.prod_toFinset _ hnd, Int.cast_list_prod, List.map_map]
      rfl
    have hval : (((l.map cZ).prod * (cZ 0 * cZ 1 * cZ 2) : ℤ) : K) * cfOf2 Plo Pup 7 =
        σ ^ 2 * ∏ v ∈ l.toFinset, (cZ v : K) := by
      rw [hσ, Int.cast_mul, hp]; ring
    rw [e1, e2, s1, s2, eval_entry3, hval, oddCoef, hc]
    have h3o : Odd 3 := by decide
    simp [h3o]

/-! ## The `G₅` normalisation -/

/-- The five pivot coordinates: lower `{0,1}, {0,b}, {0,4}, {0,7}`, upper `{0,7}`. -/
def G5Piv (b : Fin 8) (Plo Pup : MvPolynomial (Fin 8) K) : Prop :=
  cf Plo {0, 1} = 0 ∧ cf Plo {0, b} = 0 ∧ cf Plo {0, 4} = 0 ∧ cf Plo {0, 7} = 0 ∧
    cf Pup {0, 7} = 0

theorem cf_lo_mob [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) (s : Fin 5 → K) {a b : Fin 8} (hab : a ≠ b) :
    cf (cubePull P (loLift (mobL s))) {a, b} =
      cf P {a, b} + s (lvLo b) * grad P 0 a + s (lvLo a) * grad P 0 b := by
  rw [loLift_mobL]; exact cf_mob_pair hP h0 lvLo s hab

theorem cf_up_mob [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) (s : Fin 5 → K) {a b : Fin 8} (hab : a ≠ b) :
    cf (cubePull P (upLift (mobL s))) {a, b} =
      cf P {a, b} + s (lvUp b) * grad P 0 a + s (lvUp a) * grad P 0 b := by
  rw [upLift_mobL]; exact cf_mob_pair hP h0 lvUp s hab

/-- **`G₅` solves the five pivots** (gauge determinant `c₀(c₁ − c_b) = ±2`). -/
theorem g5_normalise [Infinite K] {Plo Pup : MvPolynomial (Fin 8) K} {p q : K}
    (hN : PairNormN Plo Pup p q) {b : Fin 8} (hb : b = 2 ∨ b = 3)
    (hc0 : segreVec p q 1 0 ≠ 0) (hcb : segreVec p q 1 1 ≠ segreVec p q 1 b) :
    ∃ s : Fin 5 → K,
      G5Piv b (cubePull Plo (loLift (mobL s))) (cubePull Pup (upLift (mobL s))) := by
  obtain ⟨hl, hu, h0l, h0u, hgl, hgu, -⟩ := hN
  set c := segreVec p q 1
  have hb0 : (0 : Fin 8) ≠ b := by rcases hb with rfl | rfl <;> decide
  have hlb : lvLo b = 1 := by rcases hb with rfl | rfl <;> rfl
  have g : ∀ P : MvPolynomial (Fin 8) K, grad P 0 = c → ∀ v, grad P 0 v = c v :=
    fun P h v ↦ by rw [h]
  have gl := g _ hgl
  have gu := g _ hgu
  have hd : c 1 - c b ≠ 0 := sub_ne_zero.mpr hcb
  set v1 := cf Plo {0, 1}
  set vb := cf Plo {0, b}
  set v4 := cf Plo {0, 4}
  set v7 := cf Plo {0, 7}
  set u7 := cf Pup {0, 7}
  set s0 := (vb - v1) / (c 1 - c b) with hs0
  set s1 := -(v1 + s0 * c 1) / c 0 with hs1
  set s2 := -(v4 + s0 * c 4) / c 0 with hs2
  set s3 := -(v7 + s0 * c 7) / c 0 with hs3
  set s4 := -(u7 + s1 * c 7) / c 0 with hs4
  refine ⟨![s0, s1, s2, s3, s4], ?_, ?_, ?_, ?_, ?_⟩
  · rw [cf_lo_mob hl h0l _ (by decide), gl, gl]
    simp only [lvLo, Matrix.cons_val_zero, Matrix.cons_val_one]
    show v1 + s1 * c 0 + s0 * c 1 = 0
    rw [hs1]; field_simp; ring
  · rw [cf_lo_mob hl h0l _ hb0, gl, gl, hlb]
    show vb + s1 * c 0 + s0 * c b = 0
    rw [hs1, hs0]; field_simp; ring
  · rw [cf_lo_mob hl h0l _ (by decide), gl, gl]
    show v4 + s2 * c 0 + s0 * c 4 = 0
    rw [hs2]; field_simp; ring
  · rw [cf_lo_mob hl h0l _ (by decide), gl, gl]
    show v7 + s3 * c 0 + s0 * c 7 = 0
    rw [hs3]; field_simp; ring
  · rw [cf_up_mob hu h0u _ (by decide), gu, gu]
    show u7 + s4 * c 0 + s1 * c 7 = 0
    rw [hs4]; field_simp; ring

/-! ## The odd rule as a pullback of a representative -/

theorem linP_eq_linL [Infinite K] {cZ : Fin 8 → ℤ} {p q : K}
    (hseg : ∀ v, segreVec p q 1 v = (cZ v : K)) : linP cZ = linL p q := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_linP, linL, eval_candP]
  simp [hseg]

/-- **`oddP cZ σ` as a pullback of a representative** by a constant datum: the binomial
`X_A − X_B` for `σ ≠ 0` (`SignOf cZ i`), the affine representative for `σ = 0`. -/
theorem oddP_rep [Infinite K] [CharZero K] {cZ : Fin 8 → ℤ} {i : Fin 35}
    (hi : i ∈ agreeingIndices) (hs : SignOf cZ i) {p q : K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hseg : ∀ v, segreVec p q 1 v = (cZ v : K)) (σ : K) :
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ₀ : K × K × K × K, gdet μ₀ ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧
      oddP cZ σ = C c * cubePull (irrPoly a) (fun _ ↦ μ₀) := by
  by_cases hσ : σ = 0
  · subst hσ
    refine ⟨.hom (.affine p⁻¹ q⁻¹ 1), t10Rep_affine (inv_ne_zero hp) (inv_ne_zero hq)
      one_ne_zero, (1, 0, 0, 1), by simp [gdet], p * q, mul_ne_zero hp hq, ?_⟩
    rw [oddP_zero, linP_eq_linL hseg, linL_eq hp hq, cubePull_id (polyMA_irrPoly _)]
  · have h2σ : (2 : K) * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
    refine ⟨.binom i 1, ⟨⟨hi, one_ne_zero⟩, fun γ h ↦ by cases h⟩, (σ, 1, -σ, 1), ?_,
      (2 * σ)⁻¹, inv_ne_zero h2σ, ?_⟩
    · simp only [gdet]; intro h; apply h2σ; linear_combination h
    · show _ = C _ * cubePull (binomialPoly i (1 : K)) _
      rw [← two_mul_oddP_eq_cubePull hs σ, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h2σ, C_1, one_mul]

/-- The inverse `G₅` map: pulling back by `mobL s` and then by `mobL (−s)` is the identity. -/
theorem cubePull_mob_inv {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (lv : Fin 8 → Fin 5)
    (s : Fin 5 → K) :
    cubePull (cubePull P fun v ↦ ((1 : K), 0, s (lv v), 1)) (fun v ↦ ((1 : K), 0, -s (lv v), 1)) =
      P := by
  rw [cubePull_cubePull hP]
  have : (fun v ↦ gmul ((1 : K), (0 : K), s (lv v), (1 : K)) (1, 0, -s (lv v), 1)) =
      fun _ ↦ ((1 : K), 0, 0, 1) := by
    funext v; simp only [gmul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  rw [this, cubePull_id hP]

/-- **The sign-class assembly for pairs** (Theorem 10 (c)). The stage facts are hypotheses `hS1`,
`hS2` (order 1: `P₂ = 0` after `G₅`; order 2: `P₃ = w·c_T c₀c₁c₂`, lower and upper); `hid` is the
identification of the candidates `oddP cZ σ` as pullbacks of representatives. -/
theorem pair_sign_case [IsAlgClosed K] [CharZero K] (hHi : PairKerHi (K := K))
    {cZ : Fin 8 → ℤ} {p q : K} (hseg : ∀ v, segreVec p q 1 v = (cZ v : K)) {b : Fin 8}
    (hb : b = 2 ∨ b = 3) (hc0 : cZ 0 ≠ 0) (hcb : cZ 1 ≠ cZ b) {tbl1 tbl2 : List (ℕ × FPoly)}
    (hS1 : ∀ Plo Pup : MvPolynomial (Fin 8) K, PolyMA Plo → PolyMA Pup → PairTower Plo Pup →
      MvPolynomial.eval (fun _ ↦ (0 : K)) Plo = 0 → MvPolynomial.eval (fun _ ↦ (0 : K)) Pup = 0 →
      (∀ v, grad Plo 0 v = (cZ v : K)) → (∀ v, grad Pup 0 v = (cZ v : K)) → G5Piv b Plo Pup →
      ∀ p ∈ tbl1, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1)
    (hS2 : ∀ Plo Pup : MvPolynomial (Fin 8) K, PolyMA Plo → PolyMA Pup → PairTower Plo Pup →
      MvPolynomial.eval (fun _ ↦ (0 : K)) Plo = 0 → MvPolynomial.eval (fun _ ↦ (0 : K)) Pup = 0 →
      (∀ v, grad Plo 0 v = (cZ v : K)) → (∀ v, grad Pup 0 v = (cZ v : K)) →
      (∀ p ∈ tbl1, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) →
      ∀ p ∈ tbl2, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1)
    (h2 : ∀ l ∈ ks2, subst (tbl1 ++ tbl2) l = [] ∧ substU (tbl1 ++ tbl2) l = [])
    (h3 : ∀ l ∈ ks3, subst (tbl1 ++ tbl2) l = entry3 cZ l ∧
      substU (tbl1 ++ tbl2) l = entry3 cZ l)
    (hirr : ∀ σ : K, GenericAgree (evalP (oddP cZ σ)))
    (hid : ∀ σ : K, ∃ a : IrrRep K, T10Rep a ∧ ∃ μ₀ : K × K × K × K, gdet μ₀ ≠ 0 ∧ ∃ c : K,
      c ≠ 0 ∧ oddP cZ σ = C c * cubePull (irrPoly a) (fun _ ↦ μ₀))
    {Plo Pup : MvPolynomial (Fin 8) K} (hN : PairNormN Plo Pup p q) :
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ : Fin 5 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧
      ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ Plo = C c * cubePull (irrPoly a) (loLift μ) ∧
        Pup = C c' * cubePull (irrPoly a) (upLift μ) := by
  have hInf : Infinite K := IsAlgClosed.instInfinite
  have hp := hN.2.2.2.2.2.2.1
  have hq := hN.2.2.2.2.2.2.2.1
  have hc0' : segreVec p q 1 0 ≠ 0 := by rw [hseg]; exact_mod_cast hc0
  have hcb' : segreVec p q 1 1 ≠ segreVec p q 1 b := by
    rw [hseg, hseg]; exact fun h ↦ hcb (by exact_mod_cast h)
  obtain ⟨s, hpiv⟩ := g5_normalise hN hb hc0' hcb'
  have hN' := pairNormN_mob hN s
  set Plo' := cubePull Plo (loLift (mobL s)) with hPlo'
  set Pup' := cubePull Pup (upLift (mobL s)) with hPup'
  obtain ⟨hl, hu, h0l, h0u, hgl0, hgu0, -, -, hT⟩ := hN'
  have hgl : ∀ v, grad Plo' 0 v = (cZ v : K) := fun v ↦ by rw [hgl0, hseg]
  have hgu : ∀ v, grad Pup' 0 v = (cZ v : K) := fun v ↦ by rw [hgu0, hseg]
  have T1 := hS1 Plo' Pup' hl hu hT h0l h0u hgl hgu hpiv
  have T2 := hS2 Plo' Pup' hl hu hT h0l h0u hgl hgu T1
  have T12 : ∀ p ∈ tbl1 ++ tbl2, FPoly.eval p.2 (cfOf2 Plo' Pup') = cfOf2 Plo' Pup' p.1 :=
    fun p hp ↦ by
      rcases List.mem_append.mp hp with hp | hp
      · exact T1 p hp
      · exact T2 p hp
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_eq_mul_self
    (((cZ 0 * cZ 1 * cZ 2 : ℤ) : K) * cfOf2 Plo' Pup' 7)
  have hσ' : σ ^ 2 = ((cZ 0 * cZ 1 * cZ 2 : ℤ) : K) * cfOf2 Plo' Pup' 7 := by rw [hσ]; ring
  have hR := hirr σ
  have hNR : PairNormN (oddP cZ σ) (oddP cZ σ) p q :=
    pairNormN_diag (polyMA_oddP cZ σ) hR (eval_zero_oddP cZ σ)
      (funext fun v ↦ by rw [grad_oddP, hseg]) hp hq
  obtain ⟨e1, e2⟩ := pair_rig hHi ⟨hl, hu, h0l, h0u, hgl0, hgu0, hp, hq, hT⟩ hNR
    fun T hT3 ↦ by
      have := cf_low_eq h2 h3 hl hu h0l h0u hgl hgu T12 hσ' T hT3
      rw [cf_oddP]; exact this
  obtain ⟨a, ha, μ₀, hμ₀, c, hc, hrep⟩ := hid σ
  have hμ : ∀ k, gdet (gmul μ₀ (mobL (-s) k)) ≠ 0 := fun k ↦ by
    rw [gdet_gmul]; exact mul_ne_zero hμ₀ (gdet_mobL _ k)
  refine ⟨a, ha, fun k ↦ gmul μ₀ (mobL (-s) k), hμ, c, c, hc, hc, ?_, ?_⟩
  · have e : Plo = cubePull Plo' (fun v ↦ ((1 : K), 0, -s (lvLo v), 1)) := by
      rw [hPlo', loLift_mobL, cubePull_mob_inv hN.1]
    rw [e, e1, hrep, cubePull_C_mul, cubePull_cubePull (polyMA_irrPoly a)]
    congr 2
    funext v
    rw [loLift_apply]; rfl
  · have e : Pup = cubePull Pup' (fun v ↦ ((1 : K), 0, -s (lvUp v), 1)) := by
      rw [hPup', upLift_mobL, cubePull_mob_inv hN.2.1]
    rw [e, e2, hrep, cubePull_C_mul, cubePull_cubePull (polyMA_irrPoly a)]
    congr 2
    funext v
    rw [upLift_apply]; rfl

end

end IntegrableSystems.CubeType.O2Thm12PairSign
