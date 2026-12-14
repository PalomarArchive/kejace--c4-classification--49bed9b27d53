module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairSign

/-!
# Theorem 10 (d), (e): the level-scaling layer (tickets O2F-22, O2F-23)

The stages of the sign classes `(1, −1)`, `(1, 1)` have first jets `cZ` that differ from
`segreVec p q 1` by the level signs `λ_k = (−1)^k` and an overall sign per side.  This module
transports the pair to the *stage frame*, applies `G₅`, and brings the rigidity back to the
*original frame* (where `PairKerHi` applies).

* `cf_tri`: the coefficients of a triangular gauge pullback `P ∘ (a_v, 0, c_v, 1)`.
* `StageData`: the hypotheses of the stage fact theorems (`facts`) for a pair with first jets `cZ`.
* `stageLo`, `stageUp`: the stage-frame pair `G₅ ∘ (C c · P ∘ (λ_k, 0, 0, 1))`.
* `stageData_stage`: the stage-frame pair of a pair in the form (N) has `StageData`, and the five
  `G₅` pivots can be made zero (`g5_stage`).
* `cf_agree_of_params`: two stage pairs satisfying the same table agree up to size `3` if they
  agree on the free parameters of the table.
* `pair_transport`: the rigidity in the original frame: a stage-frame candidate pair that agrees with
  the stage pair up to size `3` gives the original pair as a level-gauge image of the candidate.

Not claimed: any stage fact (see `CubeTypeO2Thm12PairD`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairLevel

open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase O2Thm5ParamRig O2SepIrr O2PairTower
  O2Thm12Pair O2Thm12 O2Thm12Rigidity O2Thm12PairParam O2Thm12PairGauge O2Thm12PairRig
  O2Thm12PairA O2Thm12PairStage O2Thm12PairSign QuarticBinomials

noncomputable section

variable {K : Type*} [Field K]

/-! ## Triangular gauges -/

/-- The coefficients of `P ∘ (a_v, 0, c_v, 1)`. -/
def cfTri (a c : Fin 8 → K) (P : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)) : K :=
  ∑ S ∈ T.powerset, ((∏ v ∈ S, a v) * ∏ v ∈ T \ S, c v) * cf P S

theorem eval_cubePull_tri (a c : Fin 8 → K) (P : MvPolynomial (Fin 8) K) (x : Fin 8 → K) :
    MvPolynomial.eval x (cubePull P fun v ↦ (a v, 0, c v, 1)) =
      ∑ T : Finset (Fin 8), cfTri a c P T * ∏ v ∈ T, x v := by
  rw [eval_cubePull, homogC]
  simp only [add_zero]
  have h : ∀ S : Finset (Fin 8), (∏ v ∈ S, (a v * x v)) * ∏ v ∈ Sᶜ, (c v * x v + 1) =
      (∏ v ∈ S, a v) * ∑ T : Finset (Fin 8),
        if S ⊆ T then (∏ v ∈ T \ S, c v) * ∏ v ∈ T, x v else 0 := by
    intro S
    rw [← prod_mul_prod_compl_addV c x S, Finset.prod_mul_distrib]
    ring
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [cfTri, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not univ (fun S ↦ S ⊆ T)]
  rw [Finset.sum_eq_zero (s := univ.filter fun S ↦ ¬ S ⊆ T) (fun S hS ↦ by
    rw [if_neg (Finset.mem_filter.mp hS).2, mul_zero, mul_zero]), add_zero]
  rw [show univ.filter (fun S ↦ S ⊆ T) = T.powerset by ext; simp]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [if_pos (Finset.mem_powerset.mp hS)]
  ring

/-- **The coefficients of a triangular gauge pullback.** -/
theorem cf_tri [Infinite K] (a c : Fin 8 → K) {P : MvPolynomial (Fin 8) K} (T : Finset (Fin 8)) :
    cf (cubePull P fun v ↦ (a v, 0, c v, 1)) T = cfTri a c P T := by
  have : cubePull P (fun v ↦ (a v, 0, c v, 1)) = Multiaffine.polynomial (cfTri a c P) := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_cubePull_tri, Multiaffine.eval_polynomial]
    rfl
  rw [cf, this, Multiaffine.coeff_polynomial_squarefree]

/-- The coefficient of `C c · P` is `c` times that of `P`. -/
theorem cf_C_mul (c : K) (P : MvPolynomial (Fin 8) K) (T : Finset (Fin 8)) :
    cf (C c * P) T = c * cf P T := by
  rw [cf, cf, coeff_C_mul]

/-- **The triangular image depends only on the coefficients of the subsets.** -/
theorem cf_tri_congr [Infinite K] (a c : Fin 8 → K) {P P' : MvPolynomial (Fin 8) K} {n : ℕ}
    (h : ∀ S : Finset (Fin 8), S.card ≤ n → cf P S = cf P' S) {T : Finset (Fin 8)}
    (hT : T.card ≤ n) :
    cf (cubePull P fun v ↦ (a v, 0, c v, 1)) T = cf (cubePull P' fun v ↦ (a v, 0, c v, 1)) T := by
  rw [cf_tri, cf_tri, cfTri, cfTri]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [h S ((Finset.card_le_card (Finset.mem_powerset.mp hS)).trans hT)]

/-- The first jet of a scaled pullback: `grad (P ∘ (a_v, 0, c_v, 1)) 0 v = a_v · grad P 0 v`. -/
theorem grad_tri [Infinite K] (a c : Fin 8 → K) {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) P = 0) (v : Fin 8) :
    grad (cubePull P fun v ↦ (a v, 0, c v, 1)) 0 v = a v * grad P 0 v := by
  rw [grad_zero_eq_coeff, ← cf, cf_tri, cfTri, powerset_singleton', Finset.sum_pair (by simp),
    grad_zero_eq_coeff, ← cf]
  simp [cf_empty_of_zero hP h0]

/-! ## Stage-frame pairs -/

/-- The level gauge `(a_k, 0, s_k, 1)`. -/
def triL (a s : Fin 5 → K) : Fin 5 → K × K × K × K := fun k ↦ (a k, 0, s k, 1)

theorem gdet_triL {a : Fin 5 → K} (ha : ∀ k, a k ≠ 0) (s : Fin 5 → K) (k : Fin 5) :
    gdet (triL a s k) ≠ 0 := by
  simp [gdet, triL, ha k]

theorem loLift_triL (a s : Fin 5 → K) :
    loLift (triL a s) = fun v ↦ (a (lvLo v), 0, s (lvLo v), 1) :=
  funext fun v ↦ loLift_apply _ v

theorem upLift_triL (a s : Fin 5 → K) :
    upLift (triL a s) = fun v ↦ (a (lvUp v), 0, s (lvUp v), 1) :=
  funext fun v ↦ upLift_apply _ v

/-- The stage-frame lower rule: scale by `λ_k` per level, the scalar `c`, then `G₅` with `s`. -/
def stageLo (lam : Fin 5 → K) (c : K) (s : Fin 5 → K) (P : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K :=
  C c * cubePull P (loLift (triL lam s))

/-- The stage-frame upper rule. -/
def stageUp (lam : Fin 5 → K) (c : K) (s : Fin 5 → K) (P : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K :=
  C c * cubePull P (upLift (triL lam s))

/-- **Stage data**: the hypotheses of the stage fact theorems (`facts`) for a pair with first
jets `cZ`. -/
structure StageData (cZ : Fin 8 → ℤ) (Plo Pup : MvPolynomial (Fin 8) K) : Prop where
  hl : PolyMA Plo
  hu : PolyMA Pup
  h0l : MvPolynomial.eval (fun _ ↦ (0 : K)) Plo = 0
  h0u : MvPolynomial.eval (fun _ ↦ (0 : K)) Pup = 0
  hgl : ∀ v, grad Plo 0 v = (cZ v : K)
  hgu : ∀ v, grad Pup 0 v = (cZ v : K)
  hT : PairTower Plo Pup

/-- A diagonal pair `(R, R)` of a rule in `IrrClass` is consistent. -/
theorem pairTower_diag [IsAlgClosed K] [CharZero K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    (hI : IrrClass R) (h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) R = 0) : PairTower R R := by
  have : Infinite K := IsAlgClosed.instInfinite
  have hT := pairTower_of_frame hR (genericAgree_of_irrClass hI) (fun _ ↦ 0) (by simpa using h0)
    (by simpa using h0)
  have e : trAt (fun _ ↦ (0 : K)) R = R := by
    rw [trAt]; simpa using cubePull_id hR
  rwa [e] at hT

/-- **The stage-frame pair of a gauge image** has stage data. -/
theorem stageData_of_gauge [Infinite K] {Plo Pup : MvPolynomial (Fin 8) K} (hl : PolyMA Plo)
    (hu : PolyMA Pup) (h0l : MvPolynomial.eval (fun _ ↦ (0 : K)) Plo = 0)
    (h0u : MvPolynomial.eval (fun _ ↦ (0 : K)) Pup = 0) (hT : PairTower Plo Pup)
    {gl gu : Fin 8 → K} (hgl : ∀ v, grad Plo 0 v = gl v) (hgu : ∀ v, grad Pup 0 v = gu v)
    (lam s : Fin 5 → K) (c c' : K) (cZ : Fin 8 → ℤ)
    (hcl : ∀ v, c * lam (lvLo v) * gl v = (cZ v : K))
    (hcu : ∀ v, c' * lam (lvUp v) * gu v = (cZ v : K)) :
    StageData cZ (stageLo lam c s Plo) (stageUp lam c' s Pup) := by
  have hμ : ∀ k, (triL lam s k).2.1 = 0 := fun k ↦ rfl
  have hd : ∀ k, (triL lam s k).2.2.2 ≠ 0 := fun k ↦ one_ne_zero
  have e1 : ∀ v, grad (cubePull Plo (loLift (triL lam s))) 0 v = lam (lvLo v) * gl v := fun v ↦ by
    rw [loLift_triL, grad_tri _ _ hl h0l, hgl]
  have e2 : ∀ v, grad (cubePull Pup (upLift (triL lam s))) 0 v = lam (lvUp v) * gu v := fun v ↦ by
    rw [upLift_triL, grad_tri _ _ hu h0u, hgu]
  refine ⟨polyMA_C_mul_cubePull' _ _ _, polyMA_C_mul_cubePull' _ _ _,
    eval_zero_C_mul_cubePull hl h0l _ (fun k ↦ hμ _) c,
    eval_zero_C_mul_cubePull hu h0u _ (fun k ↦ hμ _) c', ?_, ?_,
    pairTower_levelLift hl hu h0l h0u hT (triL lam s) hμ hd c c'⟩
  · intro v
    rw [stageLo, grad_zero_eq_coeff, ← cf, cf_C_mul, cf, ← grad_zero_eq_coeff, e1, ← hcl v]
    ring
  · intro v
    rw [stageUp, grad_zero_eq_coeff, ← cf, cf_C_mul, cf, ← grad_zero_eq_coeff, e2, ← hcu v]
    ring

theorem stageLo_eq_mob [Infinite K] (lam : Fin 5 → K) (c : K) (s : Fin 5 → K)
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    stageLo lam c s P = cubePull (stageLo lam c 0 P) (loLift (mobL s)) := by
  rw [stageLo, stageLo, cubePull_C_mul, cubePull_cubePull hP]
  congr 2
  funext v
  simp only [loLift_mobL, loLift_triL, gmul]
  simp

theorem stageUp_eq_mob [Infinite K] (lam : Fin 5 → K) (c : K) (s : Fin 5 → K)
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    stageUp lam c s P = cubePull (stageUp lam c 0 P) (upLift (mobL s)) := by
  rw [stageUp, stageUp, cubePull_C_mul, cubePull_cubePull hP]
  congr 2
  funext v
  simp only [upLift_mobL, upLift_triL, gmul]
  simp

/-- **`G₅` keeps the stage data.** -/
theorem stageData_mob [Infinite K] {cZ : Fin 8 → ℤ} {Plo Pup : MvPolynomial (Fin 8) K}
    (h : StageData cZ Plo Pup) (s : Fin 5 → K) :
    StageData cZ (cubePull Plo (loLift (mobL s))) (cubePull Pup (upLift (mobL s))) := by
  have hT' := pairTower_levelLift h.hl h.hu h.h0l h.h0u h.hT (mobL s) (fun _ ↦ rfl)
    (fun _ ↦ one_ne_zero) 1 1
  simp only [C_1, one_mul] at hT'
  have e0 : ∀ (P : MvPolynomial (Fin 8) K) (μ : Fin 8 → K × K × K × K),
      cubePull P μ = C 1 * cubePull P μ := fun P μ ↦ by rw [C_1, one_mul]
  refine ⟨polyMA_cubePull _ _, polyMA_cubePull _ _, ?_, ?_, ?_, ?_, hT'⟩
  · rw [e0]; exact eval_zero_C_mul_cubePull h.hl h.h0l _ (fun _ ↦ rfl) 1
  · rw [e0]; exact eval_zero_C_mul_cubePull h.hu h.h0u _ (fun _ ↦ rfl) 1
  · intro v
    rw [loLift_mobL, show (cubePull Plo fun v ↦ ((1 : K), 0, s (lvLo v), 1)) =
      mobV (fun v ↦ s (lvLo v)) Plo from rfl, grad_mobV h.hl h.h0l, h.hgl]
  · intro v
    rw [upLift_mobL, show (cubePull Pup fun v ↦ ((1 : K), 0, s (lvUp v), 1)) =
      mobV (fun v ↦ s (lvUp v)) Pup from rfl, grad_mobV h.hu h.h0u, h.hgu]

/-- **`G₅` solves the five pivots on stage data** (the gauge determinant is `c₀(c₁ − c_b)`). -/
theorem g5_normalise' [Infinite K] [CharZero K] {cZ : Fin 8 → ℤ} {Plo Pup : MvPolynomial (Fin 8) K}
    (h : StageData cZ Plo Pup) {b : Fin 8} (hb : b = 2 ∨ b = 3) (hc0 : cZ 0 ≠ 0)
    (hcb : cZ 1 ≠ cZ b) :
    ∃ s : Fin 5 → K,
      G5Piv b (cubePull Plo (loLift (mobL s))) (cubePull Pup (upLift (mobL s))) := by
  have hb0 : (0 : Fin 8) ≠ b := by rcases hb with rfl | rfl <;> decide
  have hlb : lvLo b = 1 := by rcases hb with rfl | rfl <;> rfl
  set c : Fin 8 → K := fun v ↦ (cZ v : K) with hcdef
  have gl : ∀ v, grad Plo 0 v = c v := h.hgl
  have gu : ∀ v, grad Pup 0 v = c v := h.hgu
  have hc0' : c 0 ≠ 0 := by simpa [hcdef] using hc0
  have hd : c 1 - c b ≠ 0 := sub_ne_zero.mpr (fun e ↦ hcb (by simpa [hcdef] using e))
  have hl := h.hl
  have hu := h.hu
  have h0l := h.h0l
  have h0u := h.h0u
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

/-- **The stage-frame pair of a pair in the form (N)**: scale by `λ_k`, `c`, `c'` (first jets
`cZ`), then `G₅` with some `s`: the result has stage data and the five pivots are zero. -/
theorem stage_exists [Infinite K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K} {p q : K}
    (hN : PairNormN Plo Pup p q) (lam : Fin 5 → K) (c c' : K) (cZ : Fin 8 → ℤ)
    (hcl : ∀ v, c * lam (lvLo v) * segreVec p q 1 v = (cZ v : K))
    (hcu : ∀ v, c' * lam (lvUp v) * segreVec p q 1 v = (cZ v : K)) {b : Fin 8}
    (hb : b = 2 ∨ b = 3) (hc0 : cZ 0 ≠ 0) (hcb : cZ 1 ≠ cZ b) :
    ∃ s : Fin 5 → K, StageData cZ (stageLo lam c s Plo) (stageUp lam c' s Pup) ∧
      G5Piv b (stageLo lam c s Plo) (stageUp lam c' s Pup) := by
  obtain ⟨hl, hu, h0l, h0u, hgl, hgu, -, -, hT⟩ := hN
  have h1 := stageData_of_gauge hl hu h0l h0u hT (fun v ↦ by rw [hgl]) (fun v ↦ by rw [hgu])
    lam 0 c c' cZ hcl hcu
  obtain ⟨s, hs⟩ := g5_normalise' h1 hb hc0 hcb
  refine ⟨s, ?_, ?_⟩
  · rw [stageLo_eq_mob lam c s hl, stageUp_eq_mob lam c' s hu]
    exact stageData_mob h1 s
  · rw [stageLo_eq_mob lam c s hl, stageUp_eq_mob lam c' s hu]
    exact hs

/-! ## Agreement on the free parameters of a table -/

/-- The variable indices of a formal polynomial. -/
def fvars (p : FPoly) : List ℕ := p.flatMap fun t ↦ t.2.map Prod.fst

/-- A formal polynomial only depends on its variables. -/
theorem eval_congr_fvars {p : FPoly} {c c' : ℕ → K} (h : ∀ n ∈ fvars p, c n = c' n) :
    FPoly.eval p c = FPoly.eval p c' := by
  unfold FPoly.eval
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  have : FMono.eval t.2 c = FMono.eval t.2 c' := by
    unfold FMono.eval
    congr 1
    refine List.map_congr_left fun m hm ↦ ?_
    rw [h m.1 (by
      simp only [fvars, List.mem_flatMap, List.mem_map]
      exact ⟨t, ht, m, hm, rfl⟩)]
  rw [this]

/-- The coefficients of size `2, 3` are the table entries at the cfOf2 valuation. -/
theorem cf_eq_eval_subst {tbl : List (ℕ × FPoly)} {Plo Pup : MvPolynomial (Fin 8) K}
    (htbl : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf2 Plo Pup) = cfOf2 Plo Pup p.1) {l : List (Fin 8)}
    (hl : l ∈ ks2 ++ ks3) :
    cf Plo l.toFinset = FPoly.eval (subst tbl l) (cfOf2 Plo Pup) ∧
      cf Pup l.toFinset = FPoly.eval (substU tbl l) (cfOf2 Plo Pup) := by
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

/-- **Two stage pairs satisfying the same table agree up to size `3` once they agree on the free
parameters `ps` of the table** (every entry of `ks2 ++ ks3`, lower and upper, only involves
variables of `ps`). -/
theorem cf_agree_of_params {cZ : Fin 8 → ℤ} {tbl : List (ℕ × FPoly)} (ps : List ℕ)
    (hfv : ∀ l ∈ ks2 ++ ks3, (∀ n ∈ fvars (subst tbl l), n ∈ ps) ∧
      ∀ n ∈ fvars (substU tbl l), n ∈ ps)
    {P1lo P1up P2lo P2up : MvPolynomial (Fin 8) K} (h1 : StageData cZ P1lo P1up)
    (h2 : StageData cZ P2lo P2up)
    (ht1 : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf2 P1lo P1up) = cfOf2 P1lo P1up p.1)
    (ht2 : ∀ p ∈ tbl, FPoly.eval p.2 (cfOf2 P2lo P2up) = cfOf2 P2lo P2up p.1)
    (hpar : ∀ n ∈ ps, cfOf2 P1lo P1up n = cfOf2 P2lo P2up n) (T : Finset (Fin 8))
    (hT : T.card ≤ 3) : cf P1lo T = cf P2lo T ∧ cf P1up T = cf P2up T := by
  interval_cases hc : T.card
  · obtain rfl := Finset.card_eq_zero.mp hc
    rw [cf_empty_of_zero h1.hl h1.h0l, cf_empty_of_zero h1.hu h1.h0u,
      cf_empty_of_zero h2.hl h2.h0l, cf_empty_of_zero h2.hu h2.h0u]
    simp
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    rw [cf, cf, cf, cf, ← grad_zero_eq_coeff, ← grad_zero_eq_coeff, ← grad_zero_eq_coeff,
      ← grad_zero_eq_coeff, h1.hgl, h1.hgu, h2.hgl, h2.hgu]
    simp
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk2.2.1 T).mpr hc)
    have hl' := List.mem_append_left ks3 hl
    obtain ⟨a1, a2⟩ := cf_eq_eval_subst ht1 hl'
    obtain ⟨b1, b2⟩ := cf_eq_eval_subst ht2 hl'
    obtain ⟨f1, f2⟩ := hfv l hl'
    rw [a1, a2, b1, b2, eval_congr_fvars (c' := cfOf2 P2lo P2up) fun n hn ↦ hpar n (f1 n hn),
      eval_congr_fvars (c' := cfOf2 P2lo P2up) fun n hn ↦ hpar n (f2 n hn)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((ksOk3.2.1 T).mpr hc)
    have hl' := List.mem_append_right ks2 hl
    obtain ⟨a1, a2⟩ := cf_eq_eval_subst ht1 hl'
    obtain ⟨b1, b2⟩ := cf_eq_eval_subst ht2 hl'
    obtain ⟨f1, f2⟩ := hfv l hl'
    rw [a1, a2, b1, b2, eval_congr_fvars (c' := cfOf2 P2lo P2up) fun n hn ↦ hpar n (f1 n hn),
      eval_congr_fvars (c' := cfOf2 P2lo P2up) fun n hn ↦ hpar n (f2 n hn)]
    exact ⟨rfl, rfl⟩

/-! ## Rigidity in the original frame -/

/-- The inverse level gauge of `(λ_k, 0, s_k, 1)`: `(λ_k⁻¹, 0, −s_k λ_k⁻¹, 1)`. -/
def invL (lam s : Fin 5 → K) : Fin 5 → K × K × K × K :=
  triL (fun k ↦ (lam k)⁻¹) (fun k ↦ -(s k) * (lam k)⁻¹)

theorem gdet_invL {lam : Fin 5 → K} (hlam : ∀ k, lam k ≠ 0) (s : Fin 5 → K) (k : Fin 5) :
    gdet (invL lam s k) ≠ 0 :=
  gdet_triL (fun k ↦ inv_ne_zero (hlam k)) _ k

/-- The gauge composed with its inverse is the identity. -/
theorem gmul_triL_invL {lam : Fin 5 → K} (hlam : ∀ k, lam k ≠ 0) (s : Fin 5 → K) (k : Fin 5) :
    gmul (triL lam s k) (invL lam s k) = (1, 0, 0, 1) := by
  have := hlam k
  simp only [gmul, triL, invL, Prod.mk.injEq]
  refine ⟨by simp [this], by ring, by field_simp; ring, by ring⟩

theorem stage_inv_lo [Infinite K] {lam : Fin 5 → K} (hlam : ∀ k, lam k ≠ 0) (s : Fin 5 → K)
    {c : K} (hc : c ≠ 0) {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    P = C c⁻¹ * cubePull (stageLo lam c s P) (loLift (invL lam s)) := by
  rw [stageLo, cubePull_C_mul, cubePull_cubePull hP]
  have : (fun v ↦ gmul (loLift (triL lam s) v) (loLift (invL lam s) v)) =
      fun _ ↦ ((1 : K), 0, 0, 1) := by
    funext v
    rw [loLift_apply, loLift_apply]
    exact gmul_triL_invL hlam s _
  rw [this, cubePull_id hP, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]

theorem stage_inv_up [Infinite K] {lam : Fin 5 → K} (hlam : ∀ k, lam k ≠ 0) (s : Fin 5 → K)
    {c : K} (hc : c ≠ 0) {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    P = C c⁻¹ * cubePull (stageUp lam c s P) (upLift (invL lam s)) := by
  rw [stageUp, cubePull_C_mul, cubePull_cubePull hP]
  have : (fun v ↦ gmul (upLift (triL lam s) v) (upLift (invL lam s) v)) =
      fun _ ↦ ((1 : K), 0, 0, 1) := by
    funext v
    rw [upLift_apply, upLift_apply]
    exact gmul_triL_invL hlam s _
  rw [this, cubePull_id hP, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]

/-- **Rigidity in the original frame.** A pair `(Plo, Pup)` in the form (N) whose stage-frame image
`(stageLo lam c s Plo, stageUp lam c' s Pup)` agrees up to size `3` with a consistent stage-frame pair
`(Clo, Cup)` is the inverse-gauge image of `(Clo, Cup)`:
`Plo = C c⁻¹ · Clo ∘ loLift (invL lam s)`, `Pup = C c'⁻¹ · Cup ∘ upLift (invL lam s)`. -/
theorem pair_transport [IsAlgClosed K] [CharZero K] (hHi : PairKerHi (K := K))
    {Plo Pup : MvPolynomial (Fin 8) K} {p q : K} (hN : PairNormN Plo Pup p q)
    {lam : Fin 5 → K} (hlam : ∀ k, lam k ≠ 0) (s : Fin 5 → K) {c c' : K} (hc : c ≠ 0)
    (hc' : c' ≠ 0) {Clo Cup : MvPolynomial (Fin 8) K} (hCl : PolyMA Clo) (hCu : PolyMA Cup)
    (h0Cl : MvPolynomial.eval (fun _ ↦ (0 : K)) Clo = 0)
    (h0Cu : MvPolynomial.eval (fun _ ↦ (0 : K)) Cup = 0) (hCT : PairTower Clo Cup)
    (hag : ∀ T : Finset (Fin 8), T.card ≤ 3 →
      cf (stageLo lam c s Plo) T = cf Clo T ∧ cf (stageUp lam c' s Pup) T = cf Cup T) :
    Plo = C c⁻¹ * cubePull Clo (loLift (invL lam s)) ∧
      Pup = C c'⁻¹ * cubePull Cup (upLift (invL lam s)) := by
  have hInf : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hl, hu, h0l, h0u, hgl, hgu, hp, hq, hT⟩ := hN
  have eLo := stage_inv_lo hlam s hc hl
  have eUp := stage_inv_up hlam s hc' hu
  have hμ : ∀ k, (invL lam s k).2.1 = 0 := fun k ↦ rfl
  have hd : ∀ k, (invL lam s k).2.2.2 ≠ 0 := fun k ↦ one_ne_zero
  have hagR : ∀ T : Finset (Fin 8), T.card ≤ 3 →
      cf Plo T = cf (C c⁻¹ * cubePull Clo (loLift (invL lam s))) T ∧
      cf Pup T = cf (C c'⁻¹ * cubePull Cup (upLift (invL lam s))) T := by
    intro T hT3
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [eLo]
      rw [cf_C_mul, cf_C_mul, invL, loLift_triL, cf_tri_congr _ _ (fun S hS ↦ (hag S hS).1) hT3]
    · conv_lhs => rw [eUp]
      rw [cf_C_mul, cf_C_mul, invL, upLift_triL, cf_tri_congr _ _ (fun S hS ↦ (hag S hS).2) hT3]
  have hNR : PairNormN (C c⁻¹ * cubePull Clo (loLift (invL lam s)))
      (C c'⁻¹ * cubePull Cup (upLift (invL lam s))) p q := by
    refine ⟨polyMA_C_mul_cubePull' _ _ _, polyMA_C_mul_cubePull' _ _ _,
      eval_zero_C_mul_cubePull hCl h0Cl _ (fun k ↦ hμ _) _,
      eval_zero_C_mul_cubePull hCu h0Cu _ (fun k ↦ hμ _) _, ?_, ?_, hp, hq,
      pairTower_levelLift hCl hCu h0Cl h0Cu hCT (invL lam s) hμ hd _ _⟩
    · funext v
      rw [grad_zero_eq_coeff, ← cf, ← (hagR {v} (by simp)).1, cf, ← grad_zero_eq_coeff, hgl]
    · funext v
      rw [grad_zero_eq_coeff, ← cf, ← (hagR {v} (by simp)).2, cf, ← grad_zero_eq_coeff, hgu]
  have := pair_rig hHi ⟨hl, hu, h0l, h0u, hgl, hgu, hp, hq, hT⟩ hNR hagR
  exact this

end

end IntegrableSystems.CubeType.O2Thm12PairLevel
