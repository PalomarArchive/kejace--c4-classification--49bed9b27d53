module

import IntegrableSystems.Classification.CubeTypeO2CandidateAgree
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairEAgree
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairKernels

/-!
# Theorem 10 (e): the sign class `(1, 1)` for pairs (ticket O2F-23)

**`thm12PairE`** (`K` algebraically closed of characteristic `0`): every pair in the form (N) at
`(p, q) = (1, 1)` is `(C c · irrPoly a ∘ loLift μ, C c' · irrPoly a ∘ upLift μ)` with `a` a Theorem 10
representative.

Stage frame: `lam k = (−1)^k`, lower scalar `−1`, upper `+1` give the first jet `cZe`; `G₅` with the
pivots of `G5PivE` (`g5_normaliseE`). With `β = c 33`:

* `β ≠ 0`: `agreeE_pos`; candidate `Rb β = L + β Q_e(−1)` (lower) and its `G₅`-image (upper);
  `edgeE_pull` identifies it with `.excEdge`;
* `β = 0`: `agreeE_zero` (up to size `4`, `pair_transport4`); candidate `oddP cZe σ`, `σ² = −c 7`: the
  binomial `.binom 15 1` if `σ ≠ 0`, the affine representative if `σ = 0`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairE

open O2CandidateAgree
open Function Finset MvPolynomial JetCert TropicalCross
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Ident
  O2Thm5Statement O2Thm5KernelBridge O2Thm5SignCase O2Thm5ParamRig O2SepIrr O2PairTower
  O2Thm12Pair O2Thm12 O2Thm12Rigidity O2Thm12PairParam O2Thm12PairGauge O2Thm12PairRig
  O2Thm12PairA O2Thm12PairStage QuarticBinomials O2Thm12PairSign O2Thm12PairEGauge
  O2Thm12PairESub O2Thm12PairEStage O2Thm5CaseE O2Thm12Stage O2Thm12PairECoef O2Thm12PairLevel
  O2Thm12PairEAgree O2Thm12PairEIdent O2Thm12PairKernels O2Thm12PairCases

set_option maxRecDepth 100000

noncomputable section

variable {K : Type*} [Field K]

/-- The stage frame of a pair at `(1, 1)` with the pivots of `G5PivE` zero. -/
theorem stage_existsE [Infinite K] [CharZero K] {Plo Pup : MvPolynomial (Fin 8) K} {p q : K}
    (hN : PairNormN Plo Pup p q) (lam : Fin 5 → K) (c c' : K)
    (hcl : ∀ v, c * lam (lvLo v) * segreVec p q 1 v = (M1M1M1S1.cZ v : K))
    (hcu : ∀ v, c' * lam (lvUp v) * segreVec p q 1 v = (M1M1M1S1.cZ v : K)) :
    ∃ s : Fin 5 → K, StageData M1M1M1S1.cZ (stageLo lam c s Plo) (stageUp lam c' s Pup) ∧
      G5PivE (stageLo lam c s Plo) (stageUp lam c' s Pup) := by
  obtain ⟨hl, hu, h0l, h0u, hgl, hgu, -, -, hT⟩ := hN
  have h1 := stageData_of_gauge hl hu h0l h0u hT (fun v ↦ by rw [hgl]) (fun v ↦ by rw [hgu])
    lam 0 c c' M1M1M1S1.cZ hcl hcu
  have hc0 : ((M1M1M1S1.cZ 0 : ℤ) : K) ≠ 0 := by simp [M1M1M1S1.cZ]
  have hc1 : ((M1M1M1S1.cZ 1 : ℤ) : K) ≠ 0 := by simp [M1M1M1S1.cZ]
  have hc12 : ((M1M1M1S1.cZ 1 : ℤ) : K) + ((M1M1M1S1.cZ 2 : ℤ) : K) ≠ 0 := by
    simp [M1M1M1S1.cZ]
  obtain ⟨s, hs⟩ := g5_normaliseE (fun v ↦ ((M1M1M1S1.cZ v : ℤ) : K)) h1.hl h1.hu h1.h0l h1.h0u
    h1.hgl h1.hgu hc0 hc1 hc12
  refine ⟨s, ?_, ?_⟩
  · rw [stageLo_eq_mob lam c s hl, stageUp_eq_mob lam c' s hu]
    exact stageData_mob h1 s
  · rw [stageLo_eq_mob lam c s hl, stageUp_eq_mob lam c' s hu]
    exact hs

/-- **Rigidity in the original frame from agreement up to size `4`.** -/
theorem pair_transport4 [IsAlgClosed K] [CharZero K] (hHi : PairKerHi (K := K))
    {Plo Pup : MvPolynomial (Fin 8) K} {p q : K} (hN : PairNormN Plo Pup p q)
    {lam : Fin 5 → K} (hlam : ∀ k, lam k ≠ 0) (s : Fin 5 → K) {c c' : K} (hc : c ≠ 0)
    (hc' : c' ≠ 0) {Clo Cup : MvPolynomial (Fin 8) K} (hCl : PolyMA Clo) (hCu : PolyMA Cup)
    (h0Cl : MvPolynomial.eval (fun _ ↦ (0 : K)) Clo = 0)
    (h0Cu : MvPolynomial.eval (fun _ ↦ (0 : K)) Cup = 0) (hCT : PairTower Clo Cup)
    (hag : ∀ T : Finset (Fin 8), T.card ≤ 4 →
      cf (stageLo lam c s Plo) T = cf Clo T ∧ cf (stageUp lam c' s Pup) T = cf Cup T) :
    Plo = C c⁻¹ * cubePull Clo (loLift (invL lam s)) ∧
      Pup = C c'⁻¹ * cubePull Cup (upLift (invL lam s)) := by
  have hInf : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hl, hu, h0l, h0u, hgl, hgu, hp, hq, hT⟩ := hN
  have eLo := stage_inv_lo hlam s hc hl
  have eUp := stage_inv_up hlam s hc' hu
  have hμ : ∀ k, (invL lam s k).2.1 = 0 := fun k ↦ rfl
  have hd : ∀ k, (invL lam s k).2.2.2 ≠ 0 := fun k ↦ one_ne_zero
  have hagR : ∀ T : Finset (Fin 8), T.card ≤ 4 →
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
  exact pair_rig4 hHi ⟨hl, hu, h0l, h0u, hgl, hgu, hp, hq, hT⟩ hNR hagR

theorem Rb_eq [Infinite K] (β : K) : Rb β = linP cZe + C β * qeM := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [Rb, eval_candP]
  simp only [map_add, map_mul, eval_C, eval_linP, qeM, map_sub, map_neg, eval_X]
  ring

theorem cf_cubePull_lin [Infinite K] (lam : Fin 5 → K) (c : K) (T : Finset (Fin 8)) (P : MvPolynomial (Fin 8) K) :
    cf (C c * cubePull P (loLift (triL lam 0))) T = c * ((∏ v ∈ T, lam (lvLo v)) * cf P T) := by
  rw [cf_C_mul, loLift_triL]
  have : (fun v ↦ (lam (lvLo v), (0 : K), (0 : Fin 5 → K) (lvLo v), (1 : K))) =
      fun v ↦ ((fun v ↦ lam (lvLo v)) v, 0, (fun _ ↦ (0 : K)) v, 1) := rfl
  rw [this, cf_tri, cfTri, Finset.sum_eq_single T]
  · simp
  · intro S hS hne
    obtain ⟨v, hv⟩ : (T \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
      intro h
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) h)
    rw [Finset.prod_eq_zero hv rfl, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h

/-- The conclusion of Theorem 10. -/
def GoalE (Plo Pup : MvPolynomial (Fin 8) K) : Prop :=
  ∃ a : IrrRep K, T10Rep a ∧ ∃ μ : Fin 5 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧
    ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ Plo = C c * cubePull (irrPoly a) (loLift μ) ∧
      Pup = C c' * cubePull (irrPoly a) (upLift μ)

/-- The level signs. -/
def lamE : Fin 5 → K := ![1, -1, 1, -1, 1]

theorem lamE_ne (k : Fin 5) : (lamE k : K) ≠ 0 := by
  fin_cases k <;> simp [lamE]

theorem hcl_E : ∀ v, (-1 : K) * lamE (lvLo v) * segreVec 1 1 1 v = (M1M1M1S1.cZ v : K) := by
  intro v; fin_cases v <;> simp [lamE, lvLo, segreVec, M1M1M1S1.cZ]

theorem hcu_E : ∀ v, (1 : K) * lamE (lvUp v) * segreVec 1 1 1 v = (M1M1M1S1.cZ v : K) := by
  intro v; fin_cases v <;> simp [lamE, lvUp, segreVec, M1M1M1S1.cZ]

theorem rb_facts [IsAlgClosed K] [CharZero K] {β : K} (hβ : β ≠ 0) :
    PolyMA (Rb β) ∧ GenericAgree (evalP (Rb β)) ∧ MvPolynomial.eval (fun _ ↦ (0 : K)) (Rb β) = 0 ∧
      ∀ v, grad (Rb β) 0 v = (cZe v : K) := by
  have : Infinite K := IsAlgClosed.instInfinite
  have h0 : MvPolynomial.eval (fun _ ↦ (0 : K)) (Rb β) = 0 := by
    rw [Rb_eq]; simp [linP, qeM]
  refine ⟨?_, ?_, h0, fun v ↦ ?_⟩
  · rw [Rb_eq, edgeCandE_eq hβ]
    exact U0Family.polyMA (k := .edge)
      ⟨β, -1, 1, 1 / β, hβ, neg_ne_zero.mpr one_ne_zero, one_ne_zero, rfl⟩
  · rw [Rb_eq, edgeCandE_eq hβ]
    exact genericAgree_of_u0Family (k := .edge)
      ⟨β, -1, 1, 1 / β, hβ, neg_ne_zero.mpr one_ne_zero, one_ne_zero, rfl⟩
  · rw [grad_zero_eq_coeff, ← cf, cf_Rb_single]

theorem branch_pos [IsAlgClosed K] [CharZero K] (hHi : PairKerHi (K := K))
    {Plo Pup : MvPolynomial (Fin 8) K} (hN : PairNormN Plo Pup 1 1) (s : Fin 5 → K)
    (hS : StageData M1M1M1S1.cZ (stageLo lamE (-1) s Plo) (stageUp lamE 1 s Pup))
    (hpiv : G5PivE (stageLo lamE (-1) s Plo) (stageUp lamE 1 s Pup))
    (hβ : cfOf2 (stageLo lamE (-1) s Plo) (stageUp lamE 1 s Pup) 33 ≠ 0) : GoalE Plo Pup := by
  have hInf : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨β, hb⟩ : ∃ β, cfOf2 (stageLo lamE (-1) s Plo) (stageUp lamE 1 s Pup) 33 = β := ⟨_, rfl⟩
  rw [hb] at hβ
  obtain ⟨hM, hG, h0, hg⟩ := rb_facts hβ
  have hRR : StageData M1M1M1S1.cZ (Rb β) (Rb β) :=
    ⟨hM, hM, h0, h0, hg, hg, pairTower_diag hM hG h0⟩
  have hC := stageData_mob hRR (sE β)
  have hag : ∀ T : Finset (Fin 8), T.card ≤ 3 →
      cf (stageLo lamE (-1) s Plo) T =
        cf (cubePull (Rb β) (loLift (mobL (sE β)))) T ∧
      cf (stageUp lamE 1 s Pup) T = cf (cubePull (Rb β) (upLift (mobL (sE β)))) T :=
    fun T hT ↦ agreeE_pos hS hpiv hb hβ T hT
  have hc1 : (-1 : K) ≠ 0 := by norm_num
  have hc2 : (1 : K) ≠ 0 := one_ne_zero
  obtain ⟨e1, e2⟩ := pair_transport hHi hN lamE_ne s hc1 hc2 hC.hl hC.hu hC.h0l hC.h0u hC.hT hag
  have hE : PolyMA (irrPoly (IrrRep.excEdge : IrrRep K)) := polyMA_irrPoly _
  have hRb : Rb β = C β⁻¹ * cubePull (irrPoly (IrrRep.excEdge : IrrRep K))
      (fun _ ↦ (-β, 0, 0, 1)) := by
    rw [Rb_eq]; exact edgeE_pull hβ
  have hμ0 : gdet ((-β : K), (0 : K), (0 : K), (1 : K)) ≠ 0 := by
    simp [gdet, hβ]
  refine ⟨.excEdge, ⟨trivial, fun γ h ↦ by cases h⟩,
    fun k ↦ gmul ((-β, 0, 0, 1)) (gmul (mobL (sE β) k) (invL lamE s k)), ?_,
    (-1 : K)⁻¹ * β⁻¹, (1 : K)⁻¹ * β⁻¹, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [gdet_gmul, gdet_gmul]
    exact mul_ne_zero hμ0 (mul_ne_zero (gdet_mobL _ k) (gdet_invL lamE_ne s k))
  · exact mul_ne_zero (by norm_num) (inv_ne_zero hβ)
  · exact mul_ne_zero (by norm_num) (inv_ne_zero hβ)
  · rw [e1, cubePull_cubePull hM, hRb, cubePull_C_mul, cubePull_cubePull hE, ← mul_assoc, ← C_mul]
    congr 2
  · rw [e2, cubePull_cubePull hM, hRb, cubePull_C_mul, cubePull_cubePull hE, ← mul_assoc, ← C_mul]
    congr 2

theorem cf_cubePull_lin_up [Infinite K] (lam : Fin 5 → K) (c : K) (T : Finset (Fin 8))
    (P : MvPolynomial (Fin 8) K) :
    cf (C c * cubePull P (upLift (triL lam 0))) T = c * ((∏ v ∈ T, lam (lvUp v)) * cf P T) := by
  rw [cf_C_mul, upLift_triL]
  have : (fun v ↦ (lam (lvUp v), (0 : K), (0 : Fin 5 → K) (lvUp v), (1 : K))) =
      fun v ↦ ((fun v ↦ lam (lvUp v)) v, 0, (fun _ ↦ (0 : K)) v, 1) := rfl
  rw [this, cf_tri, cfTri, Finset.sum_eq_single T]
  · simp
  · intro S hS hne
    obtain ⟨v, hv⟩ : (T \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
      intro h
      exact hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) h)
    rw [Finset.prod_eq_zero hv rfl, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h

theorem branch_zero [IsAlgClosed K] [CharZero K] (hHi : PairKerHi (K := K))
    {Plo Pup : MvPolynomial (Fin 8) K} (hN : PairNormN Plo Pup 1 1) (s : Fin 5 → K)
    (hS : StageData M1M1M1S1.cZ (stageLo lamE (-1) s Plo) (stageUp lamE 1 s Pup))
    (hpiv : G5PivE (stageLo lamE (-1) s Plo) (stageUp lamE 1 s Pup))
    (hβ : cfOf2 (stageLo lamE (-1) s Plo) (stageUp lamE 1 s Pup) 129 = 0) : GoalE Plo Pup := by
  have hInf : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_eq_mul_self
    (((cZe 0 * cZe 1 * cZe 2 : ℤ) : K) *
      cfOf2 (stageLo lamE (-1) s Plo) (stageUp lamE 1 s Pup) 7)
  have hσ' : σ ^ 2 = ((cZe 0 * cZe 1 * cZe 2 : ℤ) : K) *
      cfOf2 (stageLo lamE (-1) s Plo) (stageUp lamE 1 s Pup) 7 := by rw [hσ]; ring
  have hc1 : (-1 : K) ≠ 0 := by norm_num
  have hc2 : (1 : K) ≠ 0 := one_ne_zero
  have hag0 := fun T (hT : T.card ≤ 4) ↦ agreeE_zero hS hpiv hβ hσ' T hT
  by_cases hσ0 : σ = 0
  · subst hσ0
    have hL : PolyMA (linL (1 : K) 1) := polyMA_candP _ _ _
    have hLN := pairNormN_linL (K := K) (p := 1) (q := 1) one_ne_zero one_ne_zero
    have hC0 : StageData M1M1M1S1.cZ (stageLo lamE (-1) 0 (linL (1 : K) 1))
        (stageUp lamE 1 0 (linL (1 : K) 1)) :=
      stageData_of_gauge hLN.1 hLN.2.1 hLN.2.2.1 hLN.2.2.2.1 hLN.2.2.2.2.2.2.2.2
        (fun v ↦ by rw [hLN.2.2.2.2.1]) (fun v ↦ by rw [hLN.2.2.2.2.2.1])
        lamE 0 (-1) 1 M1M1M1S1.cZ hcl_E hcu_E
    have hLc : ∀ T : Finset (Fin 8), T.card ≠ 1 → cf (linL (1 : K) 1) T = 0 := fun T hT ↦ by
      rw [linL, cf_candP, cfLin, if_neg hT]; simp [qeC]
    have hag : ∀ T : Finset (Fin 8), T.card ≤ 4 →
        cf (stageLo lamE (-1) s Plo) T = cf (stageLo lamE (-1) 0 (linL (1 : K) 1)) T ∧
        cf (stageUp lamE 1 s Pup) T = cf (stageUp lamE 1 0 (linL (1 : K) 1)) T := by
      intro T hT
      obtain ⟨a1, a2⟩ := hag0 T hT
      rw [a1, a2]
      have gl : ∀ v, grad (stageLo lamE (-1) 0 (linL (1 : K) 1)) 0 v = (cZe v : K) := hC0.hgl
      have gu : ∀ v, grad (stageUp lamE 1 0 (linL (1 : K) 1)) 0 v = (cZe v : K) := hC0.hgu
      interval_cases hc' : T.card
      · obtain rfl := Finset.card_eq_zero.mp hc'
        rw [cf_empty_of_zero hC0.hl hC0.h0l, cf_empty_of_zero hC0.hu hC0.h0u]
        simp [oddCoef]
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc'
        rw [cf, cf, ← grad_zero_eq_coeff, ← grad_zero_eq_coeff, gl, gu]
        simp [oddCoef]
      · have h2 : ¬ Odd 2 := by decide
        have hne : T.card ≠ 1 := by omega
        unfold stageLo stageUp
        rw [cf_cubePull_lin, cf_cubePull_lin_up, hLc T hne]
        simp [oddCoef, hc', h2]
      · have hne : T.card ≠ 1 := by omega
        unfold stageLo stageUp
        rw [cf_cubePull_lin, cf_cubePull_lin_up, hLc T hne]
        simp [oddCoef, hc']
      · have h4 : ¬ Odd 4 := by decide
        have hne : T.card ≠ 1 := by omega
        unfold stageLo stageUp
        rw [cf_cubePull_lin, cf_cubePull_lin_up, hLc T hne]
        simp [oddCoef, hc', h4]
    obtain ⟨e1, e2⟩ := pair_transport4 hHi hN lamE_ne s hc1 hc2 hC0.hl hC0.hu hC0.h0l hC0.h0u
      hC0.hT hag
    have hLeq := linL_eq (K := K) (p := 1) (q := 1) one_ne_zero one_ne_zero
    refine ⟨.hom (.affine 1⁻¹ 1⁻¹ 1), t10Rep_affine (inv_ne_zero one_ne_zero)
      (inv_ne_zero one_ne_zero) one_ne_zero, fun k ↦ gmul (triL lamE 0 k) (invL lamE s k), ?_,
      (-1 : K)⁻¹ * (-1) * (1 * 1), (1 : K)⁻¹ * 1 * (1 * 1), ?_, ?_, ?_, ?_⟩
    · intro k
      rw [gdet_gmul]
      exact mul_ne_zero (gdet_triL lamE_ne _ k) (gdet_invL lamE_ne s k)
    · norm_num
    · norm_num
    · rw [e1]
      unfold stageLo
      rw [cubePull_C_mul, cubePull_cubePull hL, hLeq, cubePull_C_mul]
      have : (fun v ↦ gmul (loLift (triL lamE (0 : Fin 5 → K)) v) (loLift (invL lamE s) v)) =
          loLift (fun k ↦ gmul (triL lamE 0 k) (invL lamE s k)) := by
        funext v; rw [loLift_apply, loLift_apply, loLift_apply]
      rw [this]
      simp only [map_mul]; ring
    · rw [e2]
      unfold stageUp
      rw [cubePull_C_mul, cubePull_cubePull hL, hLeq, cubePull_C_mul]
      have : (fun v ↦ gmul (upLift (triL lamE (0 : Fin 5 → K)) v) (upLift (invL lamE s) v)) =
          upLift (fun k ↦ gmul (triL lamE 0 k) (invL lamE s k)) := by
        funext v; rw [upLift_apply, upLift_apply, upLift_apply]
      rw [this]
      simp only [map_mul]; ring
  · have hs := signOf_cZe
    have h2σ : (2 : K) * σ ≠ 0 := mul_ne_zero two_ne_zero hσ0
    have hirr := genericAgree_oddP' (K := K) (i := 15) (by decide) signOf_cZe (p := -1) (q := -1)
      (r := -1) (by norm_num) (by norm_num) (by norm_num) (by decide) σ
    have hg : ∀ v, grad (oddP cZe σ) 0 v = (M1M1M1S1.cZ v : K) := fun v ↦ by rw [grad_oddP]; rfl
    have hRR : StageData M1M1M1S1.cZ (oddP cZe σ) (oddP cZe σ) :=
      ⟨polyMA_oddP _ _, polyMA_oddP _ _, eval_zero_oddP _ _, eval_zero_oddP _ _, hg, hg,
        pairTower_diag (polyMA_oddP _ _) hirr (eval_zero_oddP _ _)⟩
    have hag : ∀ T : Finset (Fin 8), T.card ≤ 4 →
        cf (stageLo lamE (-1) s Plo) T = cf (oddP cZe σ) T ∧
        cf (stageUp lamE 1 s Pup) T = cf (oddP cZe σ) T := fun T hT ↦ by
      rw [cf_oddP]; exact hag0 T hT
    obtain ⟨e1, e2⟩ := pair_transport4 hHi hN lamE_ne s hc1 hc2 hRR.hl hRR.hu hRR.h0l hRR.h0u
      hRR.hT hag
    have hrep : oddP cZe σ = C (2 * σ)⁻¹ * cubePull (binomialPoly 15 (1 : K))
        (fun _ ↦ (σ, 1, -σ, 1)) := by
      rw [← two_mul_oddP_eq_cubePull hs σ, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h2σ, C_1, one_mul]
    have hB : PolyMA (binomialPoly 15 (1 : K)) := polyMA_irrPoly (IrrRep.binom 15 1)
    have hμ0 : gdet (σ, (1 : K), -σ, (1 : K)) ≠ 0 := by
      simp only [gdet]; intro h; apply h2σ; linear_combination h
    refine ⟨.binom 15 1, ⟨⟨by decide, one_ne_zero⟩, fun γ h ↦ by cases h⟩,
      fun k ↦ gmul (σ, 1, -σ, 1) (invL lamE s k), ?_,
      (-1 : K)⁻¹ * (2 * σ)⁻¹, (1 : K)⁻¹ * (2 * σ)⁻¹, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [gdet_gmul]
      exact mul_ne_zero hμ0 (gdet_invL lamE_ne s k)
    · exact mul_ne_zero (by norm_num) (inv_ne_zero h2σ)
    · exact mul_ne_zero (by norm_num) (inv_ne_zero h2σ)
    · rw [e1, hrep, cubePull_C_mul, cubePull_cubePull hB, ← mul_assoc, ← C_mul]
      congr 2
    · rw [e2, hrep, cubePull_C_mul, cubePull_cubePull hB, ← mul_assoc, ← C_mul]
      congr 2

/-- **Theorem 10 (e)** (`K` algebraically closed of characteristic `0`). -/
theorem thm12PairE [IsAlgClosed K] [CharZero K] : Thm12PairE (K := K) := by
  intro Plo Pup p q hN ⟨hp, hq⟩
  subst hp
  subst hq
  have hInf : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨s, hS, hpiv⟩ := stage_existsE hN lamE (-1) 1 hcl_E hcu_E
  by_cases h33 : cfOf2 (stageLo lamE (-1) s Plo) (stageUp lamE 1 s Pup) 33 = 0
  · obtain ⟨-, -, -, -, -, e33, -⟩ := chainE hS.hl hS.hu hS.hT hS.h0l hS.h0u hS.hgl hS.hgu hpiv
    exact branch_zero pairKerHi hN s hS hpiv (by linear_combination e33 - h33)
  · exact branch_pos pairKerHi hN s hS hpiv h33

end

end IntegrableSystems.CubeType.O2Thm12PairE
