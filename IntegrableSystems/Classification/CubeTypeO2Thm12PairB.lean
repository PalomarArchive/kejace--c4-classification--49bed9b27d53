module

import IntegrableSystems.Classification.CubeTypeO2CandidateAgree
public import IntegrableSystems.Classification.CubeTypeO2Thm12PairKernels

/-!
# Theorem 10 (b): the line `p = 1`, `q² ≠ 1` (O2F-20)

Notes `docs/conjectures/o2-thm12-lean.md` §6.4.

The edge pair is `(L − μ Q_e(q), L + μ Q_e(q))` with `L = L_{1,q,1}`.  For `μ ≠ 0` it is a pair
of level frames of the edge quadric `R = u0EdgeQuad 1 r 0`, `r = −1/q`:
`L − μ Q_e = −μq² · R(−ⁿ x + t)` and `L + μ Q_e = μq² · R(⁺ⁿ x + t)` with
`t = −1/(μ (q − 1))` (the signs `(−1)^k` per level), by direct evaluation (this replaces the
tower `E∘ν` of the ticket, and avoids the translation constraints at different levels: the
translation is common to all levels, which needs `q ≠ 1`).

The six pivots `[3, 17, 129, 18, 656, 80]` give a `6 × 6` system (determinant `2q³`), solved by
`solveSB`, and pair rigidity (`pair_eq_of_kernels`) with the kernels of `PairKernels`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairB

open O2CandidateAgree
open Function Finset MvPolynomial
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5ParamRig
  O2Thm5Statement O2Thm5Ident O2SepIrr O2Thm5KernelBridge O2PairTable O2Thm12Pair O2PairTower O2Thm12
  O2Thm12Rigidity O2Thm12PairParam O2Thm12PairGauge O2Thm12PairRig O2Thm12PairA
  O2Thm12PairComb O2Thm12PairKernels O2Thm12PairCases JetCert TropicalCross

noncomputable section

variable {K : Type*} [Field K]

/-- The pivots on the line `p = 1`. -/
def gBpiv : List ℕ := [3, 17, 129, 18, 656, 80]

/-- The edge parameter matching the six pivot values. -/
def muB (q : K) (v : Fin 6 → K) : K :=
  v 5 - 2 * ((q * (v 1 + v 3) - v 0) / (2 * q ^ 2))

/-- The level Möbius parameters matching the six pivot values. -/
def solveSB (q : K) (v : Fin 6 → K) : Fin 5 → K :=
  let s2 := (q * (v 1 + v 3) - v 0) / (2 * q ^ 2)
  let s0 := v 1 - q * s2
  let s1 := v 3 - q * s2
  let s3 := (v 2 - s0 + muB q v * q) / q
  ![s0, s1, s2, s3, v 4 - s3]

theorem decodeSet_gB :
    decodeSet 3 = {0, 1} ∧ decodeSet 17 = {0, 4} ∧ decodeSet 129 = {0, 7} ∧ decodeSet 18 = {1, 4} ∧
      decodeSet (656 - 512) = {4, 7} ∧ decodeSet 80 = {4, 6} := by decide

theorem pivTwo_gB : PivTwo gBpiv := by
  unfold PivTwo gBpiv; decide

/-- The candidate. -/
abbrev cand (q μ : K) : MvPolynomial (Fin 8) K := candP (segreVec 1 q 1) μ q

theorem eval_zero_cand (q μ : K) : MvPolynomial.eval (fun _ ↦ (0 : K)) (cand q μ) = 0 := by
  rw [eval_zero_eq_cf (polyMA_candP _ _ _), cf_candP]
  simp (config := { decide := true }) [cfLin, qeC, segreVec]

theorem grad_cand (q μ : K) : grad (cand q μ) 0 = segreVec 1 q 1 := by
  funext v
  rw [grad_zero_eq_coeff, ← cf, cf_candP]
  fin_cases v <;> simp (config := { decide := true }) [cfLin, qeC]

theorem cf_mob_cand [Infinite K] (q μ : K) (lv : Fin 8 → Fin 5) (s : Fin 5 → K) {a b : Fin 8}
    (hab : a ≠ b) :
    cf (cubePull (cand q μ) fun v ↦ ((1 : K), 0, s (lv v), 1)) {a, b} =
      μ * qeC q {a, b} + s (lv b) * segreVec 1 q 1 a + s (lv a) * segreVec 1 q 1 b := by
  rw [cf_mob_pair (polyMA_candP _ _ _) (eval_zero_cand q μ) lv s hab, cf_candP, cfLin,
    Finset.card_pair hab, grad_cand]
  simp

/-! ## The pair tower of the candidate -/

section Tower

variable [IsAlgClosed K] [CharZero K]

theorem pairNormN_cand_zero {q : K} (hq : q ≠ 0) :
    PairNormN (cand q 0) (cand q 0) 1 q := by
  have h := pairNormN_linL (K := K) (p := 1) one_ne_zero hq
  have e : cand q 0 = linL 1 q := by
    rw [cand, linL, candP_zero_eq one_ne_zero hq one_ne_zero, candP_zero_eq one_ne_zero hq one_ne_zero]
  rwa [e]

/-- The frame data of the edge representative. -/
def fa : Fin 5 → K := fun k ↦ (-1) ^ (k : ℕ)

theorem cand_lo {q μ : K} (hq : q ≠ 0) (hq1 : q - 1 ≠ 0) (hμ : μ ≠ 0) :
    cand q (-μ) = C (-μ * q ^ 2) * cubePull (u0EdgeQuad (1 : K) (-q⁻¹) 0)
      (frame lvLo fa fun _ ↦ -(μ * (q - 1))⁻¹) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_mul, eval_C, eval_cubePull_frame (polyMA_u0EdgeQuad _ _ _), eval_candP]
  simp only [u0EdgeQuad, segreVec, Fin.sum_univ_eight, map_mul, map_add, map_sub, eval_C, eval_X,
    fa, lvLo]
  simp
  field_simp
  ring

theorem cand_up {q μ : K} (hq : q ≠ 0) (hq1 : q - 1 ≠ 0) (hμ : μ ≠ 0) :
    cand q μ = C (μ * q ^ 2) * cubePull (u0EdgeQuad (1 : K) (-q⁻¹) 0)
      (frame lvUp fa fun _ ↦ -(μ * (q - 1))⁻¹) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_mul, eval_C, eval_cubePull_frame (polyMA_u0EdgeQuad _ _ _), eval_candP]
  simp only [u0EdgeQuad, segreVec, Fin.sum_univ_eight, map_mul, map_add, map_sub, eval_C, eval_X,
    fa, lvUp]
  simp
  field_simp
  ring

theorem irrClass_edge {q : K} (hq : q ≠ 0) : IrrClass (u0EdgeQuad (1 : K) (-q⁻¹) 0) :=
  irrClass_of_u0Family (k := .edge)
    (u0Family_edge 1 (-q⁻¹) 0 one_ne_zero (neg_ne_zero.mpr (inv_ne_zero hq)))


theorem pairNormN_cand {q : K} (hq : q ≠ 0) (hq1 : q - 1 ≠ 0) (μ : K) :
    PairNormN (cand q (-μ)) (cand q μ) 1 q := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [neg_zero]
    exact pairNormN_cand_zero hq
  · have hR : PolyMA (u0EdgeQuad (1 : K) (-q⁻¹) 0) := polyMA_u0EdgeQuad _ _ _
    have hG := u0EdgeQuad_genericAgree 1 (-q⁻¹) 0 one_ne_zero (neg_ne_zero.mpr (inv_ne_zero hq))
    have h0 : eval (fun v : Fin 8 ↦ -(μ * (q - 1))⁻¹) (u0EdgeQuad (1 : K) (-q⁻¹) 0) = 0 := by
      simp only [u0EdgeQuad, map_mul, map_add, map_sub, eval_C, eval_X]
      ring
    have hT := pairTower_frame hR hG fa (fun _ ↦ -(μ * (q - 1))⁻¹) (-μ * q ^ 2) (μ * q ^ 2) h0 h0
    rw [← cand_lo hq hq1 hμ, ← cand_up hq hq1 hμ] at hT
    exact ⟨polyMA_candP _ _ _, polyMA_candP _ _ _, eval_zero_cand _ _, eval_zero_cand _ _,
      grad_cand _ _, grad_cand _ _, one_ne_zero, hq, hT⟩

/-- Pair rigidity on the line `p = 1`: the pair is a `G₅`-image of the candidate. -/
theorem rigid (h2 : PairKer2B (K := K)) (h3 : PairKer3 (K := K))
    (hHi : PairKerHi (K := K)) {q : K} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    {Plo Pup : MvPolynomial (Fin 8) K} (hN : PairNormN Plo Pup 1 q) :
    ∃ (s : Fin 5 → K) (μ : K), Plo = cubePull (cand q (-μ)) (loLift (mobL s)) ∧
      Pup = cubePull (cand q μ) (upLift (mobL s)) := by
  have hInf : Infinite K := IsAlgClosed.instInfinite
  have hq1 : q - 1 ≠ 0 := fun h ↦ hq2 (by
    have : q = 1 := by linear_combination h
    rw [this]; norm_num)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := decodeSet_gB
  set v : Fin 6 → K := ![cf Plo {0, 1}, cf Plo {0, 4}, cf Plo {0, 7}, cf Plo {1, 4}, cf Pup {4, 7},
    cf Plo {4, 6}] with hv
  set s := solveSB q v with hs
  set μ := muB q v with hμ
  have hNC := pairNormN_mob (pairNormN_cand hq hq1 μ) s
  set Clo := cubePull (cand q (-μ)) (loLift (mobL s)) with hClo
  set Cup := cubePull (cand q μ) (upLift (mobL s)) with hCup
  have hq2' : (2 : K) * q ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hq)
  have hpiv : ∀ n ∈ gBpiv, pcf Plo Pup n = pcf Clo Cup n := by
    intro n hn
    simp only [gBpiv, List.mem_cons, List.mem_nil_iff, or_false] at hn
    simp only [Clo, Cup, loLift_mobL, upLift_mobL]
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [pcf] <;> norm_num
    · rw [d1, cf_mob_cand q (-μ) lvLo s (by decide)]
      simp (config := { decide := true }) [s, μ, solveSB, muB, v, segreVec, lvLo, qeC]
      field_simp
      ring
    · rw [d2, cf_mob_cand q (-μ) lvLo s (by decide)]
      simp (config := { decide := true }) [s, μ, solveSB, muB, v, segreVec, lvLo, qeC]
      field_simp
      ring
    · rw [d3, cf_mob_cand q (-μ) lvLo s (by decide)]
      simp (config := { decide := true }) [s, μ, solveSB, muB, v, segreVec, lvLo, qeC]
      field_simp
      ring
    · rw [d4, cf_mob_cand q (-μ) lvLo s (by decide)]
      simp (config := { decide := true }) [s, μ, solveSB, muB, v, segreVec, lvLo, qeC]
      field_simp
      ring
    · rw [d5, cf_mob_cand q μ lvUp s (by decide)]
      simp (config := { decide := true }) [s, μ, solveSB, muB, v, segreVec, lvUp, qeC]
    · rw [d6, cf_mob_cand q (-μ) lvLo s (by decide)]
      simp (config := { decide := true }) [s, μ, solveSB, muB, v, segreVec, lvLo, qeC]
      field_simp
      ring
  set θ := thetaPQ (1 : K) q
  have hθ : θ 256 = 1 ∧ θ 257 = q := by simp [θ, thetaPQ]
  have hgC : ∀ (P : MvPolynomial (Fin 8) K), grad P 0 = segreVec 1 q 1 →
      ∀ v, grad P 0 v = FPoly.eval (segre2BF v) θ := fun P h v ↦ by rw [h, eval_segre2BF]
  have hgC' : ∀ (P : MvPolynomial (Fin 8) K), grad P 0 = segreVec 1 q 1 →
      ∀ v, grad P 0 v = FPoly.eval (segre2F v) θ := fun P h v ↦ by rw [h, eval_segre2F]
  have hgl := hgC _ hNC.2.2.2.2.1
  have hgu := hgC _ hNC.2.2.2.2.2.1
  have hgl' := hgC' _ hNC.2.2.2.2.1
  have hgu' := hgC' _ hNC.2.2.2.2.2.1
  obtain ⟨piv, hpm, hk2⟩ := h2 θ (by rw [hθ.2]; exact mul_ne_zero hq (sub_ne_zero.mpr hq2))
    Clo Cup hgl hgu
  obtain rfl : piv = gBpiv := by simpa [gBpiv] using hpm
  have hk : ∀ k, 2 < k → k ≤ 8 → PairKernelZero Clo Cup k := by
    intro k hk1 hk8
    rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · obtain rfl : k = 3 := by omega
      obtain ⟨piv, hpm, hk⟩ := h3 θ (by rw [hθ.1, hθ.2]; exact mul_ne_zero one_ne_zero hq)
        (Or.inr (by rwa [hθ.2])) Clo Cup hgl' hgu'
      obtain rfl : piv = [] := by simpa using hpm
      exact pairKernelZero_of_pairKernelPiv hk
    · obtain ⟨piv, hpm, hk⟩ := hHi θ k hk4 hk8 (by rw [hθ.1, hθ.2]; exact mul_ne_zero one_ne_zero hq)
        Clo Cup hgl' hgu'
      obtain rfl : piv = [] := by simpa using hpm
      exact pairKernelZero_of_pairKernelPiv hk
  obtain ⟨elo, eup⟩ := pair_eq_of_kernels hN hNC hk2 pivTwo_gB hpiv hk
  exact ⟨s, μ, elo, eup⟩


/-- **Theorem 10 (b)** from the kernel statements of Theorem 9. -/
theorem thm12PairB' (h2 : PairKer2B (K := K)) (h3 : PairKer3 (K := K)) (hHi : PairKerHi (K := K)) :
    Thm12PairB (K := K) := by
  intro Plo Pup p q hN ⟨hp1, hq2⟩
  subst hp1
  have hq : q ≠ 0 := hN.2.2.2.2.2.2.2.1
  have hq1 : q - 1 ≠ 0 := fun h ↦ hq2 (by
    have : q = 1 := by linear_combination h
    rw [this]; norm_num)
  have hInf : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨s, μ, elo, eup⟩ := rigid h2 h3 hHi hq hq2 hN
  by_cases hμ : μ = 0
  · subst hμ
    have e : cand q (-0) = C (1 * q) * irrPoly (.hom (.affine (1 : K)⁻¹ q⁻¹ 1)) := by
      rw [neg_zero, ← linL_eq one_ne_zero hq, linL, cand,
        candP_zero_eq one_ne_zero hq one_ne_zero, candP_zero_eq one_ne_zero hq one_ne_zero]
    have e' : cand q 0 = C (1 * q) * irrPoly (.hom (.affine (1 : K)⁻¹ q⁻¹ 1)) := by
      rw [← neg_zero, e]
    refine ⟨.hom (.affine 1⁻¹ q⁻¹ 1), t10Rep_affine (inv_ne_zero one_ne_zero) (inv_ne_zero hq)
      one_ne_zero, mobL s, gdet_mobL s, 1 * q, 1 * q, by simpa using hq, by simpa using hq, ?_, ?_⟩
    · rw [elo, e, cubePull_C_mul]
    · rw [eup, e', cubePull_C_mul]
  · set t : K := -(μ * (q - 1))⁻¹
    set R := u0EdgeQuad (1 : K) (-q⁻¹) 0
    have hR : PolyMA R := polyMA_u0EdgeQuad _ _ _
    have hrr : -q⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq)
    refine ⟨.hom (.edge (-q⁻¹)), ⟨⟨hrr, Or.inr (Or.inl rfl)⟩, fun γ h ↦ by cases h⟩,
      fun k ↦ gmul (fa k, t, 0, 1) (mobL s k), fun k ↦ ?_, -μ * q ^ 2, μ * q ^ 2,
      by simp [hμ, hq], by simp [hμ, hq], ?_, ?_⟩
    · have : (fa k + t * s k) * 1 - t * s k = fa k := by ring
      simp only [gdet, gmul, mobL]
      simp only [mul_one, zero_mul, add_zero, mul_zero, zero_add, one_mul]
      rw [add_sub_cancel_right]
      simp [fa]
    · rw [elo, cand_lo hq hq1 hμ, cubePull_C_mul, cubePull_cubePull hR]
      congr 2
      funext v
      rw [loLift_apply, loLift_apply]
      rfl
    · rw [eup, cand_up hq hq1 hμ, cubePull_C_mul, cubePull_cubePull hR]
      congr 2
      funext v
      rw [upLift_apply, upLift_apply]
      rfl

end Tower

variable [IsAlgClosed K] [CharZero K] in
/-- **Theorem 10 (b).** -/
theorem thm12PairB : Thm12PairB (K := K) := thm12PairB' pairKer2B pairKer3 pairKerHi

end

end IntegrableSystems.CubeType.O2Thm12PairB
