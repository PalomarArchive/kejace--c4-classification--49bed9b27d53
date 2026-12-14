module

public import IntegrableSystems.Classification.CubeTypeO2Thm5ParamRig

/-!
# Theorem 5 (a), (b) from the kernel statements

Notes `docs/conjectures/o2-thm5-lean.md` §7.

The kernel statements of the parametric certificates (`CubeTypeO2Thm5P<case><k>`) are named here
as Props (`KerA2`, `KerA3`, `KerAHi`, `KerB2`, `KerBHi`); `CubeTypeO2Thm5KernAB` proves them.

* **`thm5CaseA_of`** (case (a)): the pivot `T₀ ∈ {{4,7}, {6,7}}` of the degree-2 kernel has
  `e_{T₀} ≠ 0` (else `E·L`, the degree-2 part of `M₁(L) − L`, would vanish at `T₀`, hence be
  `0`, forcing `p = r = −1`); `M_s` with `s = −P_{T₀}/e_{T₀}` makes `P_{T₀} = 0`; rigidity
  (`eq_of_kernels`) gives `M_s(P) = L_{p,q,r}`, an affine member.
* **`thm5CaseB_of`** (case (b), `p = r = −1`): `M_s` with `s = −P_{02}/(q+1)` makes `P_{02} = 0`,
  `μ = P_{05}/q²`; rigidity gives `M_s(P) = L + μ Q_e(q) = μ · u0EdgeQuad(q, 1, 1/μ)`
  (or `L` if `μ = 0`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5CaseAB

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Statement
  O2Thm5Tower O2Thm5Ident O2Thm5KernelBridge O2Thm5Param O2Thm5ParamRig

noncomputable section

variable (K : Type*) [Field K]

/-- Degree 2 of case (a): a pivoted zero kernel at `{4,7}` (code 144) or `{6,7}` (code 192). -/
def KerA2 : Prop := ∀ p q r : K, p ≠ 0 → q ≠ 0 → r ≠ 0 → ¬ (p = -1 ∧ r = -1) →
  ∀ P : MvPolynomial (Fin 8) K, grad P 0 = segreVec p q r → ∃ n ∈ [144, 192], KernelPiv P 2 [n]

/-- Degree 3 of case (a): zero kernel off the sign characters. -/
def KerA3 : Prop := ∀ p q r : K, p ≠ 0 → q ≠ 0 → r ≠ 0 → ¬ SignChar p q r →
  ∀ P : MvPolynomial (Fin 8) K, grad P 0 = segreVec p q r → KernelZero P 3

/-- Degrees `4..8` of case (a): zero kernel on the torus. -/
def KerAHi : Prop := ∀ p q r : K, p ≠ 0 → q ≠ 0 → r ≠ 0 →
  ∀ P : MvPolynomial (Fin 8) K, grad P 0 = segreVec p q r → ∀ k, 3 < k → k ≤ 8 → KernelZero P k

/-- Degree 2 of case (b): pivoted zero kernel at `{0,2}` (code 5) and `{0,5}` (code 33). -/
def KerB2 : Prop := ∀ q : K, q ≠ 0 → q ≠ 1 → q ≠ -1 →
  ∀ P : MvPolynomial (Fin 8) K, grad P 0 = segreVec (-1) q (-1) → KernelPiv P 2 [5, 33]

/-- Degrees `3..8` of case (b): zero kernel. -/
def KerBHi : Prop := ∀ q : K, q ≠ 0 → q ≠ 1 → q ≠ -1 →
  ∀ P : MvPolynomial (Fin 8) K, grad P 0 = segreVec (-1) q (-1) →
    ∀ k, 2 < k → k ≤ 8 → KernelZero P k

variable {K}

/-- If `D_L` has the pivoted zero kernel at a pair `{a, b}` with `e_{ab} = c_a + c_b = 0`, then
every `e_{cd}` vanishes. -/
theorem pairs_zero_of_kernelPiv [Infinite K] {L : MvPolynomial (Fin 8) K} {p q r : K}
    (hNL : NormN L p q r) (hL2 : ∀ a b : Fin 8, a ≠ b → cf L {a, b} = 0) {a b : Fin 8}
    (hab : a ≠ b) {n : ℕ} (hn : decodeSet n = {a, b}) (hK : KernelPiv L 2 [n])
    (he : segreVec p q r a + segreVec p q r b = 0) :
    ∀ c d : Fin 8, c ≠ d → segreVec p q r c + segreVec p q r d = 0 := by
  obtain ⟨hN1, -⟩ := normN_mobS hNL 1
  have h := hc_two_eq_of_kernelPiv hN1 hNL hK
    (fun m hm ↦ by simp only [List.mem_singleton] at hm; subst hm; rw [hn, Finset.card_pair hab])
    (fun m hm ↦ by
      simp only [List.mem_singleton] at hm; subst hm
      rw [hn, cf_mobS_pair hNL 1 hab, he, mul_zero, add_zero]) 2 le_rfl
  intro c d hcd
  have e1 := cf_hc (mobS 1 L) 2 {c, d}
  have e2 := cf_hc L 2 {c, d}
  rw [h, Finset.card_pair hcd, if_pos rfl] at e1
  rw [Finset.card_pair hcd, if_pos rfl] at e2
  have := e1.symm.trans e2
  rw [cf_mobS_pair hNL 1 hcd] at this
  linear_combination this

/-- The normalisation and rigidity step of case (a) at a pivot pair `{a, b}`. -/
theorem irrClass_of_pivot [Infinite K] {P L : MvPolynomial (Fin 8) K} {p q r : K}
    (hN : NormN P p q r) (hNL : NormN L p q r) (hIL : IrrClass L) {a b : Fin 8} (hab : a ≠ b)
    {n : ℕ} (hn : decodeSet n = {a, b}) (hK : KernelPiv L 2 [n])
    (hker : ∀ k, 2 < k → k ≤ 8 → KernelZero L k) (hLab : cf L {a, b} = 0)
    (he : segreVec p q r a + segreVec p q r b ≠ 0) : IrrClass P := by
  set s := -cf P {a, b} / (segreVec p q r a + segreVec p q r b)
  obtain ⟨hN', heq⟩ := normN_mobS hN s
  have hcf : cf (mobS s P) {a, b} = 0 := by
    rw [cf_mobS_pair hN s hab]
    simp only [s]
    field_simp
    ring
  have hPL := eq_of_kernels hN' hNL hK
    (fun m hm ↦ by simp only [List.mem_singleton] at hm; subst hm; rw [hn, Finset.card_pair hab])
    (fun m hm ↦ by simp only [List.mem_singleton] at hm; subst hm; rw [hn, hcf, hLab]) hker
  rw [hPL] at heq
  exact irrClass_of_u0DeclEquiv heq hIL

/-- **Theorem 5 (a)** from the kernel statements. -/
theorem thm5CaseA_of [IsAlgClosed K] [CharZero K] (hA2 : KerA2 K) (hA3 : KerA3 K)
    (hAHi : KerAHi K) : Thm5CaseA (K := K) := by
  have : Infinite K := IsAlgClosed.instInfinite
  intro P p q r hN ⟨hl, hs⟩
  obtain ⟨-, -, -, -, hp, hq, hr⟩ := id hN
  set L := candP (segreVec p q r) 0 0
  have hIL : IrrClass L := irrClass_candP_zero hp hq hr 0
  have hNL : NormN L p q r := normN_candP hp hq hr hIL
  have hgL := hNL.2.2.2.1
  have hker : ∀ k, 2 < k → k ≤ 8 → KernelZero L k := fun k hk hk8 ↦ by
    rcases Nat.lt_or_ge 3 k with h | h
    · exact hAHi p q r hp hq hr L hgL k h hk8
    · obtain rfl : k = 3 := by omega
      exact hA3 p q r hp hq hr hs L hgL
  have hL2 : ∀ a b : Fin 8, a ≠ b → cf L {a, b} = 0 := fun a b hab ↦ cf_candP_pair_zero _ 0 0 hab
  have hpr : ∀ (a b : Fin 8) (hab : a ≠ b) (n : ℕ), decodeSet n = {a, b} → KernelPiv L 2 [n] →
      segreVec p q r a + segreVec p q r b ≠ 0 := by
    intro a b hab n hn hK he
    have h := pairs_zero_of_kernelPiv hNL hL2 hab hn hK he
    apply hl
    constructor
    · have := h 6 7 (by decide); simp [segreVec] at this; linear_combination this
    · have := h 4 7 (by decide); simp [segreVec] at this; linear_combination this
  obtain ⟨n, hn, hK⟩ := hA2 p q r hp hq hr hl L hgL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · have hd : decodeSet 144 = ({4, 7} : Finset (Fin 8)) := by decide
    exact irrClass_of_pivot hN hNL hIL (by decide) hd hK hker (hL2 4 7 (by decide))
      (hpr 4 7 (by decide) 144 hd hK)
  · have hd : decodeSet 192 = ({6, 7} : Finset (Fin 8)) := by decide
    exact irrClass_of_pivot hN hNL hIL (by decide) hd hK hker (hL2 6 7 (by decide))
      (hpr 6 7 (by decide) 192 hd hK)

/-- **Theorem 5 (b)** from the kernel statements. -/
theorem thm5CaseB_of [IsAlgClosed K] [CharZero K] (hB2 : KerB2 K) (hBHi : KerBHi K) :
    Thm5CaseB (K := K) := by
  have : Infinite K := IsAlgClosed.instInfinite
  rintro P p q r hN ⟨rfl, rfl, hq1, hqm1⟩
  have hq : q ≠ 0 := hN.2.2.2.2.2.1
  have hq1' : q + 1 ≠ 0 := fun h ↦ hqm1 (by linear_combination h)
  have h02 : segreVec (-1) q (-1) 0 + segreVec (-1) q (-1) 2 = q + 1 := by simp [segreVec]
  have h05 : segreVec (-1) q (-1) 0 + segreVec (-1) q (-1) 5 = 2 * q := by
    simp [segreVec]; ring
  set s := -cf P {0, 2} / (q + 1)
  obtain ⟨hN', heq⟩ := normN_mobS hN s
  set P' := mobS s P
  have hc02 : cf P' {0, 2} = 0 := by
    rw [cf_mobS_pair hN s (by decide), h02]
    simp only [s]
    field_simp
    ring
  set μ := cf P' {0, 5} / q ^ 2
  set C := candP (segreVec (-1) q (-1)) μ q
  have hIC : IrrClass C := by
    by_cases hμ : μ = 0
    · simp only [C, hμ]
      exact irrClass_candP_zero (by norm_num) hq (by norm_num) q
    · exact irrClass_candP_edge hq hμ
  have hNC : NormN C (-1) q (-1) := normN_candP (by norm_num) hq (by norm_num) hIC
  have hgC := hNC.2.2.2.1
  have hPC := eq_of_kernels hN' hNC (hB2 q hq hq1 hqm1 C hgC)
    (fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> decide)
    (fun m hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [show decodeSet 5 = ({0, 2} : Finset (Fin 8)) by decide, hc02, cf_candP, cfLin,
          Finset.card_pair (by decide)]
        simp (config := { decide := true }) [qeC]
      · rw [show decodeSet 33 = ({0, 5} : Finset (Fin 8)) by decide, cf_candP, cfLin,
          Finset.card_pair (by decide)]
        simp (config := { decide := true }) [qeC, μ]
        field_simp)
    (hBHi q hq hq1 hqm1 C hgC)
  rw [hPC] at heq
  exact irrClass_of_u0DeclEquiv heq hIC

end

end IntegrableSystems.CubeType.O2Thm5CaseAB
