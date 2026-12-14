module

public import IntegrableSystems.Classification.CubeTypeO2Thm12PairRig
import IntegrableSystems.Classification.CubeTypeO2CandidateAgree

/-!
# Theorem 10 (a): consistent pairs off the line `p = 1` and off the sign classes (T12.6)

Notes `docs/conjectures/o2-thm12-lean.md`; jet tower `docs/conjectures/o2-jet-tower.md` §13.2 (Theorem 9),
§13.3 (Theorem 10 (a)).

The kernel statements of Theorem 9 are named `Prop`s here, discharged by the generated certificates
(`CubeTypeO2Thm12PP<k>`, assembled in `CubeTypeO2Thm12PairKernels`):

* `PairKer2`: on `pq(p − 1) ≠ 0`, `D^{(2)}_L` has zero kernel in degree `2` on pairs vanishing at
  the five gauge pivots `g5piv` (lower `X₀X₁, X₀X₄, X₀X₇, X₁X₄`, upper `X₄X₇`);
* `PairKer3`: on `pq ≠ 0` off `p² = q² = 1`, zero kernel in degree `3`;
* `PairKerHi`: on `pq ≠ 0`, zero kernels in degrees `4..8`.

**`thm12PairA`**: from these, every pair in the form (N) with `p ≠ 1`, not at a sign class, is
`(C(pq)·A∘M_s, C(pq)·A∘M_s)` with `A = A_{1, 1/p, 1/q, 1, 0}` (the affine representative, so
`L_{p,q,1} = pq·A`) and `M_s` the level Möbius maps `x ↦ x/(1 + s_k x)`: the `G₅` orbit of `(L, L)`.
The proof matches the five gauge pivots by `M_s` (the `5 × 5` gauge system has determinant
`2p²q³`) and applies pair rigidity (`pair_eq_of_kernels`).

Not claimed: the kernel statements themselves (see the generated modules).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12PairA

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5ParamRig
  O2Thm5Statement O2SepIrr O2Thm5KernelBridge O2PairTable O2Thm12Pair O2PairTower O2Thm12
  O2Thm12Rigidity O2Thm12PairParam O2Thm12PairGauge O2Thm12PairRig JetCert TropicalCross

noncomputable section

variable {K : Type*} [Field K]

/-- The gauge pivots of the degree-`2` certificate: lower `{0,1}, {0,4}, {0,7}, {1,4}`, upper
`{4,7}` (code `512 + 144`). -/
def g5piv : List ℕ := [3, 17, 129, 18, 656]

/-- Theorem 9, degree `2` (off `p = 1`). -/
def PairKer2 : Prop :=
  ∀ θ : ℕ → K, θ 256 * θ 257 * (θ 256 - 1) ≠ 0 → KRes2 segre2F 2 [g5piv] θ

/-- Theorem 9, degree `3` (off the sign classes). -/
def PairKer3 : Prop :=
  ∀ θ : ℕ → K, θ 256 * θ 257 ≠ 0 → (θ 256 ^ 2 ≠ 1 ∨ θ 257 ^ 2 ≠ 1) → KRes2 segre2F 3 [[]] θ

/-- Theorem 9, degrees `4..8`. -/
def PairKerHi : Prop :=
  ∀ (θ : ℕ → K) (k : ℕ), 4 ≤ k → k ≤ 8 → θ 256 * θ 257 ≠ 0 → KRes2 segre2F k [[]] θ

/-- The statement of Theorem 10 restricted by a condition on `(p, q)`. -/
def Thm12PairOn (cond : K → K → Prop) : Prop :=
  ∀ (Plo Pup : MvPolynomial (Fin 8) K) (p q : K), PairNormN Plo Pup p q → cond p q →
    ∃ a : IrrRep K, T10Rep a ∧ ∃ μ : Fin 5 → K × K × K × K, (∀ k, gdet (μ k) ≠ 0) ∧
      ∃ c c' : K, c ≠ 0 ∧ c' ≠ 0 ∧ Plo = C c * cubePull (irrPoly a) (loLift μ) ∧
        Pup = C c' * cubePull (irrPoly a) (upLift μ)

/-- Theorem 10 (a). -/
def Thm12PairA : Prop := Thm12PairOn (K := K) fun p q ↦ p ≠ 1 ∧ (p ^ 2 ≠ 1 ∨ q ^ 2 ≠ 1)

/-! ## The linear pair -/

/-- The linear rule `L_{p,q,1}`. -/
def linL (p q : K) : MvPolynomial (Fin 8) K := candP (segreVec p q 1) 0 0

theorem grad_linL (p q : K) : grad (linL p q) 0 = segreVec p q 1 := by
  funext v
  rw [grad_zero_eq_coeff, ← cf, linL, cf_candP]
  simp [cfLin]

theorem eval_zero_linL (p q : K) : MvPolynomial.eval (fun _ ↦ (0 : K)) (linL p q) = 0 := by
  rw [linL, eval_zero_eq_cf (polyMA_candP _ _ _), cf_candP]
  simp [cfLin]

theorem cf_linL_pair (p q : K) {a b : Fin 8} (hab : a ≠ b) : cf (linL p q) {a, b} = 0 := by
  rw [linL]; exact cf_candP_pair_zero _ 0 0 hab

theorem linL_eq [Infinite K] {p q : K} (hp : p ≠ 0) (hq : q ≠ 0) :
    linL p q = C (p * q) * irrPoly (.hom (.affine p⁻¹ q⁻¹ 1)) := by
  rw [linL, candP_zero_eq hp hq one_ne_zero, mul_one, inv_one]
  simp [irrPoly, homDeclPoly, u0AffPoly]

theorem pairNormN_linL [IsAlgClosed K] [CharZero K] {p q : K} (hp : p ≠ 0) (hq : q ≠ 0) :
    PairNormN (linL p q) (linL p q) p q := by
  have hL : PolyMA (linL p q) := polyMA_candP _ _ _
  have hG : GenericAgree (evalP (linL p q)) :=
    O2CandidateAgree.genericAgree_candP_zero hp hq one_ne_zero 0
  have hT := pairTower_of_frame hL hG (fun _ ↦ 0) (by simpa using eval_zero_linL p q)
    (by simpa using eval_zero_linL p q)
  have e : trAt (fun _ ↦ (0 : K)) (linL p q) = linL p q := by
    rw [trAt]; simpa using cubePull_id hL
  rw [e] at hT
  exact ⟨hL, hL, eval_zero_linL p q, eval_zero_linL p q, grad_linL p q, grad_linL p q, hp, hq, hT⟩

theorem t10Rep_affine {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    T10Rep (.hom (.affine a b c) : IrrRep K) :=
  ⟨⟨⟨ha, hb, hc⟩, Or.inr (Or.inr rfl)⟩, fun γ h ↦ by cases h⟩

theorem gdet_mobL (s : Fin 5 → K) (k : Fin 5) : gdet (mobL s k) ≠ 0 := by
  simp [mobL, gdet]

/-! ## The gauge solution -/

/-- The level Möbius parameters matching the five pivot values `v` (`v₁ … v₅` at
`{0,1}, {0,4}, {0,7}, {1,4}` lower and `{4,7}` upper). -/
def solveS (p q : K) (v : Fin 5 → K) : Fin 5 → K :=
  let s2 := (p * q * v 3 - v 0 + q * v 1) / (2 * p * q ^ 2)
  let s0 := v 1 - p * q * s2
  let s1 := v 3 - q * s2
  let s3 := (v 2 - s0) / (p * q)
  ![s0, s1, s2, s3, v 4 - s3]

theorem decodeSet_g5 :
    decodeSet 3 = {0, 1} ∧ decodeSet 17 = {0, 4} ∧ decodeSet 129 = {0, 7} ∧ decodeSet 18 = {1, 4} ∧
      decodeSet (656 - 512) = {4, 7} := by decide

theorem pivTwo_g5 : PivTwo g5piv := by
  unfold PivTwo g5piv; decide

variable [CharZero K]

/-- **Theorem 10 (a)** from the kernel statements. -/
theorem thm12PairA [IsAlgClosed K] (h2 : PairKer2 (K := K)) (h3 : PairKer3 (K := K))
    (hHi : PairKerHi (K := K)) : Thm12PairA (K := K) := by
  intro Plo Pup p q hN ⟨hp1, hsign⟩
  have hp := hN.2.2.2.2.2.2.1
  have hq := hN.2.2.2.2.2.2.2.1
  have hInf : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨d1, d2, d3, d4, d5⟩ := decodeSet_g5
  set v : Fin 5 → K := ![cf Plo {0, 1}, cf Plo {0, 4}, cf Plo {0, 7}, cf Plo {1, 4}, cf Pup {4, 7}]
  set s := solveS p q v
  have hNL := pairNormN_linL hp hq
  have hNC := pairNormN_mob hNL s
  set Clo := cubePull (linL p q) (loLift (mobL s)) with hClo
  set Cup := cubePull (linL p q) (upLift (mobL s)) with hCup
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have h2pq : (2 : K) * p * q ^ 2 ≠ 0 := by
    have : (2 : K) ≠ 0 := two_ne_zero
    exact mul_ne_zero (mul_ne_zero this hp) (pow_ne_zero 2 hq)
  -- the pivot values of the candidate
  have hc : ∀ (lv : Fin 8 → Fin 5) {a b : Fin 8}, a ≠ b →
      cf (cubePull (linL p q) fun x ↦ ((1 : K), 0, s (lv x), 1)) {a, b} =
        s (lv b) * segreVec p q 1 a + s (lv a) * segreVec p q 1 b := by
    intro lv a b hab
    rw [cf_mob_pair (P := linL p q) (polyMA_candP _ _ _) (eval_zero_linL p q) lv s hab,
      cf_linL_pair p q hab,
      grad_linL, zero_add]
  have hpiv : ∀ n ∈ g5piv, pcf Plo Pup n = pcf Clo Cup n := by
    intro n hn
    simp only [g5piv, List.mem_cons, List.mem_nil_iff, or_false] at hn
    simp only [Clo, Cup, loLift_mobL, upLift_mobL]
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp only [pcf] <;> norm_num
    · rw [d1, hc lvLo (by decide)]
      simp [s, solveS, v, segreVec, lvLo]
      field_simp
      ring
    · rw [d2, hc lvLo (by decide)]
      simp [s, solveS, v, segreVec, lvLo]
      field_simp
      ring
    · rw [d3, hc lvLo (by decide)]
      simp [s, solveS, v, segreVec, lvLo]
      field_simp
      ring
    · rw [d4, hc lvLo (by decide)]
      simp [s, solveS, v, segreVec, lvLo]
      field_simp
      ring
    · rw [d5, hc lvUp (by decide)]
      simp [s, solveS, v, segreVec, lvUp]
  -- kernels at the candidate
  set θ := thetaPQ p q
  have hθ : θ 256 = p ∧ θ 257 = q := by simp [θ, thetaPQ]
  have hgC : ∀ (P : MvPolynomial (Fin 8) K), grad P 0 = segreVec p q 1 →
      ∀ v, grad P 0 v = FPoly.eval (segre2F v) θ := fun P h v ↦ by rw [h, eval_segre2F]
  have hgl := hgC _ hNC.2.2.2.2.1
  have hgu := hgC _ hNC.2.2.2.2.2.1
  obtain ⟨piv, hpm, hk2⟩ := h2 θ (by rw [hθ.1, hθ.2]; exact mul_ne_zero hpq (sub_ne_zero.mpr hp1))
    Clo Cup hgl hgu
  obtain rfl : piv = g5piv := by simpa using hpm
  have hk : ∀ k, 2 < k → k ≤ 8 → PairKernelZero Clo Cup k := by
    intro k hk1 hk8
    rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · obtain rfl : k = 3 := by omega
      obtain ⟨piv, hpm, hk⟩ := h3 θ (by rw [hθ.1, hθ.2]; exact hpq) (by rwa [hθ.1, hθ.2])
        Clo Cup hgl hgu
      obtain rfl : piv = [] := by simpa using hpm
      exact pairKernelZero_of_pairKernelPiv hk
    · obtain ⟨piv, hpm, hk⟩ := hHi θ k hk4 hk8 (by rw [hθ.1, hθ.2]; exact hpq) Clo Cup hgl hgu
      obtain rfl : piv = [] := by simpa using hpm
      exact pairKernelZero_of_pairKernelPiv hk
  obtain ⟨elo, eup⟩ := pair_eq_of_kernels hN hNC hk2 pivTwo_g5 hpiv hk
  refine ⟨.hom (.affine p⁻¹ q⁻¹ 1), t10Rep_affine (inv_ne_zero hp) (inv_ne_zero hq) one_ne_zero,
    mobL s, gdet_mobL s, p * q, p * q, hpq, hpq, ?_, ?_⟩
  · rw [elo, hClo, linL_eq hp hq, cubePull_C_mul]
  · rw [eup, hCup, linL_eq hp hq, cubePull_C_mul]

end

end IntegrableSystems.CubeType.O2Thm12PairA
