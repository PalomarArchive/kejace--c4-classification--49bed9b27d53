module

public import IntegrableSystems.Classification.CubeTypeO2Thm5Param
public import IntegrableSystems.Classification.CubeTypeO2Thm5Ident

/-!
# Theorem 5 (a), (b): rigidity from pivoted kernels, and the candidates

Notes `docs/conjectures/o2-thm5-lean.md` §7.

* **`hc_two_eq_of_kernelPiv`**: two rules in the form (N) with the same first jet agree in
  degree `2` if `D_L` has zero kernel in degree `2` on forms vanishing at the pivots
  (`KernelPiv`) and their coefficients agree at the pivots.
* **`eq_of_kernels`**: with zero kernels in degrees `3..8` they are equal.
* **`candP c μ q`** `= L_c + μ Q_e(q)` (coefficients `cfLin c + μ qeC q`), with
  `Q_e(q) = qX₀X₇ + q²X₀X₅ + X₂X₇ + qX₂X₅ − q²X₁X₃ − qX₁X₆ − qX₃X₄ − X₄X₆`:
  `irrClass_candP_zero` (`L_{p,q,r} = A_{pqr, 1/p, 1/q, 1/r, 0}`) and `irrClass_candP_edge`
  (`L_{−1,q,−1} + μ Q_e(q) = μ · u0EdgeQuad(q, 1, 1/μ)`).

Not claimed: any case of Theorem 5 (see `CubeTypeO2Thm5CaseAB`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm5ParamRig

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Segre O2Thm5Cases O2Thm5Family O2Thm5Normal O2Thm5Statement
  O2Thm5Tower O2Thm5Ident O2Thm5KernelBridge O2Thm5Param

noncomputable section

variable {K : Type*} [Field K]

/-! ## Coefficients of homogeneous parts and of rules in the form (N) -/

theorem degree_sqfe (T : Finset (Fin 8)) :
    (Multiaffine.squarefreeExponent T).degree = T.card := by
  simp [Finsupp.degree_eq_sum, Multiaffine.squarefreeExponent_apply, Finset.sum_boole]

theorem cf_hc (P : MvPolynomial (Fin 8) K) (k : ℕ) (T : Finset (Fin 8)) :
    cf (homogeneousComponent k P) T = if T.card = k then cf P T else 0 := by
  rw [cf, coeff_homogeneousComponent, degree_sqfe]

theorem cf_empty_of_normN {P : MvPolynomial (Fin 8) K} {p q r : K} (hN : NormN P p q r) :
    cf P ∅ = 0 := by
  rw [← eval_zero_eq_cf hN.1, hN.2.2.1]

theorem cf_single_of_normN {P : MvPolynomial (Fin 8) K} {p q r : K} (hN : NormN P p q r)
    (v : Fin 8) : cf P {v} = segreVec p q r v := by
  rw [cf, ← grad_zero_eq_coeff, hN.2.2.2.1]

theorem cf_mobS_pair [Infinite K] {P : MvPolynomial (Fin 8) K} {p q r : K} (hN : NormN P p q r)
    (s : K) {a b : Fin 8} (hab : a ≠ b) :
    cf (mobS s P) {a, b} = cf P {a, b} + s * (segreVec p q r a + segreVec p q r b) := by
  rw [coeff_mobS, cfM_pair s P hab, cf_empty_of_normN hN, cf_single_of_normN hN,
    cf_single_of_normN hN]
  ring

theorem hc_le_one_eq {P P' : MvPolynomial (Fin 8) K} {p q r : K} (hN : NormN P p q r)
    (hN' : NormN P' p q r) : ∀ k ≤ 1, homogeneousComponent k P = homogeneousComponent k P' :=
  hcomp_eq_of_cf hN.1 hN'.1 fun T hT ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with h | h
    · rw [Finset.card_eq_zero.mp h, cf_empty_of_normN hN, cf_empty_of_normN hN']
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
      rw [cf_single_of_normN hN, cf_single_of_normN hN']

/-! ## Rigidity -/

/-- **Degree `2` from a pivoted kernel.** -/
theorem hc_two_eq_of_kernelPiv [Infinite K] {P P' : MvPolynomial (Fin 8) K} {p q r : K}
    (hN : NormN P p q r) (hN' : NormN P' p q r) {piv : List ℕ} (hk : KernelPiv P' 2 piv)
    (hpiv : ∀ n ∈ piv, (decodeSet n).card = 2)
    (hcf : ∀ n ∈ piv, cf P (decodeSet n) = cf P' (decodeSet n)) :
    ∀ k ≤ 2, homogeneousComponent k P = homogeneousComponent k P' := by
  have h1 := hc_le_one_eq hN hN'
  obtain ⟨hP, hG, h0, -⟩ := hN
  obtain ⟨hP', hG', h0', -⟩ := hN'
  have hDL : ∀ j m, DL P' (homogeneousComponent 2 P - homogeneousComponent 2 P') j m = 0 :=
    fun j m ↦ by
      have := jet_sub_eq_DL (n := 1) le_rfl h1 j m
      rw [crossPolyV_vTab_eq_zero hP hG h0 j, crossPolyV_vTab_eq_zero hP' hG' h0' j] at this
      simpa using this.symm
  have hz := hk _ ((homogeneousComponent_isHomogeneous _ _).sub
    (homogeneousComponent_isHomogeneous _ _))
    (polyMA_sub (polyMA_homogeneousComponent hP _) (polyMA_homogeneousComponent hP' _)) hDL
    (fun n hn ↦ by
      rw [coeff_sub]
      have e1 := cf_hc P 2 (decodeSet n)
      have e2 := cf_hc P' 2 (decodeSet n)
      simp only [cf, hpiv n hn, ite_true] at e1 e2
      rw [e1, e2, sub_eq_zero]
      exact hcf n hn)
  intro k hk
  interval_cases k
  · exact h1 0 (by norm_num)
  · exact h1 1 le_rfl
  · exact sub_eq_zero.mp hz

/-- **Rigidity from kernel certificates**: two rules in the form (N) with the same first jet,
agreeing at the pivots, are equal if `D_L` has the pivoted zero kernel in degree `2` and zero
kernels in degrees `3..8`. -/
theorem eq_of_kernels [Infinite K] {P P' : MvPolynomial (Fin 8) K} {p q r : K}
    (hN : NormN P p q r) (hN' : NormN P' p q r) {piv : List ℕ} (hk2 : KernelPiv P' 2 piv)
    (hpiv : ∀ n ∈ piv, (decodeSet n).card = 2)
    (hcf : ∀ n ∈ piv, cf P (decodeSet n) = cf P' (decodeSet n))
    (hk : ∀ k, 2 < k → k ≤ 8 → KernelZero P' k) : P = P' :=
  eq_of_agree hN.1 hN'.1 hN.2.1 hN'.2.1 hN.2.2.1 hN'.2.2.1 (n₀ := 2) (by norm_num)
    (hc_two_eq_of_kernelPiv hN hN' hk2 hpiv hcf) hk

/-! ## The candidates -/

/-- The coefficients of the linear rule `∑ c_v X_v`. -/
def cfLin (c : Fin 8 → K) (T : Finset (Fin 8)) : K := if T.card = 1 then ∑ v ∈ T, c v else 0

/-- The coefficients of `Q_e(q)`. -/
def qeC (q : K) (T : Finset (Fin 8)) : K :=
  (if T = {0, 7} then q else 0) + (if T = {0, 5} then q ^ 2 else 0) +
    (if T = {2, 7} then 1 else 0) + (if T = {2, 5} then q else 0) +
    (if T = {1, 3} then -q ^ 2 else 0) + (if T = {1, 6} then -q else 0) +
    (if T = {3, 4} then -q else 0) + (if T = {4, 6} then -1 else 0)

/-- The candidate `L_c + μ Q_e(q)`. -/
def candP (c : Fin 8 → K) (μ q : K) : MvPolynomial (Fin 8) K :=
  Multiaffine.polynomial fun T ↦ cfLin c T + μ * qeC q T

theorem polyMA_candP (c : Fin 8 → K) (μ q : K) : PolyMA (candP c μ q) :=
  Multiaffine.degreeOf_polynomial_le_one _

theorem cf_candP (c : Fin 8 → K) (μ q : K) (T : Finset (Fin 8)) :
    cf (candP c μ q) T = cfLin c T + μ * qeC q T :=
  Multiaffine.coeff_polynomial_squarefree _ _

theorem sum_cfLin (c : Fin 8 → K) (x : Fin 8 → K) :
    ∑ T : Finset (Fin 8), cfLin c T * ∏ v ∈ T, x v = ∑ v, c v * x v := by
  simp only [cfLin, ite_mul, zero_mul]
  rw [← Finset.sum_filter, sum_card_one]
  simp

theorem sum_qeC (q : K) (x : Fin 8 → K) :
    ∑ T : Finset (Fin 8), qeC q T * ∏ v ∈ T, x v =
      q * (x 0 * x 7) + q ^ 2 * (x 0 * x 5) + x 2 * x 7 + q * (x 2 * x 5) -
        q ^ 2 * (x 1 * x 3) - q * (x 1 * x 6) - q * (x 3 * x 4) - x 4 * x 6 := by
  simp only [qeC, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp [Finset.prod_pair]
  ring

theorem eval_candP (c : Fin 8 → K) (μ q : K) (x : Fin 8 → K) :
    MvPolynomial.eval x (candP c μ q) = ∑ v, c v * x v +
      μ * (q * (x 0 * x 7) + q ^ 2 * (x 0 * x 5) + x 2 * x 7 + q * (x 2 * x 5) -
        q ^ 2 * (x 1 * x 3) - q * (x 1 * x 6) - q * (x 3 * x 4) - x 4 * x 6) := by
  rw [candP, Multiaffine.eval_polynomial, Multiaffine.residual]
  simp only [Multiaffine.monomial, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    sum_cfLin, sum_qeC]

theorem cf_candP_pair_zero (c : Fin 8 → K) (μ q : K) {a b : Fin 8} (hab : a ≠ b) :
    cf (candP c 0 q) {a, b} = 0 := by
  rw [cf_candP, cfLin, Finset.card_pair hab]
  simp

/-- The candidates are in the form (N) (given `IrrClass`, for generic agreement). -/
theorem normN_candP [IsAlgClosed K] [CharZero K] {p q r μ q' : K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (hirr : IrrClass (candP (segreVec p q r) μ q')) :
    NormN (candP (segreVec p q r) μ q') p q r := by
  refine ⟨polyMA_candP _ _ _, genericAgree_of_irrClass hirr, ?_, ?_, hp, hq, hr⟩
  · rw [eval_zero_eq_cf (polyMA_candP _ _ _), cf_candP]
    simp (config := { decide := true }) [cfLin, qeC]
  · funext v
    rw [grad_zero_eq_coeff, ← cf, cf_candP]
    fin_cases v <;> simp (config := { decide := true }) [cfLin, qeC]

theorem candP_zero_eq [Infinite K] {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (q' : K) :
    candP (segreVec p q r) 0 q' = u0AffPoly (p * q * r) p⁻¹ q⁻¹ r⁻¹ 0 := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_candP]
  simp only [u0AffPoly, segreVec, Fin.sum_univ_eight, zero_mul, add_zero, map_add, map_mul,
    eval_C, eval_X, map_zero]
  simp
  field_simp

theorem irrClass_candP_zero [Infinite K] {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (q' : K) : IrrClass (candP (segreVec p q r) 0 q') := by
  rw [candP_zero_eq hp hq hr]
  exact irrClass_of_u0Family (k := .affine) (u0Family_affine_iff.mpr ⟨_, _, _, _, 0,
    mul_ne_zero (mul_ne_zero hp hq) hr, inv_ne_zero hp, inv_ne_zero hq, inv_ne_zero hr, rfl⟩)

theorem candP_edge_eq [Infinite K] {q μ : K} (hμ : μ ≠ 0) :
    candP (segreVec (-1) q (-1)) μ q = C μ * u0EdgeQuad q 1 (1 / μ) := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_candP]
  simp only [u0EdgeQuad, segreVec, Fin.sum_univ_eight, map_mul, map_add, map_sub, eval_C, eval_X]
  simp
  field_simp
  ring

theorem irrClass_candP_edge [Infinite K] {q μ : K} (hq : q ≠ 0) (hμ : μ ≠ 0) :
    IrrClass (candP (segreVec (-1) q (-1)) μ q) := by
  rw [candP_edge_eq hμ]
  exact irrClass_of_u0Family (k := .edge) ⟨μ, q, 1, 1 / μ, hμ, hq, one_ne_zero, rfl⟩

end

end IntegrableSystems.CubeType.O2Thm5ParamRig
