module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingSetup
public import IntegrableSystems.Classification.CubeTypeO2ResidualWeightedCube
public import IntegrableSystems.Classification.CubeTypeReversalTransport
public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionExit

/-!
# Outer-Edge Exclusion for Möbius-Exit D2 Rules (`docs/conjectures/o2-jet-tower.md` §§120–121)

This module proves **Theorem 120.1**, **Lemma 121.1**, **Lemma 121.2**, **Proposition 121.3**,
and **Theorem 121.4** unconditionally (zero `sorry`, zero external axioms or CAS certificates):

1. **Theorem 120.1 (`false_of_goodRule_affine_f_eq_X4_on_Pi1`)**:
   No irreducible full-support multiaffine generically agreeing rule `R` has
   `W = B + (κ X₄ + c) A` (`κ ≠ 0`) vanishing on `Π₁ = {X₁ = X₂ = X₃}` while `A|_{Π₁} ≠ 0`.
2. **Affine Theorem 121.4 (`false_of_goodRule_affine_outerEdge_e4`,
   `false_of_goodRule_affine_outerEdge_e6`)**:
   No `GoodRule R` has `W = B + (κ X₄ + c) A` (or `B + (κ X₆ + c) A`) vanishing to order ≥ 2
   along `L₇`, with `A|_{L₇} ≠ 0` and `A|_{M_γ} = 0`.
3. **Möbius Theorem 121.4 (`false_of_goodRule_mobius_outerEdge`,
   `false_of_goodRule_d2Moving_mobius_outerEdge`)**:
   Over `[IsAlgClosed K] [CharZero K]`, no `GoodRule R` with a Möbius-exit doubly singular D2
   level factorization (`c₀₂` irreducible of bidegree `(1, 1)`, `c₀₂ ∣ ς₂`, `c₀ = rename midToRight c₀₂`)
   has outer-edge lower gradient `G = ψ'(q) e₄` or `G = ψ'(q) e₆` at the generic level datum.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

open Function Finset MvPolynomial DualNumber
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ConjSInfra
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ResidualWeightedDivisor
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge
open IntegrableSystems.CubeType.ReversalTransport

noncomputable section

/-! ## Section 1: Core algebraic & multiaffine helpers -/

section CoreHelpers

variable {K : Type*} [Field K]

private theorem degreeOf_pderiv_le {n : ℕ} (i j : Fin n) (P : MvPolynomial (Fin n) K) :
    (pderiv i P).degreeOf j ≤ P.degreeOf j := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm
  have hle := le_degreeOf_of_mem_support j (mem_support_iff.mpr hne)
  simp only [Finsupp.coe_add, Pi.add_apply] at hle; omega

private theorem degreeOf_aeval_update_zero_le {n : ℕ} (i j : Fin n) (P : MvPolynomial (Fin n) K) :
    (aeval (update (X : Fin n → MvPolynomial (Fin n) K) i 0) P).degreeOf j ≤ P.degreeOf j := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  by_contra hlt; push Not at hlt
  apply (mem_support_iff.mp hm)
  rw [P.as_sum, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  by_cases hdi : d i = 0
  · have hprod : ∏ k : Fin n, update (X : Fin n → MvPolynomial (Fin n) K) i 0 k ^ d k =
        monomial d 1 := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [hdi]
      · simp [update, hki]
    rw [hprod, MvPolynomial.algebraMap_eq, coeff_C_mul, coeff_monomial]
    have hne : d ≠ m := fun heq => by
      subst heq; have := le_degreeOf_of_mem_support j hd; omega
    simp [hne]
  · have hzero : ∏ k : Fin n, update (X : Fin n → MvPolynomial (Fin n) K) i 0 k ^ d k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [update, zero_pow hdi])
    simp [hzero]

private theorem aeval_eq_of_vars_subset_oe {m : ℕ} {S : Type*} [CommSemiring S] [Algebra K S]
    {f g : Fin m → S} {P : MvPolynomial (Fin m) K} (h : ∀ i, P.degreeOf i ≠ 0 → f i = g i) :
    aeval f P = aeval g P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hdi : d i = 0
  · simp [hdi]
  · rw [h i (by have := le_degreeOf_of_mem_support i hd; omega)]

private theorem degreeOf_aeval_eq_zero_of_vars {m n : ℕ} {j : Fin n}
    {f : Fin m → MvPolynomial (Fin n) K} {P : MvPolynomial (Fin m) K}
    (hf : ∀ i, P.degreeOf i ≠ 0 → (f i).degreeOf j = 0) :
    (aeval f P).degreeOf j = 0 := by
  rw [P.as_sum, map_sum]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), MvPolynomial.algebraMap_eq]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le _ _ _).trans (Finset.sum_eq_zero fun i _ => ?_).le
  by_cases hdi : d i = 0
  · simp [hdi]
  · have hdeg : P.degreeOf i ≠ 0 := by
      have := le_degreeOf_of_mem_support i hd; omega
    exact Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans (by rw [hf i hdeg, mul_zero]))

private theorem not_mem_vars_of_degreeOf_eq_zero {n : ℕ} {i : Fin n}
    {P : MvPolynomial (Fin n) K} (hd : P.degreeOf i = 0) : i ∉ P.vars := by
  intro hm
  obtain ⟨m, hms, him⟩ := (mem_vars_iff_mem_support i).mp hm
  have h1 := le_trans (le_degreeOf_of_mem_support i hms) (le_of_eq hd)
  have h2 := Finsupp.mem_support_iff.mp him
  omega

private theorem polyMA_pivot7Free {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (i : Fin 7) :
    (pivot7Free R).degreeOf i ≤ 1 := by
  have h1 := congrArg (pderiv (7 : Fin 8)) (eq_X7_mul_pivot7Free_add_const7Free hR)
  have hpd7 : ∀ P : MvPolynomial (Fin 7) K, pderiv (7 : Fin 8) (rename Fin.castSucc P) = 0 := fun P =>
    pderiv_eq_zero_of_notMem_vars fun hm => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc P hm)
      exact Fin.castSucc_ne_last k hk
  simp only [map_add, Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, hpd7, mul_zero,
    add_zero, zero_add] at h1
  have hdeg := degreeOf_rename_of_injective (Fin.castSucc_injective 7) (p := pivot7Free R) i
  rw [← h1] at hdeg
  exact hdeg.symm.le.trans ((degreeOf_pderiv_le 7 i.castSucc R).trans (hR i.castSucc))

private theorem polyMA_const7Free {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (i : Fin 7) :
    (const7Free R).degreeOf i ≤ 1 := by
  have h1 := congrArg (aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0))
    (eq_X7_mul_pivot7Free_add_const7Free hR)
  have hfix : ∀ P : MvPolynomial (Fin 7) K,
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) (rename Fin.castSucc P) =
        rename Fin.castSucc P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | mul_X f k hf =>
      rw [map_mul, rename_X, map_mul, hf, aeval_X, update_of_ne (show k.castSucc ≠ 7 from Fin.castSucc_ne_last k)]
  rw [map_add, map_mul, aeval_X, update_self, zero_mul, zero_add, hfix] at h1
  have hdeg := degreeOf_rename_of_injective (Fin.castSucc_injective 7) (p := const7Free R) i
  rw [← h1] at hdeg
  exact hdeg.symm.le.trans ((degreeOf_aeval_update_zero_le 7 i.castSucc R).trans (hR i.castSucc))

private theorem pivot7Free_ne_zero_of_goodRule {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) :
    pivot7Free R ≠ 0 := by
  intro hz
  have hR := eq_X7_mul_pivot7Free_add_const7Free hGood.1
  rw [hz, map_zero, mul_zero, zero_add] at hR
  have h7 : (7 : Fin 8) ∈ R.vars := by rw [hGood.2.2.1]; exact Finset.mem_univ 7
  rw [hR] at h7
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc (const7Free R) h7)
  exact Fin.castSucc_ne_last k hk

private theorem degreeOf_R_eq_one_of_goodRule {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    (j : Fin 8) : R.degreeOf j = 1 := by
  have hle := hGood.1 j
  have hne : R.degreeOf j ≠ 0 := by
    intro h0
    exact not_mem_vars_of_degreeOf_eq_zero h0 (by rw [hGood.2.2.1]; exact Finset.mem_univ j)
  omega

/-- Chain rule for `pderiv j` of `aeval F P`. -/
private theorem pderiv_aeval_oe {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) K)
    (j : Fin n) (P : MvPolynomial (Fin m) K) :
    pderiv j (aeval F P) = ∑ i : Fin m, aeval F (pderiv i P) * pderiv j (F i) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, pderiv_X, hf, map_add]
    have hsum1 : ∑ i : Fin m, (aeval F f * aeval F ((Pi.single i 1 : Fin m → MvPolynomial (Fin m) K) k) +
        F k * aeval F (pderiv i f)) * pderiv j (F i) =
      aeval F f * pderiv j (F k) + F k * ∑ i : Fin m, aeval F (pderiv i f) * pderiv j (F i) := by
      rw [Finset.sum_congr rfl fun i _ => add_mul _ _ _, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single k]
        · simp [Pi.single_eq_same]
        · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum1]

/-- For a `GoodRule R`, no coordinate `i : Fin 7` can be eliminated from the rational map `-B/A`:
`pderiv i (const7Free R) * pivot7Free R ≠ const7Free R * pderiv i (pivot7Free R)`. -/
private theorem not_blind_var_of_goodRule {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    (i : Fin 7) :
    pderiv i (const7Free R) * pivot7Free R ≠ const7Free R * pderiv i (pivot7Free R) := by
  intro heq
  set A := pivot7Free R
  set B := const7Free R
  have hA_ne : A ≠ 0 := pivot7Free_ne_zero_of_goodRule hGood
  obtain ⟨hA_dec, hA1_d, hA0_d⟩ := affine_decomp_var i (polyMA_pivot7Free hGood.1 i)
  obtain ⟨hB_dec, hB1_d, hB0_d⟩ := affine_decomp_var i (polyMA_const7Free hGood.1 i)
  set A₁ := pderiv i A; set A₀ := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) i 0) A
  set B₁ := pderiv i B; set B₀ := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) i 0) B
  change A = X i * A₁ + A₀ at hA_dec
  change B = X i * B₁ + B₀ at hB_dec
  have hcross0 : B₁ * A₀ = B₀ * A₁ := by
    have h1 : B₁ * A = B * A₁ := heq
    rw [hA_dec, hB_dec] at h1
    linear_combination h1
  have hR_eq : R = X 7 * rename Fin.castSucc A + rename Fin.castSucc B :=
    eq_X7_mul_pivot7Free_add_const7Free hGood.1
  have hPrime : Prime R := UniqueFactorizationMonoid.irreducible_iff_prime.mp hGood.2.1
  have hnot_dvd_cast : ∀ Q : MvPolynomial (Fin 7) K, Q ≠ 0 → ¬ R ∣ rename Fin.castSucc Q := by
    intro Q hQ ⟨q, hq⟩
    have hren_ne : rename Fin.castSucc Q ≠ 0 := fun h0 =>
      hQ (rename_injective Fin.castSucc (Fin.castSucc_injective 7) (h0.trans (map_zero _).symm))
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hren_ne)
    have hd7 : (rename Fin.castSucc Q).degreeOf 7 = 0 :=
      degreeOf_eq_zero_of_notMem fun hm => by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc Q hm)
        exact Fin.castSucc_ne_last k hk
    have hmul := degreeOf_mul_eq (n := (7 : Fin 8)) hGood.2.1.ne_zero hq_ne
    rw [← hq, hd7, degreeOf_R_eq_one_of_goodRule hGood 7] at hmul; omega
  have hcontrad_free : ∀ a b : MvPolynomial (Fin 7) K,
      b ≠ 0 → a.degreeOf i = 0 → b.degreeOf i = 0 → b * B = a * A → False := by
    intro a b hb ha_d hb_d hab
    have hmul : rename Fin.castSucc b * R =
        rename Fin.castSucc A * (X 7 * rename Fin.castSucc b + rename Fin.castSucc a) := by
      rw [hR_eq]
      have hab' := congrArg (rename Fin.castSucc) hab
      simp only [map_mul] at hab'
      linear_combination hab'
    have hdvd : R ∣ rename Fin.castSucc A * (X 7 * rename Fin.castSucc b + rename Fin.castSucc a) :=
      ⟨rename Fin.castSucc b, by linear_combination -hmul⟩
    rcases hPrime.dvd_or_dvd hdvd with h1 | h2
    · exact hnot_dvd_cast A hA_ne h1
    · obtain ⟨q, hq⟩ := h2
      have hne_rhs : X 7 * rename Fin.castSucc b + rename Fin.castSucc a ≠ 0 := by
        intro h0
        have hpd := congrArg (pderiv (7 : Fin 8)) h0
        have hpd_ren : ∀ F : MvPolynomial (Fin 7) K, pderiv (7 : Fin 8) (rename Fin.castSucc F) = 0 := fun F =>
          pderiv_eq_zero_of_notMem_vars fun hm => by
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (vars_rename Fin.castSucc F hm)
            exact Fin.castSucc_ne_last k hk
        simp only [map_add, Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, hpd_ren,
          mul_zero, add_zero, zero_add, map_zero] at hpd
        exact hb (rename_injective Fin.castSucc (Fin.castSucc_injective 7) (hpd.trans (map_zero _).symm))
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hne_rhs)
      have hrhs_di : (X 7 * rename Fin.castSucc b + rename Fin.castSucc a).degreeOf i.castSucc = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) ?_)
        · rw [degreeOf_X, ite_eq_right_iff.mpr (fun h => absurd h (show i.castSucc ≠ 7 from Fin.castSucc_ne_last i)), zero_add,
            degreeOf_rename_of_injective (Fin.castSucc_injective 7) i, hb_d]
        · rw [degreeOf_rename_of_injective (Fin.castSucc_injective 7) i, ha_d]
      have hdeg := degreeOf_mul_eq (n := i.castSucc) hGood.2.1.ne_zero hq_ne
      rw [← hq, hrhs_di, degreeOf_R_eq_one_of_goodRule hGood i.castSucc] at hdeg; omega
  by_cases hA0 : A₀ = 0
  · have hA1_ne : A₁ ≠ 0 := fun hz => hA_ne (by rw [hA_dec, hz, hA0]; simp)
    have hB0 : B₀ = 0 := (mul_eq_zero.mp (by rw [hA0, mul_zero] at hcross0; exact hcross0.symm)).resolve_right hA1_ne
    exact hcontrad_free B₁ A₁ hA1_ne hB1_d hA1_d (by rw [hA_dec, hB_dec, hA0, hB0]; ring)
  · exact hcontrad_free B₀ A₀ hA0 hB0_d hA0_d (by rw [hA_dec, hB_dec]; linear_combination X i * hcross0)

/-- Coefficient extraction for `c0 + X i * c1 + X i^2 * c2 + X i^3 * c3 = 0` when all `c_k`
are free of `X i`. -/
private theorem poly_deg3_eq_zero_of_free {n : ℕ} (i : Fin n) {c0 c1 c2 c3 : MvPolynomial (Fin n) K}
    (hc0 : c0.degreeOf i = 0) (hc1 : c1.degreeOf i = 0)
    (hc2 : c2.degreeOf i = 0) (hc3 : c3.degreeOf i = 0)
    (hsum : c0 + X i * c1 + X i ^ 2 * c2 + X i ^ 3 * c3 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have hci : ∀ (Q : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ), Q.degreeOf i = 0 → d i ≠ 0 → Q.coeff d = 0 := by
    intro Q d hQd hdi; by_contra hne
    have := le_trans (le_degreeOf_of_mem_support i (mem_support_iff.mpr hne)) (le_of_eq hQd); omega
  have hpow : ∀ (k : ℕ) (Q : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ),
      (X i ^ k * Q).coeff d = if k ≤ d i then Q.coeff (d - Finsupp.single i k) else 0 := by
    intro k Q d
    rw [show (X i : MvPolynomial (Fin n) K) ^ k = monomial (Finsupp.single i k) 1 by
      rw [MvPolynomial.X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one],
      coeff_monomial_mul']
    have hiff : Finsupp.single i k ≤ d ↔ k ≤ d i := by
      constructor
      · intro h; simpa using h i
      · intro h r; by_cases hr : r = i
        · subst hr; simpa using h
        · simp [Finsupp.single_apply, Ne.symm hr]
    by_cases hk : k ≤ d i
    · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr hk) hn),
          ite_eq_left_iff.mpr (fun hn => absurd hk hn), one_mul]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hk),
          ite_eq_right_iff.mpr (fun h => absurd h hk)]
  have hca : ∀ (a b : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ), (a + b).coeff d = a.coeff d + b.coeff d :=
    fun _ _ _ => rfl
  have hc0z : ∀ (d : Fin n →₀ ℕ), (0 : MvPolynomial (Fin n) K).coeff d = 0 := fun _ => rfl
  have hc3_0 : c3 = 0 := by
    ext m; by_cases hm : m i = 0
    · have h := congrArg (fun P : MvPolynomial (Fin n) K => P.coeff (m + Finsupp.single i 3)) hsum
      rw [hc0z, hca, hca, hca, show X i * c1 = X i ^ 1 * c1 by ring, hpow 1, hpow 2, hpow 3] at h
      have h1 : (m + Finsupp.single i 3 : Fin n →₀ ℕ) i = 3 := by simp [hm]
      have h2 : (m + Finsupp.single i 3 - Finsupp.single i 1 : Fin n →₀ ℕ) i = 2 := by simp [hm]
      have h3 : (m + Finsupp.single i 3 - Finsupp.single i 2 : Fin n →₀ ℕ) i = 1 := by simp [hm]
      rw [hci c0 _ hc0 (by omega),
          ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn),
          ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn),
          ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn),
          hci c1 _ hc1 (by omega), hci c2 _ hc2 (by omega),
          zero_add, zero_add, zero_add, add_tsub_cancel_right] at h
      exact h
    · exact hci c3 m hc3 hm
  rw [hc3_0, mul_zero, add_zero] at hsum
  have hc2_0 : c2 = 0 := by
    ext m; by_cases hm : m i = 0
    · have h := congrArg (fun P : MvPolynomial (Fin n) K => P.coeff (m + Finsupp.single i 2)) hsum
      rw [hc0z, hca, hca, show X i * c1 = X i ^ 1 * c1 by ring, hpow 1, hpow 2] at h
      have h1 : (m + Finsupp.single i 2 : Fin n →₀ ℕ) i = 2 := by simp [hm]
      have h2 : (m + Finsupp.single i 2 - Finsupp.single i 1 : Fin n →₀ ℕ) i = 1 := by simp [hm]
      rw [hci c0 _ hc0 (by omega),
          ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn),
          ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn),
          hci c1 _ hc1 (by omega), zero_add, zero_add, add_tsub_cancel_right] at h
      exact h
    · exact hci c2 m hc2 hm
  rw [hc2_0, mul_zero, add_zero] at hsum
  have hc1_0 : c1 = 0 := by
    ext m; by_cases hm : m i = 0
    · have h := congrArg (fun P : MvPolynomial (Fin n) K => P.coeff (m + Finsupp.single i 1)) hsum
      rw [hc0z, hca, show X i * c1 = X i ^ 1 * c1 by ring, hpow 1] at h
      have h1 : (m + Finsupp.single i 1 : Fin n →₀ ℕ) i = 1 := by simp [hm]
      rw [hci c0 _ hc0 (by omega),
          ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn),
          zero_add, add_tsub_cancel_right] at h
      exact h
    · exact hci c1 m hc1 hm
  rw [hc1_0, mul_zero, add_zero] at hsum
  exact ⟨hsum, hc1_0, hc2_0, hc3_0⟩

/-- 1-pair affine vanishing lemma: if `F` has `degreeOf i ≤ 1`, `degreeOf j ≤ 1` (`i ≠ j`), `κ ≠ 0`,
and `aeval (update X j (C κ * X i + C c)) F = 0`, then `F = (X j - C κ * X i - C c) * pderiv j F`,
with `(pderiv j F).degreeOf i = 0` and `(pderiv j F).degreeOf j = 0`. -/
private theorem dvd_affine_pair_of_vanish {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {κ c : K} (hκ : κ ≠ 0) {F : MvPolynomial (Fin n) K}
    (hi : F.degreeOf i ≤ 1) (hj : F.degreeOf j ≤ 1)
    (hvan : aeval (update (X : Fin n → MvPolynomial (Fin n) K) j (C κ * X i + C c)) F = 0) :
    F = (X j - C κ * X i - C c) * pderiv j F ∧
      (pderiv j F).degreeOf i = 0 ∧ (pderiv j F).degreeOf j = 0 := by
  obtain ⟨hF_j, hFj1_dj, hFj0_dj⟩ := affine_decomp_var j hj
  set P1 := pderiv j F
  set P0 := aeval (update (X : Fin n → MvPolynomial (Fin n) K) j 0) F
  have hP1_di : P1.degreeOf i ≤ 1 := (degreeOf_pderiv_le j i F).trans hi
  have hP0_di : P0.degreeOf i ≤ 1 := (degreeOf_aeval_update_zero_le j i F).trans hi
  obtain ⟨hP1_i, h11_di, h01_di⟩ := affine_decomp_var i hP1_di
  obtain ⟨hP0_i, h10_di, h00_di⟩ := affine_decomp_var i hP0_di
  set f11 := pderiv i P1
  set f01 := aeval (update (X : Fin n → MvPolynomial (Fin n) K) i 0) P1
  set f10 := pderiv i P0
  set f00 := aeval (update (X : Fin n → MvPolynomial (Fin n) K) i 0) P0
  change P1 = X i * f11 + f01 at hP1_i
  change P0 = X i * f10 + f00 at hP0_i
  have hf11_dj : f11.degreeOf j = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le i j P1).trans hFj1_dj.le)
  have hf01_dj : f01.degreeOf j = 0 := Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le i j P1).trans hFj1_dj.le)
  have hf10_dj : f10.degreeOf j = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le i j P0).trans hFj0_dj.le)
  have hf00_dj : f00.degreeOf j = 0 := Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le i j P0).trans hFj0_dj.le)
  have hfix : ∀ Q : MvPolynomial (Fin n) K, Q.degreeOf j = 0 →
      aeval (update (X : Fin n → MvPolynomial (Fin n) K) j (C κ * X i + C c)) Q = Q := fun Q hQj => by
    conv_rhs => rw [← aeval_X_left_apply Q]
    exact aeval_eq_of_degreeOf_eq_zero hQj (fun k hk => by simp [update, hk])
  have hsub : (f00 + C c * f01) + X i * (f10 + C κ * f01 + C c * f11) +
      X i ^ 2 * (C κ * f11) + X i ^ 3 * 0 = 0 := by
    have h := hvan
    rw [hF_j, hP1_i, hP0_i, map_add, map_mul, map_add, map_mul, map_add, map_mul,
      aeval_X, aeval_X, update_self, update_of_ne hij,
      hfix f11 hf11_dj, hfix f01 hf01_dj, hfix f10 hf10_dj, hfix f00 hf00_dj] at h
    linear_combination h
  have hd_c0 : (f00 + C c * f01).degreeOf i = 0 := Nat.eq_zero_of_le_zero <|
    (degreeOf_add_le _ _ _).trans (max_le h00_di.le ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact h01_di.le)))
  have hd_c1 : (f10 + C κ * f01 + C c * f11).degreeOf i = 0 := Nat.eq_zero_of_le_zero <|
    (degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_add_le _ _ _).trans (max_le h10_di.le ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact h01_di.le))))
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact h11_di.le)))
  have hd_c2 : (C κ * f11).degreeOf i = 0 := Nat.eq_zero_of_le_zero <|
    (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact h11_di.le)
  obtain ⟨hc0, hc1, hc2, _⟩ := poly_deg3_eq_zero_of_free i hd_c0 hd_c1 hd_c2 (by simp) hsub
  have hf11_0 : f11 = 0 := (mul_eq_zero.mp hc2).resolve_left (C_ne_zero.mpr hκ)
  have hf10_eq : f10 = -(C κ * f01) := by rw [hf11_0, mul_zero, add_zero] at hc1; exact eq_neg_of_add_eq_zero_left hc1
  have hf00_eq : f00 = -(C c * f01) := eq_neg_of_add_eq_zero_left hc0
  have hP1_eq : P1 = f01 := by rw [hP1_i, hf11_0, mul_zero, zero_add]
  refine ⟨?_, by rw [hP1_eq]; exact h01_di, hFj1_dj⟩
  rw [hF_j, hP1_eq, hP0_i, hf10_eq, hf00_eq]; ring

/-- **Lemma 120.0 (1)**: structure of multiaffine `P : MvPolynomial (Fin 7) K` vanishing on
`S = {X 5 = κ X 1 + c, X 6 = κ X 2 + c}` (`κ ≠ 0`). -/
private theorem vanish_S_decomp {κ c : K} (hκ : κ ≠ 0) {P : MvPolynomial (Fin 7) K}
    (hP : ∀ i : Fin 7, P.degreeOf i ≤ 1)
    (hvan : aeval (![X 0, X 1, X 2, X 3, X 4, C κ * X 1 + C c, C κ * X 2 + C c] :
      Fin 7 → MvPolynomial (Fin 7) K) P = 0) :
    ∃ Q₁ Q₂ : MvPolynomial (Fin 7) K,
      P = (X 5 - C κ * X 1 - C c) * Q₁ + (X 6 - C κ * X 2 - C c) * Q₂ ∧
      Q₁.degreeOf 1 = 0 ∧ Q₁.degreeOf 5 = 0 ∧ (∀ i, Q₁.degreeOf i ≤ 1) ∧
      Q₂.degreeOf 2 = 0 ∧ Q₂.degreeOf 6 = 0 ∧ (∀ i, Q₂.degreeOf i ≤ 1) := by
  let Smap : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 2, X 3, X 4, C κ * X 1 + C c, C κ * X 2 + C c]
  obtain ⟨hP5, hP5_1, hP5_0⟩ := affine_decomp_var (5 : Fin 7) (hP 5)
  set A5 := pderiv (5 : Fin 7) P
  set B5 := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 5 0) P
  obtain ⟨hA5_1, hp11_1, hp01_1⟩ := affine_decomp_var (1 : Fin 7) ((degreeOf_pderiv_le 5 1 P).trans (hP 1))
  obtain ⟨hB5_1, hp10_1, hp00_1⟩ := affine_decomp_var (1 : Fin 7) ((degreeOf_aeval_update_zero_le 5 1 P).trans (hP 1))
  set p11 := pderiv (1 : Fin 7) A5
  set p01 := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 1 0) A5
  set p10 := pderiv (1 : Fin 7) B5
  set p00 := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 1 0) B5
  change A5 = X 1 * p11 + p01 at hA5_1
  change B5 = X 1 * p10 + p00 at hB5_1
  have hd_free : ∀ (Q : MvPolynomial (Fin 7) K),
      Q = p11 ∨ Q = p01 ∨ Q = p10 ∨ Q = p00 →
      Q.degreeOf 1 = 0 ∧ Q.degreeOf 5 = 0 ∧ ∀ i, Q.degreeOf i ≤ 1 := by
    intro Q hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact ⟨hp11_1, Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 1 5 A5).trans hP5_1.le),
        fun i => (degreeOf_pderiv_le 1 i A5).trans ((degreeOf_pderiv_le 5 i P).trans (hP i))⟩
    · exact ⟨hp01_1, Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le 1 5 A5).trans hP5_1.le),
        fun i => (degreeOf_aeval_update_zero_le 1 i A5).trans ((degreeOf_pderiv_le 5 i P).trans (hP i))⟩
    · exact ⟨hp10_1, Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 1 5 B5).trans hP5_0.le),
        fun i => (degreeOf_pderiv_le 1 i B5).trans ((degreeOf_aeval_update_zero_le 5 i P).trans (hP i))⟩
    · exact ⟨hp00_1, Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le 1 5 B5).trans hP5_0.le),
        fun i => (degreeOf_aeval_update_zero_le 1 i B5).trans ((degreeOf_aeval_update_zero_le 5 i P).trans (hP i))⟩
  set R0 := p00 + C c * p01
  set R1 := p10 + C κ * p01
  set R2 := p11
  have hP_rew : P = (X 5 - C κ * X 1 - C c) * p01 + R0 + X 1 * R1 + X 1 * X 5 * R2 := by
    rw [hP5, hA5_1, hB5_1]; simp only [R0, R1, R2]; ring
  let H6map : Fin 7 → MvPolynomial (Fin 7) K := update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (C κ * X 2 + C c)
  have hS_eq_H6 : ∀ Q : MvPolynomial (Fin 7) K, Q.degreeOf 5 = 0 → aeval Smap Q = aeval H6map Q := fun Q hQ5 =>
    aeval_eq_of_degreeOf_eq_zero hQ5 (fun j hj => by fin_cases j <;> simp [Smap, H6map] at hj ⊢)
  have hH6_d1 : ∀ Q : MvPolynomial (Fin 7) K, Q.degreeOf 1 = 0 → (aeval H6map Q).degreeOf 1 = 0 := by
    intro Q hQ1
    refine degreeOf_aeval_eq_zero_of_vars fun i hi => ?_
    fin_cases i
    · simp [H6map, degreeOf_X]
    · exact absurd hQ1 hi
    · simp [H6map, degreeOf_X]
    · simp [H6map, degreeOf_X]
    · simp [H6map, degreeOf_X]
    · simp [H6map, degreeOf_X]
    · simp only [H6map, update_self]
      exact Nat.eq_zero_of_le_zero <| (degreeOf_add_le _ _ _).trans (max_le
        ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp)) (by rw [degreeOf_C]))
  have hR0_d1 : R0.degreeOf 1 = 0 := Nat.eq_zero_of_le_zero <|
    (degreeOf_add_le _ _ _).trans (max_le (hd_free _ (Or.inr (Or.inr (Or.inr rfl)))).1.le
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact (hd_free _ (Or.inr (Or.inl rfl))).1.le)))
  have hR0_d5 : R0.degreeOf 5 = 0 := Nat.eq_zero_of_le_zero <|
    (degreeOf_add_le _ _ _).trans (max_le (hd_free _ (Or.inr (Or.inr (Or.inr rfl)))).2.1.le
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact (hd_free _ (Or.inr (Or.inl rfl))).2.1.le)))
  have hR1_d1 : R1.degreeOf 1 = 0 := Nat.eq_zero_of_le_zero <|
    (degreeOf_add_le _ _ _).trans (max_le (hd_free _ (Or.inr (Or.inr (Or.inl rfl)))).1.le
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact (hd_free _ (Or.inr (Or.inl rfl))).1.le)))
  have hR1_d5 : R1.degreeOf 5 = 0 := Nat.eq_zero_of_le_zero <|
    (degreeOf_add_le _ _ _).trans (max_le (hd_free _ (Or.inr (Or.inr (Or.inl rfl)))).2.1.le
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact (hd_free _ (Or.inr (Or.inl rfl))).2.1.le)))
  have hR2_d1 : R2.degreeOf 1 = 0 := (hd_free _ (Or.inl rfl)).1
  have hR2_d5 : R2.degreeOf 5 = 0 := (hd_free _ (Or.inl rfl)).2.1
  have hS_van : aeval H6map R0 + X 1 * (aeval H6map R1 + C c * aeval H6map R2) +
      X 1 ^ 2 * (C κ * aeval H6map R2) + X 1 ^ 3 * 0 = 0 := by
    have h := hvan
    change aeval Smap P = 0 at h
    rw [hP_rew] at h
    simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
      hS_eq_H6 R0 hR0_d5, hS_eq_H6 R1 hR1_d5, hS_eq_H6 R2 hR2_d5] at h
    simp only [Smap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  obtain ⟨hR0_van, hR12_van, hR2_van', _⟩ := poly_deg3_eq_zero_of_free (1 : Fin 7)
    (hH6_d1 R0 hR0_d1)
    (Nat.eq_zero_of_le_zero <| (degreeOf_add_le _ _ _).trans (max_le (hH6_d1 R1 hR1_d1).le
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact (hH6_d1 R2 hR2_d1).le))))
    (Nat.eq_zero_of_le_zero <| (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact (hH6_d1 R2 hR2_d1).le))
    (by simp) hS_van
  have hR2_van : aeval H6map R2 = 0 := (mul_eq_zero.mp hR2_van').resolve_left (C_ne_zero.mpr hκ)
  have hR1_van : aeval H6map R1 = 0 := by rwa [hR2_van, mul_zero, add_zero] at hR12_van
  have hR0_ma : ∀ i, R0.degreeOf i ≤ 1 := fun i =>
    (degreeOf_add_le _ _ _).trans (max_le ((hd_free _ (Or.inr (Or.inr (Or.inr rfl)))).2.2 i)
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact (hd_free _ (Or.inr (Or.inl rfl))).2.2 i)))
  have hR1_ma : ∀ i, R1.degreeOf i ≤ 1 := fun i =>
    (degreeOf_add_le _ _ _).trans (max_le ((hd_free _ (Or.inr (Or.inr (Or.inl rfl)))).2.2 i)
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact (hd_free _ (Or.inr (Or.inl rfl))).2.2 i)))
  have hR2_ma : ∀ i, R2.degreeOf i ≤ 1 := (hd_free _ (Or.inl rfl)).2.2
  obtain ⟨hR0_eq, hr0_d2, hr0_d6⟩ := dvd_affine_pair_of_vanish (i := 2) (j := 6) (by decide) hκ (hR0_ma 2) (hR0_ma 6) hR0_van
  obtain ⟨hR1_eq, hr1_d2, hr1_d6⟩ := dvd_affine_pair_of_vanish (i := 2) (j := 6) (by decide) hκ (hR1_ma 2) (hR1_ma 6) hR1_van
  obtain ⟨hR2_eq, hr2_d2, hr2_d6⟩ := dvd_affine_pair_of_vanish (i := 2) (j := 6) (by decide) hκ (hR2_ma 2) (hR2_ma 6) hR2_van
  set r0 := pderiv (6 : Fin 7) R0
  set r1 := pderiv (6 : Fin 7) R1
  set r2 := pderiv (6 : Fin 7) R2
  set Q₂ := r0 + X 1 * r1 + X 1 * X 5 * r2
  have hQ2_d2 : Q₂.degreeOf 2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans (max_le hr0_d2.le ?_)) ?_)
    · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp [hr1_d2])
    · exact (degreeOf_mul_le _ _ _).trans (by rw [hr2_d2, add_zero]; exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X, degreeOf_X]; simp))
  have hQ2_d6 : Q₂.degreeOf 6 = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans (max_le hr0_d6.le ?_)) ?_)
    · exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp [hr1_d6])
    · exact (degreeOf_mul_le _ _ _).trans (by rw [hr2_d6, add_zero]; exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X, degreeOf_X]; simp))
  have hr_d1 : r0.degreeOf 1 = 0 ∧ r1.degreeOf 1 = 0 ∧ r2.degreeOf 1 = 0 :=
    ⟨Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 1 R0).trans hR0_d1.le),
     Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 1 R1).trans hR1_d1.le),
     Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 1 R2).trans hR2_d1.le)⟩
  have hr_d5 : r0.degreeOf 5 = 0 ∧ r1.degreeOf 5 = 0 ∧ r2.degreeOf 5 = 0 :=
    ⟨Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 5 R0).trans hR0_d5.le),
     Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 5 R1).trans hR1_d5.le),
     Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 5 R2).trans hR2_d5.le)⟩
  have hQ2_ma : ∀ i, Q₂.degreeOf i ≤ 1 := by
    intro i
    have hi0 : r0.degreeOf i ≤ 1 := (degreeOf_pderiv_le 6 i R0).trans (hR0_ma i)
    have hi1 : r1.degreeOf i ≤ 1 := (degreeOf_pderiv_le 6 i R1).trans (hR1_ma i)
    have hi2 : r2.degreeOf i ≤ 1 := (degreeOf_pderiv_le 6 i R2).trans (hR2_ma i)
    refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans (max_le hi0 ?_)) ?_)
    · refine (degreeOf_mul_le _ _ _).trans ?_
      by_cases h1 : i = 1
      · subst h1; simp [degreeOf_X, hr_d1.2.1]
      · simp [degreeOf_X, h1, hi1]
    · refine (degreeOf_mul_le _ _ _).trans ?_
      by_cases h1 : i = 1
      · subst h1
        have : (X (1 : Fin 7) * X 5 : MvPolynomial (Fin 7) K).degreeOf 1 ≤ 1 :=
          (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X, degreeOf_X]; simp)
        rw [hr_d1.2.2, add_zero]; exact this
      · by_cases h5 : i = 5
        · subst h5
          have : (X (1 : Fin 7) * X 5 : MvPolynomial (Fin 7) K).degreeOf 5 ≤ 1 :=
            (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X, degreeOf_X]; simp)
          rw [hr_d5.2.2, add_zero]; exact this
        · have : (X (1 : Fin 7) * X 5 : MvPolynomial (Fin 7) K).degreeOf i = 0 := Nat.eq_zero_of_le_zero <|
            (degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X, h1, h5])
          rw [this, zero_add]; exact hi2
  refine ⟨p01, Q₂, ?_, (hd_free _ (Or.inr (Or.inl rfl))).1, (hd_free _ (Or.inr (Or.inl rfl))).2.1,
    (hd_free _ (Or.inr (Or.inl rfl))).2.2, hQ2_d2, hQ2_d6, hQ2_ma⟩
  conv_lhs => rw [hP_rew, hR0_eq, hR1_eq, hR2_eq]
  simp only [Q₂, r0, r1, r2]; ring

/-- **Lemma 120.0 (2)**: if `P = u₅ Q₁ + u₆ Q₂` (as above) also has `Q₁|_S = Q₂|_S = 0`,
then `u₅ * u₆ ∣ P`. -/
private theorem dvd_u5_u6_of_vanish_Q1_Q2 {κ c : K} (hκ : κ ≠ 0)
    {P Q₁ Q₂ : MvPolynomial (Fin 7) K}
    (hP_eq : P = (X 5 - C κ * X 1 - C c) * Q₁ + (X 6 - C κ * X 2 - C c) * Q₂)
    (hQ1_d1 : Q₁.degreeOf 1 = 0) (hQ1_d5 : Q₁.degreeOf 5 = 0) (hQ1_ma : ∀ i, Q₁.degreeOf i ≤ 1)
    (hQ2_d2 : Q₂.degreeOf 2 = 0) (hQ2_d6 : Q₂.degreeOf 6 = 0) (hQ2_ma : ∀ i, Q₂.degreeOf i ≤ 1)
    (hQ1_S : aeval (![X 0, X 1, X 2, X 3, X 4, C κ * X 1 + C c, C κ * X 2 + C c] :
      Fin 7 → MvPolynomial (Fin 7) K) Q₁ = 0)
    (hQ2_S : aeval (![X 0, X 1, X 2, X 3, X 4, C κ * X 1 + C c, C κ * X 2 + C c] :
      Fin 7 → MvPolynomial (Fin 7) K) Q₂ = 0) :
    ((X 5 - C κ * X 1 - C c) * (X 6 - C κ * X 2 - C c)) ∣ P := by
  have hQ1_H6 : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (C κ * X 2 + C c)) Q₁ = 0 := by
    rw [← hQ1_S]
    exact aeval_eq_of_degreeOf_eq_zero hQ1_d5 (fun j hj => by fin_cases j <;> simp [update] at hj ⊢)
  have hQ2_H5 : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 5 (C κ * X 1 + C c)) Q₂ = 0 := by
    rw [← hQ2_S]
    exact aeval_eq_of_degreeOf_eq_zero hQ2_d6 (fun j hj => by fin_cases j <;> simp [update] at hj ⊢)
  obtain ⟨h1, _, _⟩ := dvd_affine_pair_of_vanish (i := 2) (j := 6) (by decide) hκ (hQ1_ma 2) (hQ1_ma 6) hQ1_H6
  obtain ⟨h2, _, _⟩ := dvd_affine_pair_of_vanish (i := 1) (j := 5) (by decide) hκ (hQ2_ma 1) (hQ2_ma 5) hQ2_H5
  refine ⟨pderiv 6 Q₁ + pderiv 5 Q₂, ?_⟩
  conv_lhs => rw [hP_eq, h1, h2]
  ring

/-- If `X 5 - C κ * X 1 - C c` divides both `pivot7Free R` and `const7Free R`, then `GoodRule R → False`. -/
private theorem false_of_u5_dvd_A_B {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {κ c : K} (hA : (X 5 - C κ * X 1 - C c) ∣ pivot7Free R)
    (hB : (X 5 - C κ * X 1 - C c) ∣ const7Free R) : False := by
  obtain ⟨qA, hqA⟩ := hA
  obtain ⟨qB, hqB⟩ := hB
  have hfac : R = (X 5 - C κ * X 1 - C c) * (X 7 * rename Fin.castSucc qA + rename Fin.castSucc qB) := by
    have h1 := eq_X7_mul_pivot7Free_add_const7Free hGood.1
    rw [hqA, hqB, map_mul, map_mul] at h1
    simp only [map_sub, map_mul, rename_X, rename_C] at h1
    have h1' : (Fin.castSucc (1 : Fin 7) : Fin 8) = 1 := rfl
    have h5' : (Fin.castSucc (5 : Fin 7) : Fin 8) = 5 := rfl
    rw [h1', h5'] at h1; linear_combination h1
  rcases hGood.2.1.isUnit_or_isUnit hfac with hu1 | hu2
  · obtain ⟨v, hv⟩ := hu1.exists_right_inv
    have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
    have hd := degreeOf_mul_eq (n := (5 : Fin 8)) hu1.ne_zero hv0
    rw [hv, degreeOf_one] at hd
    have hc5 : (X 5 - C κ * X 1 - C c : MvPolynomial (Fin 8) K).coeff (Finsupp.single 5 1) = 1 := by
      simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ]
    have hle := le_degreeOf_of_mem_support (5 : Fin 8) (mem_support_iff.mpr (by rw [hc5]; exact one_ne_zero))
    simp at hle; omega
  · obtain ⟨v, hv⟩ := hu2.exists_right_inv
    have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
    have hd := degreeOf_mul_eq (n := (7 : Fin 8)) hu2.ne_zero hv0
    rw [hv, degreeOf_one] at hd
    have h7_0 : (X 7 * rename Fin.castSucc qA + rename Fin.castSucc qB).degreeOf 7 = 0 := by omega
    have hR7 : R.degreeOf 7 = 0 := by
      rw [hfac]; apply Nat.eq_zero_of_le_zero
      refine (degreeOf_mul_le _ _ _).trans ?_; rw [h7_0, add_zero]
      refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)) ?_)
      · rw [degreeOf_X]; simp
      · refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_C, degreeOf_X]; simp
      · rw [degreeOf_C]
    have := degreeOf_R_eq_one_of_goodRule hGood 7; omega

/-- If `const7Free R + (C κ * X 4 + C c) * pivot7Free R = 0`, then `GoodRule R → False`. -/
private theorem false_of_W_eq_zero {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) {κ c : K}
    (hW : const7Free R + (C κ * X 4 + C c) * pivot7Free R = 0) : False := by
  have hB : const7Free R = -(C κ * X 4 + C c) * pivot7Free R := by linear_combination hW
  have hfac : R = (X 7 - C κ * X 4 - C c) * rename Fin.castSucc (pivot7Free R) := by
    have h1 := eq_X7_mul_pivot7Free_add_const7Free hGood.1
    rw [hB, map_mul, map_neg, map_add, map_mul, rename_X, rename_C, rename_C] at h1
    have h4' : (Fin.castSucc (4 : Fin 7) : Fin 8) = 4 := rfl
    rw [h4'] at h1; linear_combination h1
  rcases hGood.2.1.isUnit_or_isUnit hfac with hu1 | hu2
  · obtain ⟨v, hv⟩ := hu1.exists_right_inv
    have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
    have hd := degreeOf_mul_eq (n := (7 : Fin 8)) hu1.ne_zero hv0
    rw [hv, degreeOf_one] at hd
    have hc7 : (X 7 - C κ * X 4 - C c : MvPolynomial (Fin 8) K).coeff (Finsupp.single 7 1) = 1 := by
      simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ]
    have hle := le_degreeOf_of_mem_support (7 : Fin 8) (mem_support_iff.mpr (by rw [hc7]; exact one_ne_zero))
    simp at hle; omega
  · obtain ⟨v, hv⟩ := hu2.exists_right_inv
    have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
    have hd := degreeOf_mul_eq (n := (0 : Fin 8)) hu2.ne_zero hv0
    rw [hv, degreeOf_one] at hd
    have h0_0 : (rename Fin.castSucc (pivot7Free R)).degreeOf 0 = 0 := by omega
    have hR0 : R.degreeOf 0 = 0 := by
      rw [hfac]; apply Nat.eq_zero_of_le_zero
      refine (degreeOf_mul_le _ _ _).trans ?_; rw [h0_0, add_zero]
      refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)) ?_)
      · rw [degreeOf_X]; simp
      · refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_C, degreeOf_X]; simp
      · rw [degreeOf_C]
    have := degreeOf_R_eq_one_of_goodRule hGood 0; omega

/-- If `W : MvPolynomial (Fin 7) K` is multiaffine in `(X 1, X 2, X 3)` with `W|_{Π₁} = 0` and
`(pderiv 1 W)|_{Π₁} = 0`, then `W = (X 2 - X 3) * L` with `L` free of `X 2, X 3` and inheriting
degree bounds in `X 1, X 5, X 6`. -/
private theorem vanish_Pi1_pderiv1_decomp {W : MvPolynomial (Fin 7) K}
    (h1 : W.degreeOf 1 ≤ 1) (h2 : W.degreeOf 2 ≤ 1) (h3 : W.degreeOf 3 ≤ 1)
    (h5 : W.degreeOf 5 ≤ 1) (h6 : W.degreeOf 6 ≤ 1)
    (hW : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) W = 0)
    (hW1 : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 1 W) = 0) :
    ∃ L : MvPolynomial (Fin 7) K,
      W = (X 2 - X 3) * L ∧
      L.degreeOf 2 = 0 ∧ L.degreeOf 3 = 0 ∧ L.degreeOf 1 ≤ 1 ∧ L.degreeOf 5 ≤ 1 ∧ L.degreeOf 6 ≤ 1 := by
  let ev1 : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 7) K := aeval (update X 1 0)
  let ev2 : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 7) K := aeval (update X 2 0)
  let ev3 : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 7) K := aeval (update X 3 0)
  have hdec1 := affine_decomp_var (1 : Fin 7) h1
  set A1 := pderiv (1 : Fin 7) W; set B1 := ev1 W
  have hA1_2 := affine_decomp_var (2 : Fin 7) ((degreeOf_pderiv_le 1 2 W).trans h2)
  have hB1_2 := affine_decomp_var (2 : Fin 7) ((degreeOf_aeval_update_zero_le 1 2 W).trans h2)
  set w12f := pderiv (2 : Fin 7) A1; set w1f := ev2 A1
  set w2f := pderiv (2 : Fin 7) B1; set w0f := ev2 B1
  have hw12_3 := affine_decomp_var (3 : Fin 7) ((degreeOf_pderiv_le 2 3 A1).trans ((degreeOf_pderiv_le 1 3 W).trans h3))
  have hw1_3 := affine_decomp_var (3 : Fin 7) ((degreeOf_aeval_update_zero_le 2 3 A1).trans ((degreeOf_pderiv_le 1 3 W).trans h3))
  have hw2_3 := affine_decomp_var (3 : Fin 7) ((degreeOf_pderiv_le 2 3 B1).trans ((degreeOf_aeval_update_zero_le 1 3 W).trans h3))
  have hw0_3 := affine_decomp_var (3 : Fin 7) ((degreeOf_aeval_update_zero_le 2 3 B1).trans ((degreeOf_aeval_update_zero_le 1 3 W).trans h3))
  set w123 := pderiv (3 : Fin 7) w12f; set w12 := ev3 w12f
  set w13 := pderiv (3 : Fin 7) w1f; set w1 := ev3 w1f
  set w23 := pderiv (3 : Fin 7) w2f; set w2 := ev3 w2f
  set w3 := pderiv (3 : Fin 7) w0f; set w0 := ev3 w0f
  have hW_exp : W = w0 + X 1 * w1 + X 2 * w2 + X 3 * w3 +
      X 1 * X 2 * w12 + X 1 * X 3 * w13 + X 2 * X 3 * w23 + X 1 * X 2 * X 3 * w123 := by
    have e1 := hdec1.1; have e2 := hA1_2.1; have e3 := hB1_2.1
    have e4 := hw12_3.1; have e5 := hw1_3.1; have e6 := hw2_3.1; have e7 := hw0_3.1
    change W = X 1 * A1 + B1 at e1; change A1 = X 2 * w12f + w1f at e2; change B1 = X 2 * w2f + w0f at e3
    change w12f = X 3 * w123 + w12 at e4; change w1f = X 3 * w13 + w1 at e5
    change w2f = X 3 * w23 + w2 at e6; change w0f = X 3 * w3 + w0 at e7
    rw [e1, e2, e3, e4, e5, e6, e7]; ring
  have hA1_exp : pderiv (1 : Fin 7) W = w1 + X 2 * w12 + X 3 * w13 + X 2 * X 3 * w123 := by
    have e2 := hA1_2.1; have e4 := hw12_3.1; have e5 := hw1_3.1
    change A1 = X 2 * w12f + w1f at e2
    change w12f = X 3 * w123 + w12 at e4; change w1f = X 3 * w13 + w1 at e5
    change A1 = _; rw [e2, e4, e5]; ring
  have hfree : ∀ (P : MvPolynomial (Fin 7) K),
      P = w0 ∨ P = w1 ∨ P = w2 ∨ P = w3 ∨ P = w12 ∨ P = w13 ∨ P = w23 ∨ P = w123 →
      P.degreeOf 1 = 0 ∧ P.degreeOf 2 = 0 ∧ P.degreeOf 3 = 0 ∧ P.degreeOf 5 ≤ 1 ∧ P.degreeOf 6 ≤ 1 := by
    intro P hP
    have hd1 : ∀ (a : MvPolynomial (Fin 7) K), a.degreeOf 1 = 0 →
        (pderiv 2 a).degreeOf 1 = 0 ∧ (ev2 a).degreeOf 1 = 0 ∧
        (pderiv 3 a).degreeOf 1 = 0 ∧ (ev3 a).degreeOf 1 = 0 := fun a ha =>
      ⟨Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 2 1 a).trans ha.le),
       Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le 2 1 a).trans ha.le),
       Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 3 1 a).trans ha.le),
       Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le 3 1 a).trans ha.le)⟩
    have hd2 : ∀ (a : MvPolynomial (Fin 7) K), a.degreeOf 2 = 0 →
        (pderiv 3 a).degreeOf 2 = 0 ∧ (ev3 a).degreeOf 2 = 0 := fun a ha =>
      ⟨Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 3 2 a).trans ha.le),
       Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le 3 2 a).trans ha.le)⟩
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(hd1 _ (hd1 _ hdec1.2.2).2.1).2.2.2, (hd2 _ hB1_2.2.2).2, hw0_3.2.2,
        (degreeOf_aeval_update_zero_le 3 5 _).trans ((degreeOf_aeval_update_zero_le 2 5 _).trans ((degreeOf_aeval_update_zero_le 1 5 _).trans h5)),
        (degreeOf_aeval_update_zero_le 3 6 _).trans ((degreeOf_aeval_update_zero_le 2 6 _).trans ((degreeOf_aeval_update_zero_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hdec1.2.1).2.1).2.2.2, (hd2 _ hA1_2.2.2).2, hw1_3.2.2,
        (degreeOf_aeval_update_zero_le 3 5 _).trans ((degreeOf_aeval_update_zero_le 2 5 _).trans ((degreeOf_pderiv_le 1 5 _).trans h5)),
        (degreeOf_aeval_update_zero_le 3 6 _).trans ((degreeOf_aeval_update_zero_le 2 6 _).trans ((degreeOf_pderiv_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hdec1.2.2).1).2.2.2, (hd2 _ hB1_2.2.1).2, hw2_3.2.2,
        (degreeOf_aeval_update_zero_le 3 5 _).trans ((degreeOf_pderiv_le 2 5 _).trans ((degreeOf_aeval_update_zero_le 1 5 _).trans h5)),
        (degreeOf_aeval_update_zero_le 3 6 _).trans ((degreeOf_pderiv_le 2 6 _).trans ((degreeOf_aeval_update_zero_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hdec1.2.2).2.1).2.2.1, (hd2 _ hB1_2.2.2).1, hw0_3.2.1,
        (degreeOf_pderiv_le 3 5 _).trans ((degreeOf_aeval_update_zero_le 2 5 _).trans ((degreeOf_aeval_update_zero_le 1 5 _).trans h5)),
        (degreeOf_pderiv_le 3 6 _).trans ((degreeOf_aeval_update_zero_le 2 6 _).trans ((degreeOf_aeval_update_zero_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hdec1.2.1).1).2.2.2, (hd2 _ hA1_2.2.1).2, hw12_3.2.2,
        (degreeOf_aeval_update_zero_le 3 5 _).trans ((degreeOf_pderiv_le 2 5 _).trans ((degreeOf_pderiv_le 1 5 _).trans h5)),
        (degreeOf_aeval_update_zero_le 3 6 _).trans ((degreeOf_pderiv_le 2 6 _).trans ((degreeOf_pderiv_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hdec1.2.1).2.1).2.2.1, (hd2 _ hA1_2.2.2).1, hw1_3.2.1,
        (degreeOf_pderiv_le 3 5 _).trans ((degreeOf_aeval_update_zero_le 2 5 _).trans ((degreeOf_pderiv_le 1 5 _).trans h5)),
        (degreeOf_pderiv_le 3 6 _).trans ((degreeOf_aeval_update_zero_le 2 6 _).trans ((degreeOf_pderiv_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hdec1.2.2).1).2.2.1, (hd2 _ hB1_2.2.1).1, hw2_3.2.1,
        (degreeOf_pderiv_le 3 5 _).trans ((degreeOf_pderiv_le 2 5 _).trans ((degreeOf_aeval_update_zero_le 1 5 _).trans h5)),
        (degreeOf_pderiv_le 3 6 _).trans ((degreeOf_pderiv_le 2 6 _).trans ((degreeOf_aeval_update_zero_le 1 6 _).trans h6))⟩
    · exact ⟨(hd1 _ (hd1 _ hdec1.2.1).1).2.2.1, (hd2 _ hA1_2.2.1).1, hw12_3.2.1,
        (degreeOf_pderiv_le 3 5 _).trans ((degreeOf_pderiv_le 2 5 _).trans ((degreeOf_pderiv_le 1 5 _).trans h5)),
        (degreeOf_pderiv_le 3 6 _).trans ((degreeOf_pderiv_le 2 6 _).trans ((degreeOf_pderiv_le 1 6 _).trans h6))⟩
  let diagMap : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 1, X 4, X 5, X 6]
  have hfix : ∀ P : MvPolynomial (Fin 7) K,
      P.degreeOf 1 = 0 → P.degreeOf 2 = 0 → P.degreeOf 3 = 0 → aeval diagMap P = P := fun P h1P h2P h3P => by
    conv_rhs => rw [← aeval_X_left_apply P]
    refine aeval_eq_of_vars_subset_oe fun i hi => ?_
    fin_cases i
    · rfl
    · exact absurd h1P hi
    · exact absurd h2P hi
    · exact absurd h3P hi
    · rfl
    · rfl
    · rfl
  have hpolyW : w0 + X 1 * (w1 + w2 + w3) + X 1 ^ 2 * (w12 + w13 + w23) + X 1 ^ 3 * w123 = 0 := by
    have h := hW; change aeval diagMap W = 0 at h; rw [hW_exp] at h
    simp only [map_add, map_mul, aeval_X,
      hfix w0 (hfree _ (Or.inl rfl)).1 (hfree _ (Or.inl rfl)).2.1 (hfree _ (Or.inl rfl)).2.2.1,
      hfix w1 (hfree _ (Or.inr (Or.inl rfl))).1 (hfree _ (Or.inr (Or.inl rfl))).2.1 (hfree _ (Or.inr (Or.inl rfl))).2.2.1,
      hfix w2 (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).1 (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).2.1 (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.1,
      hfix w3 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.1,
      hfix w12 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.1,
      hfix w13 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).2.2.1,
      hfix w23 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).2.2.1,
      hfix w123 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).2.2.1] at h
    simp only [diagMap, Matrix.cons_val] at h
    linear_combination h
  have hpolyW1 : w1 + X 1 * (w12 + w13) + X 1 ^ 2 * w123 + X 1 ^ 3 * 0 = 0 := by
    have h := hW1; change aeval diagMap (pderiv 1 W) = 0 at h; rw [hA1_exp] at h
    simp only [map_add, map_mul, aeval_X,
      hfix w1 (hfree _ (Or.inr (Or.inl rfl))).1 (hfree _ (Or.inr (Or.inl rfl))).2.1 (hfree _ (Or.inr (Or.inl rfl))).2.2.1,
      hfix w12 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.1,
      hfix w13 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).2.2.1,
      hfix w123 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).2.1 (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).2.2.1] at h
    simp only [diagMap, Matrix.cons_val] at h
    linear_combination h
  have hd_add : ∀ a b : MvPolynomial (Fin 7) K, a.degreeOf 1 = 0 → b.degreeOf 1 = 0 → (a + b).degreeOf 1 = 0 :=
    fun a b ha hb => Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
  obtain ⟨hw0, hw_lin, hw_quad, hw123⟩ := poly_deg3_eq_zero_of_free (1 : Fin 7)
    (hfree _ (Or.inl rfl)).1
    (hd_add _ _ (hd_add _ _ (hfree _ (Or.inr (Or.inl rfl))).1 (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).1)
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1)
    (hd_add _ _ (hd_add _ _ (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).1)
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).1)
    (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).1
    hpolyW
  obtain ⟨hw1, hw12_13, _, _⟩ := poly_deg3_eq_zero_of_free (1 : Fin 7)
    (hfree _ (Or.inr (Or.inl rfl))).1
    (hd_add _ _ (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1
      (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).1)
    (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))).1
    (by simp)
    hpolyW1
  have hw3_eq : w3 = -w2 := by linear_combination hw_lin - hw1
  have hw13_eq : w13 = -w12 := by linear_combination hw12_13
  have hw23_eq : w23 = 0 := by linear_combination hw_quad - hw12_13
  refine ⟨w2 + X 1 * w12, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW_exp, hw0, hw1, hw3_eq, hw13_eq, hw23_eq, hw123]; ring
  · exact Nat.eq_zero_of_le_zero <| (degreeOf_add_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).2.1.le
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp [(hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.1])))
  · exact Nat.eq_zero_of_le_zero <| (degreeOf_add_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.1.le
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp [(hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.1])))
  · exact (degreeOf_add_le _ _ _).trans (max_le
      (by rw [(hfree _ (Or.inr (Or.inr (Or.inl rfl)))).1]; omega)
      ((degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X, (hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).1])))
  · exact (degreeOf_add_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.1
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp [(hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.2.1])))
  · exact (degreeOf_add_le _ _ _).trans (max_le
      (hfree _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.2
      ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp [(hfree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2.2.2.2])))

end CoreHelpers

/-! ## Section 2: Theorem 120.1 (`false_of_goodRule_affine_f_eq_X4_on_Pi1`) -/

section Theorem1201

variable {K : Type*} [Field K] [CharZero K]

private theorem dual_eval_hom_snd_linear {m : ℕ} {F : Type*} [Field F] [Algebra K F]
    (p v : Fin m → F) (P : MvPolynomial (Fin m) K) :
    let φ : MvPolynomial (Fin m) K →+* DualNumber F :=
      MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F))
        (fun i => TrivSqZeroExt.inl (p i) + TrivSqZeroExt.inr (v i))
    (φ P).fst = aeval p P ∧
    (φ P).snd = ∑ i : Fin m, aeval p (pderiv i P) * v i := by
  intro φ
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨by simp [φ], by simp [φ]⟩
  | add f g hf hg =>
    exact ⟨by simp [map_add, hf.1, hg.1],
      by simp only [map_add, TrivSqZeroExt.snd_add, hf.2, hg.2, add_mul, Finset.sum_add_distrib]⟩
  | mul_X f k hf =>
    constructor
    · rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, hf.1]
      simp [φ]
    · simp only [φ, map_mul, eval₂Hom_X', TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, op_smul_eq_mul,
        hf.1, hf.2, Derivation.leibniz, pderiv_X, map_add, aeval_X]
      have hsum : ∑ i : Fin m, (aeval p f * aeval p ((Pi.single i 1 : Fin m → MvPolynomial (Fin m) K) k) +
          p k * aeval p (pderiv i f)) * v i =
        aeval p f * v k + p k * ∑ i : Fin m, aeval p (pderiv i f) * v i := by
        rw [Finset.sum_congr rfl fun i _ => add_mul _ _ _, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single k]
          · simp [Pi.single_eq_same]
          · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]; ring

private theorem emb_aeval_eq {m n : ℕ} {F : Type*} [Field F] [Algebra K F]
    (emb : MvPolynomial (Fin n) K →+* F) (hC : ∀ a : K, emb (C a) = algebraMap K F a)
    (u : Fin m → MvPolynomial (Fin n) K) (P : MvPolynomial (Fin m) K) :
    aeval (fun i => emb (u i)) P = emb (aeval u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hC, MvPolynomial.algebraMap_eq]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf => simp [map_mul, hf]

set_option maxHeartbeats 600000 in
/-- Dual-number lift of `cross_identity_away_all` around `F' = {x₁ = x₂ = x₃ = x₄ = s}` in direction `ξ`. -/
private theorem lift_cross_dual_Fprime
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) {κ c : K}
    (hW_Pi1 : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (const7Free R + (C κ * X 4 + C c) * pivot7Free R) = 0)
    (hA_Pi1 : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R) ≠ 0)
    (ξ : Fin 4 → K) (l m : Fin 4) (hl1 : l ≠ 1) (hm1 : m ≠ 1) :
    let F := FractionRing (MvPolynomial (Fin 8) K)
    let emb : MvPolynomial (Fin 8) K →+* F := algebraMap (MvPolynomial (Fin 8) K) F
    let A := pivot7Free R
    let B := const7Free R
    let W := B + (C κ * X 4 + C c) * A
    let Y : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K := fun t => C κ * t + C c
    let πvec : Fin 4 → Fin 7 → MvPolynomial (Fin 8) K :=
      ![![X 0, X 1, X 1, X 1, X 2, X 3, X 5],
        ![X 0, X 1, X 1, X 1, X 2, X 4, X 6],
        ![X 0, X 1, X 1, X 1, X 3, X 4, X 7],
        ![X 0, X 1, X 1, X 1, X 5, X 6, X 7]]
    let p1 : Fin 7 → MvPolynomial (Fin 8) K := ![X 1, X 2, X 3, X 4, Y (X 2), Y (X 2), Y (X 3)]
    let p3 : Fin 7 → MvPolynomial (Fin 8) K := ![X 1, X 3, X 5, X 7, Y (X 2), Y (X 3), Y (X 5)]
    let p4 : Fin 7 → MvPolynomial (Fin 8) K := ![X 1, X 4, X 6, X 7, Y (X 2), Y (X 3), Y (X 5)]
    let θ : Fin 4 → F := fun ℓ =>
      -(∑ j : Fin 7, emb (aeval (πvec ℓ) (pderiv j W)) *
          algebraMap K F (match lowerFaceMap ℓ j with
            | 1 => ξ 0 | 2 => ξ 1 | 3 => ξ 2 | 4 => ξ 3 | _ => 0)) /
        emb (aeval (πvec ℓ) A)
    let upD : Fin 4 → Fin 7 → DualNumber F :=
      ![![TrivSqZeroExt.inl (emb (p1 0)) + TrivSqZeroExt.inr (algebraMap K F (ξ 0)),
          TrivSqZeroExt.inl (emb (p1 1)), TrivSqZeroExt.inl (emb (p1 2)), TrivSqZeroExt.inl (emb (p1 3)),
          TrivSqZeroExt.inl (emb (p1 4)) + TrivSqZeroExt.inr (θ 0),
          TrivSqZeroExt.inl (emb (p1 5)) + TrivSqZeroExt.inr (θ 1),
          TrivSqZeroExt.inl (emb (p1 6)) + TrivSqZeroExt.inr (θ 2)],
        ![0, 0, 0, 0, 0, 0, 0],
        ![TrivSqZeroExt.inl (emb (p3 0)) + TrivSqZeroExt.inr (algebraMap K F (ξ 2)),
          TrivSqZeroExt.inl (emb (p3 1)), TrivSqZeroExt.inl (emb (p3 2)), TrivSqZeroExt.inl (emb (p3 3)),
          TrivSqZeroExt.inl (emb (p3 4)) + TrivSqZeroExt.inr (θ 0),
          TrivSqZeroExt.inl (emb (p3 5)) + TrivSqZeroExt.inr (θ 2),
          TrivSqZeroExt.inl (emb (p3 6)) + TrivSqZeroExt.inr (θ 3)],
        ![TrivSqZeroExt.inl (emb (p4 0)) + TrivSqZeroExt.inr (algebraMap K F (ξ 3)),
          TrivSqZeroExt.inl (emb (p4 1)), TrivSqZeroExt.inl (emb (p4 2)), TrivSqZeroExt.inl (emb (p4 3)),
          TrivSqZeroExt.inl (emb (p4 4)) + TrivSqZeroExt.inr (θ 1),
          TrivSqZeroExt.inl (emb (p4 5)) + TrivSqZeroExt.inr (θ 2),
          TrivSqZeroExt.inl (emb (p4 6)) + TrivSqZeroExt.inr (θ 3)]]
    let ev7 : Fin 4 → MvPolynomial (Fin 7) K →+* DualNumber F := fun k =>
      MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F)) (upD k)
    ev7 l A * ev7 m B = ev7 m A * ev7 l B := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro F emb A B W Y πvec p1 p3 p4 θ upD ev7
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (MvPolynomial (Fin 8) K) F
  have hemb_C : ∀ a : K, emb (C a) = algebraMap K F a := fun a => rfl
  let Fmap : Fin 11 → MvPolynomial (Fin 8) K :=
    ![X 0, X 1, X 1, X 1, X 1, X 2, X 3, X 4, X 5, X 6, X 7]
  have hF_lower : ∀ ℓ : Fin 4, Fmap ∘ lowerFaceMap ℓ = πvec ℓ := fun ℓ => by
    fin_cases ℓ <;> (funext i; fin_cases i <;> rfl)
  have hπ_van : ∀ (ℓ : Fin 4) (P : MvPolynomial (Fin 7) K),
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) P = 0 →
      aeval (πvec ℓ) P = 0 := by
    intro ℓ P hP
    have hcomp : (fun i : Fin 7 => aeval (πvec ℓ) ((![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) = πvec ℓ := by
      funext i; fin_cases ℓ <;> fin_cases i <;> simp [πvec]
    have h1 := congrArg (aeval (πvec ℓ)) hP
    rwa [map_zero, aeval_comp_aeval, hcomp] at h1
  have hπ_ne : ∀ (ℓ : Fin 4) (P : MvPolynomial (Fin 7) K),
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) P ≠ 0 →
      aeval (πvec ℓ) P ≠ 0 := by
    intro ℓ P hP hz; apply hP
    let back : Fin 4 → Fin 8 → MvPolynomial (Fin 7) K :=
      ![![X 0, X 1, X 4, X 5, 0, X 6, 0, 0],
        ![X 0, X 1, X 4, 0, X 5, 0, X 6, 0],
        ![X 0, X 1, 0, X 4, X 5, 0, 0, X 6],
        ![X 0, X 1, 0, 0, 0, X 4, X 5, X 6]]
    have hcomp : (fun i : Fin 7 => aeval (back ℓ) (πvec ℓ i)) = ![X 0, X 1, X 1, X 1, X 4, X 5, X 6] := by
      funext i; fin_cases ℓ <;> fin_cases i <;> simp [back, πvec]
    have h1 := congrArg (aeval (back ℓ)) hz
    rwa [map_zero, aeval_comp_aeval, hcomp] at h1
  have hAπ_ne : ∀ ℓ : Fin 4, aeval (πvec ℓ) A ≠ 0 := fun ℓ => hπ_ne ℓ A hA_Pi1
  have hWπ_0 : ∀ ℓ : Fin 4, aeval (πvec ℓ) W = 0 := fun ℓ => hπ_van ℓ W hW_Pi1
  have hlowDen_F : aeval Fmap (lowDen R) ≠ 0 := by
    simp only [lowDen, map_mul, lowerA_eq_rename hGood.1, aeval_rename, hF_lower]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hAπ_ne 0) (hAπ_ne 1)) (hAπ_ne 2)) (hAπ_ne 3)
  have hq0 : lowDen R ≠ 0 := fun h0 => hlowDen_F (by rw [h0, map_zero])
  let z : Fin 11 → DualNumber F := fun i =>
    TrivSqZeroExt.inl (emb (Fmap i)) +
    TrivSqZeroExt.inr (algebraMap K F (match i with
      | 1 => ξ 0 | 2 => ξ 1 | 3 => ξ 2 | 4 => ξ 3 | _ => 0))
  let ev11 : MvPolynomial (Fin 11) K →+* DualNumber F :=
    MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F)) z
  have hev11_fst : ∀ P : MvPolynomial (Fin 11) K, (ev11 P).fst = emb (aeval Fmap P) := fun P => by
    have h := (dual_eval_hom_snd_linear (fun i => emb (Fmap i))
      (fun i => algebraMap K F (match i with | 1 => ξ 0 | 2 => ξ 1 | 3 => ξ 2 | 4 => ξ 3 | _ => 0)) P).1
    rwa [emb_aeval_eq emb hemb_C Fmap P] at h
  have hlowDen_unit : IsUnit (ev11 (lowDen R)) :=
    isUnit_dualNumber_of_fst_ne_zero (by rw [hev11_fst]; exact fun h0 => hlowDen_F (hemb_inj (by rwa [map_zero])))
  let liftHom : Localization.Away (lowDen R) →+* DualNumber F :=
    IsLocalization.Away.lift (lowDen R) hlowDen_unit
  have hcr := congrArg liftHom (cross_identity_away_all hGood.1 hGood.2.2.2 hq0 l m)
  rw [map_mul, map_mul] at hcr
  let slot4 : Fin 4 → MvPolynomial (Fin 8) K := ![X 2, X 2, X 3, X 5]
  have hsolve_eq : ∀ ℓ : Fin 4,
      ev11 (lowerA (evalP R) ℓ) * (TrivSqZeroExt.inl (emb (Y (slot4 ℓ))) + TrivSqZeroExt.inr (θ ℓ)) =
        -ev11 (lowerB (evalP R) ℓ) := by
    intro ℓ
    have hA_eq : ev11 (lowerA (evalP R) ℓ) =
        MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F)) (z ∘ lowerFaceMap ℓ) A := by
      rw [lowerA_eq_rename hGood.1 ℓ, eval₂Hom_rename]
    have hB_eq : ev11 (lowerB (evalP R) ℓ) =
        MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F)) (z ∘ lowerFaceMap ℓ) B := by
      rw [lowerB_eq_rename hGood.1 ℓ, eval₂Hom_rename]
    have hW_eq : MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F))
          (z ∘ lowerFaceMap ℓ) W =
        ev11 (lowerB (evalP R) ℓ) +
          TrivSqZeroExt.inl (emb (Y (slot4 ℓ))) * ev11 (lowerA (evalP R) ℓ) := by
      simp only [W, map_add, map_mul, eval₂Hom_C, eval₂Hom_X', hA_eq, hB_eq]
      have hz4 : (z ∘ lowerFaceMap ℓ) 4 = TrivSqZeroExt.inl (emb (slot4 ℓ)) := by
        fin_cases ℓ <;> simp [z, lowerFaceMap, Fmap, slot4]
      rw [hz4]
      have hY_inl : (TrivSqZeroExt.inlHom F F (algebraMap K F κ) * TrivSqZeroExt.inl (emb (slot4 ℓ)) +
          TrivSqZeroExt.inlHom F F (algebraMap K F c) : DualNumber F) =
          TrivSqZeroExt.inl (emb (Y (slot4 ℓ))) := by
        ext
        · simp [Y, hemb_C]
        · simp
      rw [show ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F)) κ * TrivSqZeroExt.inl (emb (slot4 ℓ)) +
          ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F)) c = TrivSqZeroExt.inl (emb (Y (slot4 ℓ))) from hY_inl]
    have hcomp_z : z ∘ lowerFaceMap ℓ = fun j =>
        TrivSqZeroExt.inl (emb (πvec ℓ j)) +
        TrivSqZeroExt.inr (algebraMap K F (match lowerFaceMap ℓ j with
          | 1 => ξ 0 | 2 => ξ 1 | 3 => ξ 2 | 4 => ξ 3 | _ => 0)) := by
      funext j; simp only [Function.comp_apply, z]; rw [← Function.comp_apply (f := Fmap), hF_lower ℓ]
    rw [hcomp_z] at hA_eq hW_eq
    have hlinW := dual_eval_hom_snd_linear (fun j => emb (πvec ℓ j))
      (fun j => algebraMap K F (match lowerFaceMap ℓ j with | 1 => ξ 0 | 2 => ξ 1 | 3 => ξ 2 | 4 => ξ 3 | _ => 0)) W
    have hlinA := dual_eval_hom_snd_linear (fun j => emb (πvec ℓ j))
      (fun j => algebraMap K F (match lowerFaceMap ℓ j with | 1 => ξ 0 | 2 => ξ 1 | 3 => ξ 2 | 4 => ξ 3 | _ => 0)) A
    have hW_fst : (ev11 (lowerB (evalP R) ℓ) +
        TrivSqZeroExt.inl (emb (Y (slot4 ℓ))) * ev11 (lowerA (evalP R) ℓ)).fst = 0 := by
      rw [← hW_eq, hlinW.1, emb_aeval_eq emb hemb_C, hWπ_0 ℓ, map_zero]
    have hW_snd : (ev11 (lowerB (evalP R) ℓ) +
        TrivSqZeroExt.inl (emb (Y (slot4 ℓ))) * ev11 (lowerA (evalP R) ℓ)).snd =
        ∑ j : Fin 7, emb (aeval (πvec ℓ) (pderiv j W)) *
          algebraMap K F (match lowerFaceMap ℓ j with
            | 1 => ξ 0 | 2 => ξ 1 | 3 => ξ 2 | 4 => ξ 3 | _ => 0) := by
      rw [← hW_eq, hlinW.2]
      refine Finset.sum_congr rfl fun j _ => by rw [emb_aeval_eq emb hemb_C]
    have hA_fst : (ev11 (lowerA (evalP R) ℓ)).fst = emb (aeval (πvec ℓ) A) := by
      rw [hA_eq, hlinA.1, emb_aeval_eq emb hemb_C]
    have hA_ne_F : emb (aeval (πvec ℓ) A) ≠ 0 := fun h0 => hAπ_ne ℓ (hemb_inj (by rwa [map_zero]))
    ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_neg]
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl] at hW_fst
      linear_combination hW_fst
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_neg, smul_eq_mul, op_smul_eq_mul, hA_fst]
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, smul_eq_mul, op_smul_eq_mul, zero_mul, add_zero] at hW_snd
      dsimp only [θ]
      rw [mul_div_cancel₀ _ hA_ne_F]
      linear_combination hW_snd
  have hcomp_k : ∀ k : Fin 4, k ≠ 1 →
      liftHom.comp (ratLocMapHom (upNum R k) (dvd_refl (lowDen R))) = ev7 k := by
    intro k hk1
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ratLocMapHom, ratLocHom_C, ev7, eval₂Hom_C, liftHom,
        IsLocalization.Away.lift_eq, ev11]
    · intro i
      simp only [RingHom.comp_apply, ev7, eval₂Hom_X']
      have hmul := congrArg liftHom (ratLocHom_X_mul_q (upNum R k) (dvd_refl (lowDen R))
        (Localization.Away (lowDen R)) i)
      rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hmul
      apply hlowDen_unit.mul_right_cancel
      rw [ratLocMapHom, hmul]
      have hev_eq : ∀ (x : MvPolynomial (Fin 11) K) (d : DualNumber F),
          ev11 x = d → ev11 (lowDen R * x) = d * ev11 (lowDen R) := fun x d hx => by
        rw [map_mul, hx, mul_comm]
      have hs0 := hsolve_eq 0; have hs1 := hsolve_eq 1; have hs2 := hsolve_eq 2; have hs3 := hsolve_eq 3
      simp only [slot4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs0 hs1 hs2 hs3
      fin_cases k
      · fin_cases i
        · change ev11 (lowDen R * X 1) = _ * ev11 (lowDen R)
          exact hev_eq (X 1) _ (by ext <;> simp [ev11, z, Fmap, p1, upD, Algebra.algebraMap_eq_smul_one])
        · change ev11 (lowDen R * X 5) = _ * ev11 (lowDen R)
          exact hev_eq (X 5) _ (by simp [ev11, z, Fmap, p1, upD])
        · change ev11 (lowDen R * X 6) = _ * ev11 (lowDen R)
          exact hev_eq (X 6) _ (by simp [ev11, z, Fmap, p1, upD])
        · change ev11 (lowDen R * X 7) = _ * ev11 (lowDen R)
          exact hev_eq (X 7) _ (by simp [ev11, z, Fmap, p1, upD])
        · change ev11 (-(lowerB (evalP R) 0) * (lowerA (evalP R) 1 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
            (TrivSqZeroExt.inl (emb (Y (X 2))) + TrivSqZeroExt.inr (θ 0)) * ev11 (lowDen R)
          simp only [lowDen, map_mul, map_neg]
          linear_combination -ev11 (lowerA (evalP R) 1) * ev11 (lowerA (evalP R) 2) *
            ev11 (lowerA (evalP R) 3) * hs0
        · change ev11 (-(lowerB (evalP R) 1) * (lowerA (evalP R) 0 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
            (TrivSqZeroExt.inl (emb (Y (X 2))) + TrivSqZeroExt.inr (θ 1)) * ev11 (lowDen R)
          simp only [lowDen, map_mul, map_neg]
          linear_combination -ev11 (lowerA (evalP R) 0) * ev11 (lowerA (evalP R) 2) *
            ev11 (lowerA (evalP R) 3) * hs1
        · change ev11 (-(lowerB (evalP R) 2) * (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 3)) =
            (TrivSqZeroExt.inl (emb (Y (X 3))) + TrivSqZeroExt.inr (θ 2)) * ev11 (lowDen R)
          simp only [lowDen, map_mul, map_neg]
          linear_combination -ev11 (lowerA (evalP R) 0) * ev11 (lowerA (evalP R) 1) *
            ev11 (lowerA (evalP R) 3) * hs2
      · exact absurd rfl hk1
      · fin_cases i
        · change ev11 (lowDen R * X 3) = _ * ev11 (lowDen R)
          exact hev_eq (X 3) _ (by ext <;> simp [ev11, z, Fmap, p3, upD, Algebra.algebraMap_eq_smul_one])
        · change ev11 (lowDen R * X 6) = _ * ev11 (lowDen R)
          exact hev_eq (X 6) _ (by simp [ev11, z, Fmap, p3, upD])
        · change ev11 (lowDen R * X 8) = _ * ev11 (lowDen R)
          exact hev_eq (X 8) _ (by simp [ev11, z, Fmap, p3, upD])
        · change ev11 (lowDen R * X 10) = _ * ev11 (lowDen R)
          exact hev_eq (X 10) _ (by simp [ev11, z, Fmap, p3, upD])
        · change ev11 (-(lowerB (evalP R) 0) * (lowerA (evalP R) 1 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
            (TrivSqZeroExt.inl (emb (Y (X 2))) + TrivSqZeroExt.inr (θ 0)) * ev11 (lowDen R)
          simp only [lowDen, map_mul, map_neg]
          linear_combination -ev11 (lowerA (evalP R) 1) * ev11 (lowerA (evalP R) 2) *
            ev11 (lowerA (evalP R) 3) * hs0
        · change ev11 (-(lowerB (evalP R) 2) * (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 3)) =
            (TrivSqZeroExt.inl (emb (Y (X 3))) + TrivSqZeroExt.inr (θ 2)) * ev11 (lowDen R)
          simp only [lowDen, map_mul, map_neg]
          linear_combination -ev11 (lowerA (evalP R) 0) * ev11 (lowerA (evalP R) 1) *
            ev11 (lowerA (evalP R) 3) * hs2
        · change ev11 (-(lowerB (evalP R) 3) * (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 2)) =
            (TrivSqZeroExt.inl (emb (Y (X 5))) + TrivSqZeroExt.inr (θ 3)) * ev11 (lowDen R)
          simp only [lowDen, map_mul, map_neg]
          linear_combination -ev11 (lowerA (evalP R) 0) * ev11 (lowerA (evalP R) 1) *
            ev11 (lowerA (evalP R) 2) * hs3
      · fin_cases i
        · change ev11 (lowDen R * X 4) = _ * ev11 (lowDen R)
          exact hev_eq (X 4) _ (by ext <;> simp [ev11, z, Fmap, p4, upD, Algebra.algebraMap_eq_smul_one])
        · change ev11 (lowDen R * X 7) = _ * ev11 (lowDen R)
          exact hev_eq (X 7) _ (by simp [ev11, z, Fmap, p4, upD])
        · change ev11 (lowDen R * X 9) = _ * ev11 (lowDen R)
          exact hev_eq (X 9) _ (by simp [ev11, z, Fmap, p4, upD])
        · change ev11 (lowDen R * X 10) = _ * ev11 (lowDen R)
          exact hev_eq (X 10) _ (by simp [ev11, z, Fmap, p4, upD])
        · change ev11 (-(lowerB (evalP R) 1) * (lowerA (evalP R) 0 * lowerA (evalP R) 2 * lowerA (evalP R) 3)) =
            (TrivSqZeroExt.inl (emb (Y (X 2))) + TrivSqZeroExt.inr (θ 1)) * ev11 (lowDen R)
          simp only [lowDen, map_mul, map_neg]
          linear_combination -ev11 (lowerA (evalP R) 0) * ev11 (lowerA (evalP R) 2) *
            ev11 (lowerA (evalP R) 3) * hs1
        · change ev11 (-(lowerB (evalP R) 2) * (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 3)) =
            (TrivSqZeroExt.inl (emb (Y (X 3))) + TrivSqZeroExt.inr (θ 2)) * ev11 (lowDen R)
          simp only [lowDen, map_mul, map_neg]
          linear_combination -ev11 (lowerA (evalP R) 0) * ev11 (lowerA (evalP R) 1) *
            ev11 (lowerA (evalP R) 3) * hs2
        · change ev11 (-(lowerB (evalP R) 3) * (lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 2)) =
            (TrivSqZeroExt.inl (emb (Y (X 5))) + TrivSqZeroExt.inr (θ 3)) * ev11 (lowDen R)
          simp only [lowDen, map_mul, map_neg]
          linear_combination -ev11 (lowerA (evalP R) 0) * ev11 (lowerA (evalP R) 1) *
            ev11 (lowerA (evalP R) 2) * hs3
  have hl := RingHom.congr_fun (hcomp_k l hl1)
  have hm := RingHom.congr_fun (hcomp_k m hm1)
  simp only [RingHom.comp_apply] at hl hm
  rwa [hl A, hl B, hm A, hm B] at hcr

set_option maxHeartbeats 600000 in
/-- **Theorem 120.1 (`docs/conjectures/o2-jet-tower.md` §120)**:
No irreducible full-support multiaffine generically agreeing rule `R` has
`W = const7Free R + (C κ * X 4 + C c) * pivot7Free R` (`κ ≠ 0`) vanishing on
`Π₁ = {X 1 = X 2 = X 3}` while `pivot7Free R` does not vanish on `Π₁`. -/
theorem false_of_goodRule_affine_f_eq_X4_on_Pi1
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) {κ c : K} (hκ : κ ≠ 0)
    (hW_Pi1 : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (const7Free R + (C κ * X 4 + C c) * pivot7Free R) = 0)
    (hA_Pi1 : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R) ≠ 0) : False := by
  set A := pivot7Free R
  set B := const7Free R
  set W := B + (C κ * X 4 + C c) * A
  have hA_ma : ∀ i : Fin 7, A.degreeOf i ≤ 1 := polyMA_pivot7Free hGood.1
  have hB_ma : ∀ i : Fin 7, B.degreeOf i ≤ 1 := polyMA_const7Free hGood.1
  have hA_ne : A ≠ 0 := pivot7Free_ne_zero_of_goodRule hGood
  have hW_ma : ∀ i : Fin 7, i ≠ 4 → W.degreeOf i ≤ 1 := fun i hi => by
    refine (degreeOf_add_le _ _ _).trans (max_le (hB_ma i) ((degreeOf_mul_le _ _ _).trans ?_))
    have hd : (C κ * X 4 + C c : MvPolynomial (Fin 7) K).degreeOf i = 0 := Nat.eq_zero_of_le_zero <|
      (degreeOf_add_le _ _ _).trans (max_le
        ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp [hi]))
        (by rw [degreeOf_C]))
    rw [hd, zero_add]; exact hA_ma i
  let πvec : Fin 4 → Fin 7 → MvPolynomial (Fin 8) K :=
    ![![X 0, X 1, X 1, X 1, X 2, X 3, X 5],
      ![X 0, X 1, X 1, X 1, X 2, X 4, X 6],
      ![X 0, X 1, X 1, X 1, X 3, X 4, X 7],
      ![X 0, X 1, X 1, X 1, X 5, X 6, X 7]]
  have hπ_ne : ∀ (ℓ : Fin 4) (P : MvPolynomial (Fin 7) K),
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) P ≠ 0 →
      aeval (πvec ℓ) P ≠ 0 := by
    intro ℓ P hP hz; apply hP
    let back : Fin 4 → Fin 8 → MvPolynomial (Fin 7) K :=
      ![![X 0, X 1, X 4, X 5, 0, X 6, 0, 0],
        ![X 0, X 1, X 4, 0, X 5, 0, X 6, 0],
        ![X 0, X 1, 0, X 4, X 5, 0, 0, X 6],
        ![X 0, X 1, 0, 0, 0, X 4, X 5, X 6]]
    have hcomp : (fun i : Fin 7 => aeval (back ℓ) (πvec ℓ i)) = ![X 0, X 1, X 1, X 1, X 4, X 5, X 6] := by
      funext i; fin_cases ℓ <;> fin_cases i <;> simp [back, πvec]
    have h1 := congrArg (aeval (back ℓ)) hz
    rwa [map_zero, aeval_comp_aeval, hcomp] at h1
  have hAπ_ne : ∀ ℓ : Fin 4, aeval (πvec ℓ) A ≠ 0 := fun ℓ => hπ_ne ℓ A hA_Pi1
  let F := FractionRing (MvPolynomial (Fin 8) K)
  let emb : MvPolynomial (Fin 8) K →+* F := algebraMap (MvPolynomial (Fin 8) K) F
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (MvPolynomial (Fin 8) K) F
  have hemb_C : ∀ a : K, emb (C a) = algebraMap K F a := fun a => rfl
  let Y : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K := fun t => C κ * t + C c
  let p1 : Fin 7 → MvPolynomial (Fin 8) K := ![X 1, X 2, X 3, X 4, Y (X 2), Y (X 2), Y (X 3)]
  let p3 : Fin 7 → MvPolynomial (Fin 8) K := ![X 1, X 3, X 5, X 7, Y (X 2), Y (X 3), Y (X 5)]
  let p4 : Fin 7 → MvPolynomial (Fin 8) K := ![X 1, X 4, X 6, X 7, Y (X 2), Y (X 3), Y (X 5)]
  have hp4_inj : Function.Injective (aeval p4 : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 8) K) := by
    let σ4 : Fin 8 → MvPolynomial (Fin 7) K :=
      ![0, X 0, C κ⁻¹ * (X 4 - C c), C κ⁻¹ * (X 5 - C c), X 1, C κ⁻¹ * (X 6 - C c), X 2, X 3]
    have hκi : (C κ * C κ⁻¹ : MvPolynomial (Fin 7) K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
    have hcomp : ∀ i : Fin 7, aeval σ4 (p4 i) = X i := fun i => by
      fin_cases i
      · simp [p4, σ4]
      · simp [p4, σ4]
      · simp [p4, σ4]
      · simp [p4, σ4]
      · change aeval σ4 (C κ * X 2 + C c) = X 4
        simp only [map_add, map_mul, aeval_C, aeval_X, σ4, MvPolynomial.algebraMap_eq, Matrix.cons_val]
        linear_combination (X 4 - C c) * hκi
      · change aeval σ4 (C κ * X 3 + C c) = X 5
        simp only [map_add, map_mul, aeval_C, aeval_X, σ4, MvPolynomial.algebraMap_eq, Matrix.cons_val]
        linear_combination (X 5 - C c) * hκi
      · change aeval σ4 (C κ * X 5 + C c) = X 6
        simp only [map_add, map_mul, aeval_C, aeval_X, σ4, MvPolynomial.algebraMap_eq, Matrix.cons_val]
        linear_combination (X 6 - C c) * hκi
    intro P Q hPQ
    have h1 := congrArg (aeval σ4) hPQ
    have hid : ∀ P : MvPolynomial (Fin 7) K, aeval σ4 (aeval p4 P) = P := fun P => by
      rw [aeval_comp_aeval, show (fun i => aeval σ4 (p4 i)) = X from funext hcomp, aeval_X_left_apply]
    rwa [hid P, hid Q] at h1
  have hvan_of_p4_cross : ∀ (u : Fin 7 → MvPolynomial (Fin 8) K) (v8 : Fin 8) (v7 : Fin 7)
      (hu_free : ∀ i : Fin 7, pderiv v8 (u i) = 0)
      (hp4_v : ∀ i : Fin 7, pderiv v8 (p4 i) = if i = v7 then 1 else 0)
      (P Q : MvPolynomial (Fin 7) K),
      aeval u P * aeval p4 B = aeval p4 A * aeval u Q →
      aeval u P = 0 ∧ aeval u Q = 0 := by
    intro u v8 v7 hu_free hp4_v P Q hcr
    have hp4A_ne : aeval p4 A ≠ 0 := fun h0 => hA_ne (hp4_inj (h0.trans (map_zero _).symm))
    by_cases hP0 : aeval u P = 0
    · rw [hP0, zero_mul] at hcr
      exact ⟨hP0, (mul_eq_zero.mp hcr.symm).resolve_left hp4A_ne⟩
    · exfalso
      have hdu : ∀ G : MvPolynomial (Fin 7) K, pderiv v8 (aeval u G) = 0 := fun G => by
        rw [pderiv_aeval_oe]; exact Finset.sum_eq_zero fun i _ => by rw [hu_free i, mul_zero]
      have hdp4 : ∀ G : MvPolynomial (Fin 7) K, pderiv v8 (aeval p4 G) = aeval p4 (pderiv v7 G) := fun G => by
        rw [pderiv_aeval_oe, Finset.sum_eq_single v7]
        · simp [hp4_v]
        · intro i _ hi; simp [hp4_v, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hd := congrArg (pderiv v8) hcr
      simp only [Derivation.leibniz, smul_eq_mul, hdu, hdp4, mul_zero, add_zero, zero_add] at hd
      have hmul : aeval u P * aeval p4 (pderiv v7 B * A - B * pderiv v7 A) = 0 := by
        simp only [map_sub, map_mul]
        linear_combination aeval p4 A * hd - aeval p4 (pderiv v7 A) * hcr
      have h0 := (mul_eq_zero.mp hmul).resolve_left hP0
      exact not_blind_var_of_goodRule hGood v7 (sub_eq_zero.mp (hp4_inj (h0.trans (map_zero _).symm)))
  let Smap : Fin 7 → MvPolynomial (Fin 7) K :=
    ![X 0, X 1, X 2, X 3, X 4, C κ * X 1 + C c, C κ * X 2 + C c]
  have hp3_to_S : ∀ P : MvPolynomial (Fin 7) K, aeval p3 P = 0 → aeval Smap P = 0 := by
    intro P hP
    let σ3 : Fin 8 → MvPolynomial (Fin 7) K :=
      ![0, X 0, C κ⁻¹ * (X 4 - C c), X 1, 0, X 2, 0, X 3]
    have hκi : (C κ * C κ⁻¹ : MvPolynomial (Fin 7) K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
    have hcomp : (fun i : Fin 7 => aeval σ3 (p3 i)) = Smap := by
      funext i; fin_cases i
      · simp [p3, σ3, Smap]
      · simp [p3, σ3, Smap]
      · simp [p3, σ3, Smap]
      · simp [p3, σ3, Smap]
      · change aeval σ3 (C κ * X 2 + C c) = X 4
        simp only [map_add, map_mul, aeval_C, aeval_X, σ3, MvPolynomial.algebraMap_eq, Matrix.cons_val]
        linear_combination (X 4 - C c) * hκi
      · simp [p3, σ3, Smap, Y]
      · simp [p3, σ3, Smap, Y]
    have h1 := congrArg (aeval σ3) hP
    rwa [map_zero, aeval_comp_aeval, hcomp] at h1
  -- **Step (1)**: Order 0 (`ξ = 0`, `l = 2, m = 3`): `A|_S = 0` and `B|_S = 0`!
  have hfst_eval : ∀ (u : Fin 7 → MvPolynomial (Fin 8) K) (v0 v4 v5 v6 : F) (P : MvPolynomial (Fin 7) K),
      (MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F))
        ![TrivSqZeroExt.inl (emb (u 0)) + TrivSqZeroExt.inr v0,
          TrivSqZeroExt.inl (emb (u 1)), TrivSqZeroExt.inl (emb (u 2)), TrivSqZeroExt.inl (emb (u 3)),
          TrivSqZeroExt.inl (emb (u 4)) + TrivSqZeroExt.inr v4,
          TrivSqZeroExt.inl (emb (u 5)) + TrivSqZeroExt.inr v5,
          TrivSqZeroExt.inl (emb (u 6)) + TrivSqZeroExt.inr v6] P).fst = emb (aeval u P) := by
    intro u v0 v4 v5 v6 P
    have hvec : (![TrivSqZeroExt.inl (emb (u 0)) + TrivSqZeroExt.inr v0,
        TrivSqZeroExt.inl (emb (u 1)), TrivSqZeroExt.inl (emb (u 2)), TrivSqZeroExt.inl (emb (u 3)),
        TrivSqZeroExt.inl (emb (u 4)) + TrivSqZeroExt.inr v4,
        TrivSqZeroExt.inl (emb (u 5)) + TrivSqZeroExt.inr v5,
        TrivSqZeroExt.inl (emb (u 6)) + TrivSqZeroExt.inr v6] : Fin 7 → DualNumber F) =
        fun i => TrivSqZeroExt.inl (emb (u i)) + TrivSqZeroExt.inr ((![v0, 0, 0, 0, v4, v5, v6] : Fin 7 → F) i) := by
      funext i; fin_cases i <;> simp
    rw [hvec, (dual_eval_hom_snd_linear (fun i => emb (u i)) ![v0, 0, 0, 0, v4, v5, v6] P).1,
      emb_aeval_eq emb hemb_C]
  have hAB_S : aeval Smap A = 0 ∧ aeval Smap B = 0 := by
    have hcr0 := congrArg TrivSqZeroExt.fst (lift_cross_dual_Fprime hGood hW_Pi1 hA_Pi1 0 2 3 (by decide) (by decide))
    simp only [TrivSqZeroExt.fst_mul, Matrix.cons_val] at hcr0
    have hp3_eq : ∀ (v0 v4 v5 v6 : F) (P : MvPolynomial (Fin 7) K),
        (MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F))
          ![TrivSqZeroExt.inl (emb (X 1)) + TrivSqZeroExt.inr v0,
            TrivSqZeroExt.inl (emb (X 3)), TrivSqZeroExt.inl (emb (X 5)), TrivSqZeroExt.inl (emb (X 7)),
            TrivSqZeroExt.inl (emb (C κ * X 2 + C c)) + TrivSqZeroExt.inr v4,
            TrivSqZeroExt.inl (emb (C κ * X 3 + C c)) + TrivSqZeroExt.inr v5,
            TrivSqZeroExt.inl (emb (C κ * X 5 + C c)) + TrivSqZeroExt.inr v6] P).fst = emb (aeval p3 P) :=
      fun v0 v4 v5 v6 P => hfst_eval p3 v0 v4 v5 v6 P
    have hp4_eq : ∀ (v0 v4 v5 v6 : F) (P : MvPolynomial (Fin 7) K),
        (MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F))
          ![TrivSqZeroExt.inl (emb (X 1)) + TrivSqZeroExt.inr v0,
            TrivSqZeroExt.inl (emb (X 4)), TrivSqZeroExt.inl (emb (X 6)), TrivSqZeroExt.inl (emb (X 7)),
            TrivSqZeroExt.inl (emb (C κ * X 2 + C c)) + TrivSqZeroExt.inr v4,
            TrivSqZeroExt.inl (emb (C κ * X 3 + C c)) + TrivSqZeroExt.inr v5,
            TrivSqZeroExt.inl (emb (C κ * X 5 + C c)) + TrivSqZeroExt.inr v6] P).fst = emb (aeval p4 P) :=
      fun v0 v4 v5 v6 P => hfst_eval p4 v0 v4 v5 v6 P
    rw [hp3_eq, hp4_eq, hp4_eq, hp3_eq] at hcr0
    have hcr_poly : aeval p3 A * aeval p4 B = aeval p4 A * aeval p3 B :=
      hemb_inj (by rw [map_mul, map_mul]; exact hcr0)
    obtain ⟨hA3, hB3⟩ := hvan_of_p4_cross p3 4 1
      (fun i => by fin_cases i <;> simp [p3, Y, pderiv_X])
      (fun i => by fin_cases i <;> simp [p4, Y, pderiv_X]) A B hcr_poly
    exact ⟨hp3_to_S A hA3, hp3_to_S B hB3⟩
  -- Apply Lemma 120.0 (1) to `A` and `B`:
  obtain ⟨A₁, A₂, hA_dec, hA1_d1, hA1_d5, hA1_ma, hA2_d2, hA2_d6, hA2_ma⟩ := vanish_S_decomp hκ hA_ma hAB_S.1
  obtain ⟨B₁, B₂, hB_dec, hB1_d1, hB1_d5, hB1_ma, hB2_d2, hB2_d6, hB2_ma⟩ := vanish_S_decomp hκ hB_ma hAB_S.2
  have hS_dual : ∀ (u : Fin 7 → MvPolynomial (Fin 8) K) (v0 v4 v5 v6 : F) (P Q₁ Q₂ : MvPolynomial (Fin 7) K),
      u 5 = Y (u 1) → u 6 = Y (u 2) →
      P = (X 5 - C κ * X 1 - C c) * Q₁ + (X 6 - C κ * X 2 - C c) * Q₂ →
      let ev := MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F))
        ![TrivSqZeroExt.inl (emb (u 0)) + TrivSqZeroExt.inr v0,
          TrivSqZeroExt.inl (emb (u 1)), TrivSqZeroExt.inl (emb (u 2)), TrivSqZeroExt.inl (emb (u 3)),
          TrivSqZeroExt.inl (emb (u 4)) + TrivSqZeroExt.inr v4,
          TrivSqZeroExt.inl (emb (u 5)) + TrivSqZeroExt.inr v5,
          TrivSqZeroExt.inl (emb (u 6)) + TrivSqZeroExt.inr v6]
      (ev P).fst = 0 ∧ (ev P).snd = emb (aeval u Q₁) * v5 + emb (aeval u Q₂) * v6 := by
    intro u v0 v4 v5 v6 P Q₁ Q₂ hu5 hu6 hP ev
    have hu5_ev : ev (X 5 - C κ * X 1 - C c) = TrivSqZeroExt.inr v5 := by
      simp only [ev, map_sub, map_mul, eval₂Hom_X', eval₂Hom_C, hu5, Y, map_add]
      ext
      · simp [hemb_C]
      · simp
    have hu6_ev : ev (X 6 - C κ * X 2 - C c) = TrivSqZeroExt.inr v6 := by
      simp only [ev, map_sub, map_mul, eval₂Hom_X', eval₂Hom_C, hu6, Y, map_add]
      ext
      · simp [hemb_C]
      · simp
    rw [hP, map_add, map_mul, map_mul, hu5_ev, hu6_ev]
    constructor
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, smul_eq_mul, op_smul_eq_mul, zero_mul, zero_add]
      have h1 : (ev Q₁).fst = emb (aeval u Q₁) := hfst_eval u v0 v4 v5 v6 Q₁
      have h2 : (ev Q₂).fst = emb (aeval u Q₂) := hfst_eval u v0 v4 v5 v6 Q₂
      rw [h1, h2]; ring
  have hsnd_cross : ∀ (ξ : Fin 4 → K) (k : Fin 4), k = 0 ∨ k = 2 →
      let θ : Fin 4 → F := fun ℓ =>
        -(∑ j : Fin 7, emb (aeval (πvec ℓ) (pderiv j W)) *
            algebraMap K F (match lowerFaceMap ℓ j with
              | 1 => ξ 0 | 2 => ξ 1 | 3 => ξ 2 | 4 => ξ 3 | _ => 0)) /
          emb (aeval (πvec ℓ) A)
      let u := if k = 0 then p1 else p3
      let θ5 := if k = 0 then θ 1 else θ 2
      let θ6 := if k = 0 then θ 2 else θ 3
      θ5 * emb (aeval u A₁ * aeval p4 B - aeval p4 A * aeval u B₁) +
      θ6 * emb (aeval u A₂ * aeval p4 B - aeval p4 A * aeval u B₂) = 0 := by
    intro ξ k hk θ u θ5 θ6
    rcases hk with rfl | rfl
    · have hcr := congrArg TrivSqZeroExt.snd (lift_cross_dual_Fprime hGood hW_Pi1 hA_Pi1 ξ 0 3 (by decide) (by decide))
      simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hcr
      have hA1' := hS_dual p1 (algebraMap K F (ξ 0)) (θ 0) (θ 1) (θ 2) A A₁ A₂ rfl rfl hA_dec
      have hB1' := hS_dual p1 (algebraMap K F (ξ 0)) (θ 0) (θ 1) (θ 2) B B₁ B₂ rfl rfl hB_dec
      let ev1 := MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F))
        ![TrivSqZeroExt.inl (emb (p1 0)) + TrivSqZeroExt.inr (algebraMap K F (ξ 0)),
          TrivSqZeroExt.inl (emb (p1 1)), TrivSqZeroExt.inl (emb (p1 2)), TrivSqZeroExt.inl (emb (p1 3)),
          TrivSqZeroExt.inl (emb (p1 4)) + TrivSqZeroExt.inr (θ 0),
          TrivSqZeroExt.inl (emb (p1 5)) + TrivSqZeroExt.inr (θ 1),
          TrivSqZeroExt.inl (emb (p1 6)) + TrivSqZeroExt.inr (θ 2)]
      let ev4 := MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F))
        ![TrivSqZeroExt.inl (emb (p4 0)) + TrivSqZeroExt.inr (algebraMap K F (ξ 3)),
          TrivSqZeroExt.inl (emb (p4 1)), TrivSqZeroExt.inl (emb (p4 2)), TrivSqZeroExt.inl (emb (p4 3)),
          TrivSqZeroExt.inl (emb (p4 4)) + TrivSqZeroExt.inr (θ 1),
          TrivSqZeroExt.inl (emb (p4 5)) + TrivSqZeroExt.inr (θ 2),
          TrivSqZeroExt.inl (emb (p4 6)) + TrivSqZeroExt.inr (θ 3)]
      have hcr' : (ev1 A).fst * (ev4 B).snd + (ev1 A).snd * (ev4 B).fst =
          (ev4 A).fst * (ev1 B).snd + (ev4 A).snd * (ev1 B).fst := hcr
      have hA1f : (ev1 A).fst = 0 := hA1'.1
      have hA1s : (ev1 A).snd = emb (aeval p1 A₁) * θ 1 + emb (aeval p1 A₂) * θ 2 := hA1'.2
      have hB1f : (ev1 B).fst = 0 := hB1'.1
      have hB1s : (ev1 B).snd = emb (aeval p1 B₁) * θ 1 + emb (aeval p1 B₂) * θ 2 := hB1'.2
      have hA4f : (ev4 A).fst = emb (aeval p4 A) := hfst_eval p4 _ _ _ _ A
      have hB4f : (ev4 B).fst = emb (aeval p4 B) := hfst_eval p4 _ _ _ _ B
      rw [hA1f, hA1s, hB1f, hB1s, hA4f, hB4f] at hcr'
      simp only [u, θ5, θ6, ↓reduceIte, map_sub, map_mul]
      linear_combination hcr'
    · have hcr := congrArg TrivSqZeroExt.snd (lift_cross_dual_Fprime hGood hW_Pi1 hA_Pi1 ξ 2 3 (by decide) (by decide))
      simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hcr
      have hA3' := hS_dual p3 (algebraMap K F (ξ 2)) (θ 0) (θ 2) (θ 3) A A₁ A₂ rfl rfl hA_dec
      have hB3' := hS_dual p3 (algebraMap K F (ξ 2)) (θ 0) (θ 2) (θ 3) B B₁ B₂ rfl rfl hB_dec
      let ev3 := MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F))
        ![TrivSqZeroExt.inl (emb (p3 0)) + TrivSqZeroExt.inr (algebraMap K F (ξ 2)),
          TrivSqZeroExt.inl (emb (p3 1)), TrivSqZeroExt.inl (emb (p3 2)), TrivSqZeroExt.inl (emb (p3 3)),
          TrivSqZeroExt.inl (emb (p3 4)) + TrivSqZeroExt.inr (θ 0),
          TrivSqZeroExt.inl (emb (p3 5)) + TrivSqZeroExt.inr (θ 2),
          TrivSqZeroExt.inl (emb (p3 6)) + TrivSqZeroExt.inr (θ 3)]
      let ev4 := MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp (algebraMap K F))
        ![TrivSqZeroExt.inl (emb (p4 0)) + TrivSqZeroExt.inr (algebraMap K F (ξ 3)),
          TrivSqZeroExt.inl (emb (p4 1)), TrivSqZeroExt.inl (emb (p4 2)), TrivSqZeroExt.inl (emb (p4 3)),
          TrivSqZeroExt.inl (emb (p4 4)) + TrivSqZeroExt.inr (θ 1),
          TrivSqZeroExt.inl (emb (p4 5)) + TrivSqZeroExt.inr (θ 2),
          TrivSqZeroExt.inl (emb (p4 6)) + TrivSqZeroExt.inr (θ 3)]
      have hcr' : (ev3 A).fst * (ev4 B).snd + (ev3 A).snd * (ev4 B).fst =
          (ev4 A).fst * (ev3 B).snd + (ev4 A).snd * (ev3 B).fst := hcr
      have hA3f : (ev3 A).fst = 0 := hA3'.1
      have hA3s : (ev3 A).snd = emb (aeval p3 A₁) * θ 2 + emb (aeval p3 A₂) * θ 3 := hA3'.2
      have hB3f : (ev3 B).fst = 0 := hB3'.1
      have hB3s : (ev3 B).snd = emb (aeval p3 B₁) * θ 2 + emb (aeval p3 B₂) * θ 3 := hB3'.2
      have hA4f : (ev4 A).fst = emb (aeval p4 A) := hfst_eval p4 _ _ _ _ A
      have hB4f : (ev4 B).fst = emb (aeval p4 B) := hfst_eval p4 _ _ _ _ B
      rw [hA3f, hA3s, hB3f, hB3s, hA4f, hB4f] at hcr'
      simp only [u, θ5, θ6, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, map_sub, map_mul]
      linear_combination hcr'
  -- **Step (2)**: Order 1 at `up-3` (`k = 2`) forces `(pderiv 1 W)|_{Π₁} = 0`!
  have hU1_zero : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pderiv 1 W) = 0 := by
    by_contra hU1_ne
    have h1 := hsnd_cross ![1, 0, 0, 0] 2 (Or.inr rfl)
    have h2 := hsnd_cross ![0, 1, 0, 0] 2 (Or.inr rfl)
    have hsum_e1 : ∀ ℓ : Fin 4,
        (∑ j : Fin 7, emb (aeval (πvec ℓ) (pderiv j W)) *
          algebraMap K F (match lowerFaceMap ℓ j with
            | 1 => (![1, 0, 0, 0] : Fin 4 → K) 0 | 2 => (![1, 0, 0, 0] : Fin 4 → K) 1
            | 3 => (![1, 0, 0, 0] : Fin 4 → K) 2 | 4 => (![1, 0, 0, 0] : Fin 4 → K) 3 | _ => 0)) =
        if ℓ = 3 then 0 else emb (aeval (πvec ℓ) (pderiv 1 W)) := fun ℓ => by
      fin_cases ℓ <;> (simp [Fin.sum_univ_seven, lowerFaceMap]; try ring)
    have hsum_e2 : ∀ ℓ : Fin 4,
        (∑ j : Fin 7, emb (aeval (πvec ℓ) (pderiv j W)) *
          algebraMap K F (match lowerFaceMap ℓ j with
            | 1 => (![0, 1, 0, 0] : Fin 4 → K) 0 | 2 => (![0, 1, 0, 0] : Fin 4 → K) 1
            | 3 => (![0, 1, 0, 0] : Fin 4 → K) 2 | 4 => (![0, 1, 0, 0] : Fin 4 → K) 3 | _ => 0)) =
        if ℓ = 2 then 0 else if ℓ = 3 then emb (aeval (πvec ℓ) (pderiv 1 W)) else emb (aeval (πvec ℓ) (pderiv 2 W)) := fun ℓ => by
      fin_cases ℓ <;> (simp [Fin.sum_univ_seven, lowerFaceMap]; try ring)
    simp only [hsum_e1, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, neg_zero, zero_div, zero_mul, add_zero] at h1
    simp only [hsum_e2, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte,
      neg_zero, zero_div, zero_mul, zero_add] at h2
    have hθ2_ne : -(emb (aeval (πvec 2) (pderiv 1 W))) / emb (aeval (πvec 2) A) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (fun h0 => hπ_ne 2 (pderiv 1 W) hU1_ne (hemb_inj (by rwa [map_zero]))))
        (fun h0 => hAπ_ne 2 (hemb_inj (by rwa [map_zero])))
    have hθ3_ne : -(emb (aeval (πvec 3) (pderiv 1 W))) / emb (aeval (πvec 3) A) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (fun h0 => hπ_ne 3 (pderiv 1 W) hU1_ne (hemb_inj (by rwa [map_zero]))))
        (fun h0 => hAπ_ne 3 (hemb_inj (by rwa [map_zero])))
    have hcr1 : aeval p3 A₁ * aeval p4 B = aeval p4 A * aeval p3 B₁ :=
      sub_eq_zero.mp (hemb_inj (by rw [map_zero]; exact (mul_eq_zero.mp h1).resolve_left hθ2_ne))
    have hcr2 : aeval p3 A₂ * aeval p4 B = aeval p4 A * aeval p3 B₂ :=
      sub_eq_zero.mp (hemb_inj (by rw [map_zero]; exact (mul_eq_zero.mp h2).resolve_left hθ3_ne))
    obtain ⟨hA1_3, hB1_3⟩ := hvan_of_p4_cross p3 4 1
      (fun i => by fin_cases i <;> simp [p3, Y, pderiv_X])
      (fun i => by fin_cases i <;> simp [p4, Y, pderiv_X]) A₁ B₁ hcr1
    obtain ⟨hA2_3, hB2_3⟩ := hvan_of_p4_cross p3 4 1
      (fun i => by fin_cases i <;> simp [p3, Y, pderiv_X])
      (fun i => by fin_cases i <;> simp [p4, Y, pderiv_X]) A₂ B₂ hcr2
    have hA_dvd := dvd_u5_u6_of_vanish_Q1_Q2 hκ hA_dec hA1_d1 hA1_d5 hA1_ma hA2_d2 hA2_d6 hA2_ma
      (hp3_to_S A₁ hA1_3) (hp3_to_S A₂ hA2_3)
    have hB_dvd := dvd_u5_u6_of_vanish_Q1_Q2 hκ hB_dec hB1_d1 hB1_d5 hB1_ma hB2_d2 hB2_d6 hB2_ma
      (hp3_to_S B₁ hB1_3) (hp3_to_S B₂ hB2_3)
    exact false_of_u5_dvd_A_B hGood (dvd_trans (dvd_mul_right _ _) hA_dvd) (dvd_trans (dvd_mul_right _ _) hB_dvd)
  -- **Step (3)**: `W = (X 2 - X 3) * (X 5 - C κ * X 1 - C c) * m` with `m` free of `1, 2, 3, 5`!
  obtain ⟨L, hWL, hL2, hL3, hL1, hL5, hL6⟩ := vanish_Pi1_pderiv1_decomp
    (hW_ma 1 (by decide)) (hW_ma 2 (by decide)) (hW_ma 3 (by decide))
    (hW_ma 5 (by decide)) (hW_ma 6 (by decide)) hW_Pi1 hU1_zero
  have hW_S : aeval Smap W = 0 := by
    simp only [W, map_add, map_mul, hAB_S.1, hAB_S.2, mul_zero, add_zero]
  have hL_S : aeval Smap L = 0 := by
    rw [hWL, map_mul, map_sub, aeval_X, aeval_X] at hW_S
    simp only [Smap, Matrix.cons_val] at hW_S
    have hX23 : (X 2 - X 3 : MvPolynomial (Fin 7) K) ≠ 0 := fun h0 => by
      have := congrArg (fun P : MvPolynomial (Fin 7) K => P.coeff (Finsupp.single 2 1)) h0
      simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
    exact (mul_eq_zero.mp hW_S).resolve_left hX23
  obtain ⟨hL_dec, hL6_d6, hL0_d6⟩ := affine_decomp_var (6 : Fin 7) hL6
  set L6 := pderiv (6 : Fin 7) L; set L0 := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) L
  let H5map : Fin 7 → MvPolynomial (Fin 7) K := update (X : Fin 7 → MvPolynomial (Fin 7) K) 5 (C κ * X 1 + C c)
  have hS_H5 : ∀ Q : MvPolynomial (Fin 7) K, Q.degreeOf 6 = 0 → aeval Smap Q = aeval H5map Q := fun Q hQ6 =>
    aeval_eq_of_degreeOf_eq_zero hQ6 (fun j hj => by fin_cases j <;> simp [Smap, H5map] at hj ⊢)
  have hL6_d2 : L6.degreeOf 2 = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 2 L).trans hL2.le)
  have hL0_d2 : L0.degreeOf 2 = 0 := Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le 6 2 L).trans hL2.le)
  have hH5_d2 : ∀ Q : MvPolynomial (Fin 7) K, Q.degreeOf 2 = 0 → (aeval H5map Q).degreeOf 2 = 0 := by
    intro Q hQ2
    refine degreeOf_aeval_eq_zero_of_vars fun i hi => ?_
    fin_cases i
    · simp [H5map, degreeOf_X]
    · simp [H5map, degreeOf_X]
    · exact absurd hQ2 hi
    · simp [H5map, degreeOf_X]
    · simp [H5map, degreeOf_X]
    · simp only [H5map, update_self]
      exact Nat.eq_zero_of_le_zero <| (degreeOf_add_le _ _ _).trans (max_le
        ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp)) (by rw [degreeOf_C]))
    · simp [H5map, degreeOf_X]
  have hL_lin2 : (C c * aeval H5map L6 + aeval H5map L0) + X 2 * (C κ * aeval H5map L6) = 0 := by
    rw [hL_dec, map_add, map_mul, aeval_X, hS_H5 L6 hL6_d6, hS_H5 L0 hL0_d6] at hL_S
    simp only [Smap, Matrix.cons_val] at hL_S
    linear_combination hL_S
  have hL6_H5 : aeval H5map L6 = 0 := by
    have hpd := congrArg (pderiv (2 : Fin 7)) hL_lin2
    have h0a : pderiv (2 : Fin 7) (C c * aeval H5map L6 + aeval H5map L0) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero <| (degreeOf_add_le _ _ _).trans (max_le
        ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact (hH5_d2 L6 hL6_d2).le))
        (hH5_d2 L0 hL0_d2).le))
    have h0b : pderiv (2 : Fin 7) (C κ * aeval H5map L6) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero <|
        (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add]; exact (hH5_d2 L6 hL6_d2).le))
    simp only [map_add, Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, h0a, h0b,
      mul_zero, add_zero, zero_add, map_zero] at hpd
    exact (mul_eq_zero.mp hpd).resolve_left (C_ne_zero.mpr hκ)
  have hL0_H5 : aeval H5map L0 = 0 := by
    simp only [hL6_H5, mul_zero, zero_add, add_zero] at hL_lin2; exact hL_lin2
  obtain ⟨hL6_fac, hm6_d1, hm6_d5⟩ := dvd_affine_pair_of_vanish (i := 1) (j := 5) (by decide) hκ
    ((degreeOf_pderiv_le 6 1 L).trans hL1) ((degreeOf_pderiv_le 6 5 L).trans hL5) hL6_H5
  obtain ⟨hL0_fac, hm0_d1, hm0_d5⟩ := dvd_affine_pair_of_vanish (i := 1) (j := 5) (by decide) hκ
    ((degreeOf_aeval_update_zero_le 6 1 L).trans hL1) ((degreeOf_aeval_update_zero_le 6 5 L).trans hL5) hL0_H5
  set m := X 6 * pderiv 5 L6 + pderiv 5 L0
  have hm_d1 : m.degreeOf 1 = 0 := Nat.eq_zero_of_le_zero <| (degreeOf_add_le _ _ _).trans (max_le
    ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp; exact hm6_d1)) hm0_d1.le)
  have hm_d2 : m.degreeOf 2 = 0 := Nat.eq_zero_of_le_zero <| (degreeOf_add_le _ _ _).trans (max_le
    ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp; exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 5 2 L6).trans hL6_d2.le)))
    ((degreeOf_pderiv_le 5 2 L0).trans hL0_d2.le))
  have hm_d3 : m.degreeOf 3 = 0 := Nat.eq_zero_of_le_zero <| (degreeOf_add_le _ _ _).trans (max_le
    ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp; exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 5 3 L6).trans ((degreeOf_pderiv_le 6 3 L).trans hL3.le))))
    ((degreeOf_pderiv_le 5 3 L0).trans ((degreeOf_aeval_update_zero_le 6 3 L).trans hL3.le)))
  have hm_d5 : m.degreeOf 5 = 0 := Nat.eq_zero_of_le_zero <| (degreeOf_add_le _ _ _).trans (max_le
    ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_X]; simp; exact hm6_d5)) hm0_d5.le)
  have hW_m : W = (X 2 - X 3) * (X 5 - C κ * X 1 - C c) * m := by
    have hL6_f : L6 = (X 5 - C κ * X 1 - C c) * pderiv 5 L6 := hL6_fac
    have hL0_f : L0 = (X 5 - C κ * X 1 - C c) * pderiv 5 L0 := hL0_fac
    have hL_fac : L = (X 5 - C κ * X 1 - C c) * m := by
      conv_lhs => rw [hL_dec, hL6_f, hL0_f]
      simp only [m]; ring
    rw [hWL, hL_fac]; ring
  -- **Step (4)**: Order 1 at `up-1` (`k = 0`) with `ξ = ![0, 1, 0, 0]` forces `m = 0`!
  have hm_zero : m = 0 := by
    by_contra hm_ne
    have hpdW2 : pderiv (2 : Fin 7) W = (X 5 - C κ * X 1 - C c) * m := by
      rw [hW_m]
      have h1 : pderiv (2 : Fin 7) (X 5 - C κ * X 1 - C c) = 0 := by simp [pderiv_X]
      have h2 : pderiv (2 : Fin 7) m = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hm_d2
      simp [Derivation.leibniz, pderiv_X, h1, h2]; ring
    have hcr0 := hsnd_cross ![0, 1, 0, 0] 0 (Or.inl rfl)
    have hsum1 : (∑ j : Fin 7, emb (aeval (πvec 1) (pderiv j W)) *
        algebraMap K F (match lowerFaceMap 1 j with
          | 1 => (![0, 1, 0, 0] : Fin 4 → K) 0 | 2 => (![0, 1, 0, 0] : Fin 4 → K) 1
          | 3 => (![0, 1, 0, 0] : Fin 4 → K) 2 | 4 => (![0, 1, 0, 0] : Fin 4 → K) 3 | _ => 0)) =
        emb (aeval (πvec 1) (pderiv 2 W)) := by
      simp [Fin.sum_univ_seven, lowerFaceMap]
    have hsum2 : (∑ j : Fin 7, emb (aeval (πvec 2) (pderiv j W)) *
        algebraMap K F (match lowerFaceMap 2 j with
          | 1 => (![0, 1, 0, 0] : Fin 4 → K) 0 | 2 => (![0, 1, 0, 0] : Fin 4 → K) 1
          | 3 => (![0, 1, 0, 0] : Fin 4 → K) 2 | 4 => (![0, 1, 0, 0] : Fin 4 → K) 3 | _ => 0)) = 0 := by
      simp [Fin.sum_univ_seven, lowerFaceMap]
    simp only [↓reduceIte, hsum1, hsum2, neg_zero, zero_div, zero_mul, add_zero] at hcr0
    have hU2_ne : aeval (πvec 1) (pderiv 2 W) ≠ 0 := by
      rw [hpdW2, map_mul]
      refine mul_ne_zero ?_ ?_
      · intro h0
        have h1 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 1, 0, 0, 0]) h0
        have h2 := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 0, 0, 0, 0]) h0
        simp only [map_sub, map_mul, eval_X, eval_C, aeval_X, aeval_C, map_zero, πvec,
          MvPolynomial.algebraMap_eq, Matrix.cons_val] at h1 h2
        exact one_ne_zero (by linear_combination h1 - h2)
      · intro h0
        let σ : Fin 8 → MvPolynomial (Fin 7) K := ![X 0, 0, X 4, 0, 0, 0, X 6, 0]
        have h1 := congrArg (aeval σ) h0
        rw [map_zero, aeval_comp_aeval] at h1
        have hfix_m : aeval (fun i : Fin 7 => aeval σ (πvec 1 i)) m = m := by
          conv_rhs => rw [← aeval_X_left_apply m]
          refine aeval_eq_of_vars_subset_oe fun j hj => ?_
          fin_cases j
          · simp [σ, πvec]
          · exact absurd hm_d1 hj
          · exact absurd hm_d2 hj
          · exact absurd hm_d3 hj
          · simp [σ, πvec]
          · exact absurd hm_d5 hj
          · simp [σ, πvec]
        rw [hfix_m] at h1; exact hm_ne h1
    have hθ1_ne : -(emb (aeval (πvec 1) (pderiv 2 W))) / emb (aeval (πvec 1) A) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (fun h0 => hU2_ne (hemb_inj (by rwa [map_zero]))))
        (fun h0 => hAπ_ne 1 (hemb_inj (by rwa [map_zero])))
    have hcr1 : aeval p1 A₁ * aeval p4 B = aeval p4 A * aeval p1 B₁ :=
      sub_eq_zero.mp (hemb_inj (by rw [map_zero]; exact (mul_eq_zero.mp hcr0).resolve_left hθ1_ne))
    obtain ⟨hA1_p1, hB1_p1⟩ := hvan_of_p4_cross p1 6 2
      (fun i => by fin_cases i <;> simp [p1, Y, pderiv_X])
      (fun i => by fin_cases i <;> simp [p4, Y, pderiv_X]) A₁ B₁ hcr1
    have hpd5_W_1 : pderiv (5 : Fin 7) W = (X 2 - X 3) * m := by
      rw [hW_m]
      have h1 : pderiv (5 : Fin 7) (X 2 - X 3 : MvPolynomial (Fin 7) K) = 0 := by simp [pderiv_X]
      have h2 : pderiv (5 : Fin 7) m = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hm_d5
      have h3 : pderiv (5 : Fin 7) (X 5 - C κ * X 1 - C c : MvPolynomial (Fin 7) K) = 1 := by simp [pderiv_X]
      simp [Derivation.leibniz, h1, h2, h3]; ring
    have hpd5_W_2 : pderiv (5 : Fin 7) W = pderiv 5 B + (C κ * X 4 + C c) * pderiv 5 A := by
      simp only [W, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, pderiv_C]
      simp
    have hpd5_A : aeval p1 (pderiv 5 A) = 0 := by
      have h : pderiv (5 : Fin 7) A = A₁ + (X 6 - C κ * X 2 - C c) * pderiv 5 A₂ := by
        rw [hA_dec]
        have h1 : pderiv (5 : Fin 7) (X 5 - C κ * X 1 - C c) = 1 := by simp [pderiv_X]
        have h2 : pderiv (5 : Fin 7) A₁ = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hA1_d5
        have h3 : pderiv (5 : Fin 7) (X 6 - C κ * X 2 - C c) = 0 := by simp [pderiv_X]
        simp [Derivation.leibniz, h1, h2, h3]
      rw [h, map_add, map_mul, hA1_p1, zero_add]
      have h6 : aeval p1 (X 6 - C κ * X 2 - C c) = 0 := by simp [p1, Y]
      rw [h6, zero_mul]
    have hpd5_B : aeval p1 (pderiv 5 B) = 0 := by
      have h : pderiv (5 : Fin 7) B = B₁ + (X 6 - C κ * X 2 - C c) * pderiv 5 B₂ := by
        rw [hB_dec]
        have h1 : pderiv (5 : Fin 7) (X 5 - C κ * X 1 - C c) = 1 := by simp [pderiv_X]
        have h2 : pderiv (5 : Fin 7) B₁ = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hB1_d5
        have h3 : pderiv (5 : Fin 7) (X 6 - C κ * X 2 - C c) = 0 := by simp [pderiv_X]
        simp [Derivation.leibniz, h1, h2, h3]
      rw [h, map_add, map_mul, hB1_p1, zero_add]
      have h6 : aeval p1 (X 6 - C κ * X 2 - C c) = 0 := by simp [p1, Y]
      rw [h6, zero_mul]
    have hm_p1_prod : aeval p1 ((X 2 - X 3) * m) = 0 := by
      rw [← hpd5_W_1, hpd5_W_2, map_add, map_mul, hpd5_A, hpd5_B, mul_zero, add_zero]
    rw [map_mul, map_sub, aeval_X, aeval_X] at hm_p1_prod
    have hX34_ne : (p1 2 - p1 3 : MvPolynomial (Fin 8) K) ≠ 0 := by
      change (X 3 - X 4 : MvPolynomial (Fin 8) K) ≠ 0
      intro h0
      have := congrArg (fun P : MvPolynomial (Fin 8) K => P.coeff (Finsupp.single 3 1)) h0
      simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
    have hm_p1 : aeval p1 m = 0 := (mul_eq_zero.mp hm_p1_prod).resolve_left hX34_ne
    let σ1 : Fin 8 → MvPolynomial (Fin 7) K :=
      ![0, X 0, C κ⁻¹ * (X 4 - C c), C κ⁻¹ * (X 6 - C c), 0, 0, 0, 0]
    have hκi : (C κ * C κ⁻¹ : MvPolynomial (Fin 7) K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
    have h1 := congrArg (aeval σ1) hm_p1
    rw [map_zero, aeval_comp_aeval] at h1
    have hfix_m : aeval (fun i : Fin 7 => aeval σ1 (p1 i)) m = m := by
      conv_rhs => rw [← aeval_X_left_apply m]
      refine aeval_eq_of_vars_subset_oe fun j hj => ?_
      fin_cases j
      · simp [p1, σ1]
      · exact absurd hm_d1 hj
      · exact absurd hm_d2 hj
      · exact absurd hm_d3 hj
      · change aeval σ1 (C κ * X 2 + C c) = X 4
        simp only [map_add, map_mul, aeval_C, aeval_X, σ1, MvPolynomial.algebraMap_eq, Matrix.cons_val]
        linear_combination (X 4 - C c) * hκi
      · exact absurd hm_d5 hj
      · change aeval σ1 (C κ * X 3 + C c) = X 6
        simp only [map_add, map_mul, aeval_C, aeval_X, σ1, MvPolynomial.algebraMap_eq, Matrix.cons_val]
        linear_combination (X 6 - C c) * hκi
    rw [hfix_m] at h1; exact hm_ne h1
  -- **Step (5)**: `m = 0` ⇒ `W = 0` ⇒ contradiction!
  have hW0 : W = 0 := by rw [hW_m, hm_zero, mul_zero]
  exact false_of_W_eq_zero hGood hW0

end Theorem1201

/-! ## Section 3: Lemma 121.1 (Hessian of `W` along `L₇` and linear pivot `α` on `M_γ`) -/

section Lemma1211

variable {K : Type*} [Field K] [CharZero K]

/-- **Lemma 121.1 (1)–(2)**: if `W = const7Free R + (C κ * X 4 + C c) * pivot7Free R` (`κ ≠ 0`)
vanishes to order ≥ 2 along `L₇`, then there exists `w₃` depending only on `(X 0, X 1)` such that
`W|_{Π₁} = (X 5 - X 4) * (X 6 - X 4) * w₃` and `C κ * (pderiv 4 (pivot7Free R))|_{Π₁} = w₃`. -/
private theorem w3_decomp_of_W_order2_L7
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {κ c : K} (hκ : κ ≠ 0)
    (hW_L7 : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
      (const7Free R + (C κ * X 4 + C c) * pivot7Free R) = 0)
    (hW_dL7 : ∀ j : Fin 7,
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
        (pderiv j (const7Free R + (C κ * X 4 + C c) * pivot7Free R)) = 0) :
    ∃ w₃ : MvPolynomial (Fin 7) K,
      w₃.degreeOf 2 = 0 ∧ w₃.degreeOf 3 = 0 ∧ w₃.degreeOf 4 = 0 ∧
      w₃.degreeOf 5 = 0 ∧ w₃.degreeOf 6 = 0 ∧
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
        (const7Free R + (C κ * X 4 + C c) * pivot7Free R) =
        (X 5 - X 4) * (X 6 - X 4) * w₃ ∧
      C κ * aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
        (pderiv 4 (pivot7Free R)) = w₃ := by
  set A := pivot7Free R
  set B := const7Free R
  set W := B + (C κ * X 4 + C c) * A
  let Pi1 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 1, X 4, X 5, X 6]
  set P := aeval Pi1 W
  have hA_ma : ∀ i, A.degreeOf i ≤ 1 := polyMA_pivot7Free hR
  have hB_ma : ∀ i, B.degreeOf i ≤ 1 := polyMA_const7Free hR
  have hW_deg : ∀ i : Fin 7, W.degreeOf i ≤ if i = 4 then 2 else 1 := fun i => by
    refine (degreeOf_add_le _ _ _).trans (max_le ((hB_ma i).trans (by split_ifs <;> omega))
      ((degreeOf_mul_le _ _ _).trans ?_))
    by_cases hi : i = 4
    · subst hi
      have h1 : (C κ * X (4 : Fin 7) + C c : MvPolynomial (Fin 7) K).degreeOf 4 ≤ 1 :=
        (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp))
          (by rw [degreeOf_C]; omega))
      have h2 := hA_ma 4; simp; omega
    · have h1 : (C κ * X (4 : Fin 7) + C c : MvPolynomial (Fin 7) K).degreeOf i = 0 := Nat.eq_zero_of_le_zero <|
        (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp [hi]))
          (by rw [degreeOf_C]))
      rw [h1, zero_add, ite_eq_right_iff.mpr (fun h => absurd h hi)]; exact hA_ma i
  -- `aeval Pi1 Q` preserves degree in `4, 5, 6` and kills `2, 3`!
  have hPi_deg_le : ∀ (Q : MvPolynomial (Fin 7) K) (k : Fin 7), k ∈ ({4, 5, 6} : Finset (Fin 7)) →
      (aeval Pi1 Q).degreeOf k ≤ Q.degreeOf k := by
    intro Q k hk
    conv_lhs => rw [Q.as_sum, map_sum]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd => ?_)
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), MvPolynomial.algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_C, zero_add]
    refine (degreeOf_prod_le _ _ _).trans ?_
    rw [Finset.sum_eq_single k]
    · refine (degreeOf_pow_le _ _ _).trans ?_
      have hXk : (Pi1 k).degreeOf k = 1 := by fin_cases k <;> simp at hk <;> simp [Pi1, degreeOf_X]
      rw [hXk, mul_one]; exact le_degreeOf_of_mem_support k hd
    · intro j _ hjk
      refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
      have h0 : (Pi1 j).degreeOf k = 0 := by fin_cases k <;> simp at hk <;> (fin_cases j <;> simp [Pi1, degreeOf_X] at hjk ⊢)
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPi_free : ∀ (Q : MvPolynomial (Fin 7) K) (k : Fin 7), k = 2 ∨ k = 3 → (aeval Pi1 Q).degreeOf k = 0 := by
    intro Q k hk
    refine degreeOf_aeval_eq_zero_of_vars fun j _ => ?_
    rcases hk with rfl | rfl <;> (fin_cases j <;> simp [Pi1, degreeOf_X])
  have hP_d2 : P.degreeOf 2 = 0 := hPi_free W 2 (Or.inl rfl)
  have hP_d3 : P.degreeOf 3 = 0 := hPi_free W 3 (Or.inr rfl)
  have hP_d4 : P.degreeOf 4 ≤ 2 := (hPi_deg_le W 4 (by simp)).trans (by simpa using hW_deg 4)
  have hP_d5 : P.degreeOf 5 ≤ 1 := (hPi_deg_le W 5 (by simp)).trans (by simpa using hW_deg 5)
  have hP_d6 : P.degreeOf 6 ≤ 1 := (hPi_deg_le W 6 (by simp)).trans (by simpa using hW_deg 6)
  -- Expand `P` in `(X 5, X 6)`:
  obtain ⟨hP5, hA5_d5, hB5_d5⟩ := affine_decomp_var (5 : Fin 7) hP_d5
  set P5 := pderiv (5 : Fin 7) P; set P0 := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 5 0) P
  obtain ⟨hP5_6, hp56_d6, hp5_d6⟩ := affine_decomp_var (6 : Fin 7) ((degreeOf_pderiv_le 5 6 P).trans hP_d6)
  obtain ⟨hP0_6, hp6_d6, hp0_d6⟩ := affine_decomp_var (6 : Fin 7) ((degreeOf_aeval_update_zero_le 5 6 P).trans hP_d6)
  set p56 := pderiv (6 : Fin 7) P5; set p5 := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) P5
  set p6 := pderiv (6 : Fin 7) P0; set p0 := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) P0
  change P5 = X 6 * p56 + p5 at hP5_6
  change P0 = X 6 * p6 + p0 at hP0_6
  have hp_d5 : p56.degreeOf 5 = 0 ∧ p5.degreeOf 5 = 0 ∧ p6.degreeOf 5 = 0 ∧ p0.degreeOf 5 = 0 :=
    ⟨Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 5 P5).trans hA5_d5.le),
     Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le 6 5 P5).trans hA5_d5.le),
     Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 5 P0).trans hB5_d5.le),
     Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le 6 5 P0).trans hB5_d5.le)⟩
  have hP_exp : P = (X 5 - X 4) * (X 6 - X 4) * p56 + (X 5 - X 4) * (p5 + X 4 * p56) +
      (X 6 - X 4) * (p6 + X 4 * p56) + (p0 + X 4 * p5 + X 4 * p6 + X 4 ^ 2 * p56) := by
    rw [hP5, hP5_6, hP0_6]; ring
  -- Evaluate `P`, `pderiv 5 P`, `pderiv 6 P` on `L₇` (setting `X 5 ↦ X 4, X 6 ↦ X 4`):
  let eq456 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 2, X 3, X 4, X 4, X 4]
  have hfix56 : ∀ Q : MvPolynomial (Fin 7) K, Q.degreeOf 5 = 0 → Q.degreeOf 6 = 0 → aeval eq456 Q = Q := fun Q h5 h6 => by
    conv_rhs => rw [← aeval_X_left_apply Q]
    refine aeval_eq_of_vars_subset_oe fun i hi => ?_
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd h5 hi
    · exact absurd h6 hi
  have hL7_to_eq : ∀ Q : MvPolynomial (Fin 7) K,
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) Q = 0 →
      aeval eq456 (aeval Pi1 Q) = 0 := by
    intro Q hQ
    let σ : Fin 3 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 4]
    have h1 := congrArg (aeval σ) hQ
    rw [map_zero, aeval_comp_aeval] at h1
    rw [aeval_comp_aeval]
    have hcomp : (fun i : Fin 7 => aeval eq456 (Pi1 i)) =
        fun i : Fin 7 => aeval σ ((![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) i) := by
      funext i; fin_cases i <;> simp [eq456, Pi1, σ]
    rwa [hcomp]
  have hpd_comm : ∀ (k : Fin 7) (Q : MvPolynomial (Fin 7) K), k ∈ ({4, 5, 6} : Finset (Fin 7)) →
      pderiv k (aeval Pi1 Q) = aeval Pi1 (pderiv k Q) := by
    intro k Q hk
    rw [pderiv_aeval_oe, Finset.sum_eq_single k]
    · have : pderiv k (Pi1 k) = 1 := by fin_cases k <;> simp at hk <;> simp [Pi1, pderiv_X]
      rw [this, mul_one]
    · intro j _ hjk
      have : pderiv k (Pi1 j) = 0 := by fin_cases k <;> simp at hk <;> (fin_cases j <;> simp [Pi1, pderiv_X] at hjk ⊢)
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hev0 : aeval eq456 P = 0 := hL7_to_eq W hW_L7
  have hev5 : aeval eq456 (pderiv 5 P) = 0 := by rw [hpd_comm 5 W (by simp)]; exact hL7_to_eq _ (hW_dL7 5)
  have hev6 : aeval eq456 (pderiv 6 P) = 0 := by rw [hpd_comm 6 W (by simp)]; exact hL7_to_eq _ (hW_dL7 6)
  have hpd5_eq : pderiv (5 : Fin 7) P = X 6 * p56 + p5 := by change P5 = _; exact hP5_6
  have hpd6_eq : pderiv (6 : Fin 7) P = X 5 * p56 + p6 := by
    rw [hP5, hP5_6, hP0_6]
    have h1 : pderiv (6 : Fin 7) p56 = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hp56_d6
    have h2 : pderiv (6 : Fin 7) p5 = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hp5_d6
    have h3 : pderiv (6 : Fin 7) p6 = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hp6_d6
    have h4 : pderiv (6 : Fin 7) p0 = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hp0_d6
    simp [Derivation.leibniz, pderiv_X, h1, h2, h3, h4]
  have hp5_rel : p5 + X 4 * p56 = 0 := by
    rw [hpd5_eq, map_add, map_mul, aeval_X, hfix56 p56 hp_d5.1 hp56_d6, hfix56 p5 hp_d5.2.1 hp5_d6] at hev5
    simp only [eq456, Matrix.cons_val] at hev5; linear_combination hev5
  have hp6_rel : p6 + X 4 * p56 = 0 := by
    rw [hpd6_eq, map_add, map_mul, aeval_X, hfix56 p56 hp_d5.1 hp56_d6, hfix56 p6 hp_d5.2.2.1 hp6_d6] at hev6
    simp only [eq456, Matrix.cons_val] at hev6; linear_combination hev6
  have hp0_rel : p0 + X 4 * p5 + X 4 * p6 + X 4 ^ 2 * p56 = 0 := by
    rw [hP_exp] at hev0
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X,
      hfix56 p56 hp_d5.1 hp56_d6, hfix56 p5 hp_d5.2.1 hp5_d6,
      hfix56 p6 hp_d5.2.2.1 hp6_d6, hfix56 p0 hp_d5.2.2.2 hp0_d6] at hev0
    simp only [eq456, Matrix.cons_val, sub_self, zero_mul, zero_add] at hev0
    exact hev0
  have hP_fac : P = (X 5 - X 4) * (X 6 - X 4) * p56 := by
    rw [hP_exp, hp5_rel, hp6_rel, hp0_rel]; ring
  have hp56_d2 : p56.degreeOf 2 = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 2 P5).trans ((degreeOf_pderiv_le 5 2 P).trans hP_d2.le))
  have hp56_d3 : p56.degreeOf 3 = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 6 3 P5).trans ((degreeOf_pderiv_le 5 3 P).trans hP_d3.le))
  have hp56_d4 : p56.degreeOf 4 = 0 := by
    by_cases h0 : p56 = 0
    · rw [h0, degreeOf_zero]
    · have hX54 : (X 5 - X 4 : MvPolynomial (Fin 7) K) ≠ 0 := fun hz => by
        have := congrArg (fun Q : MvPolynomial (Fin 7) K => Q.coeff (Finsupp.single 4 1)) hz
        simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
      have hX64 : (X 6 - X 4 : MvPolynomial (Fin 7) K) ≠ 0 := fun hz => by
        have := congrArg (fun Q : MvPolynomial (Fin 7) K => Q.coeff (Finsupp.single 4 1)) hz
        simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
      have hd54 : (X 5 - X 4 : MvPolynomial (Fin 7) K).degreeOf 4 = 1 := by
        apply le_antisymm
        · exact (degreeOf_sub_le _ _ _).trans (max_le (by rw [degreeOf_X]; simp) (by rw [degreeOf_X]; simp))
        · have hc : (X 5 - X 4 : MvPolynomial (Fin 7) K).coeff (Finsupp.single 4 1) = -1 := by
            simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ]
          have := le_degreeOf_of_mem_support (4 : Fin 7) (mem_support_iff.mpr (by rw [hc]; exact neg_ne_zero.mpr one_ne_zero))
          simpa using this
      have hd64 : (X 6 - X 4 : MvPolynomial (Fin 7) K).degreeOf 4 = 1 := by
        apply le_antisymm
        · exact (degreeOf_sub_le _ _ _).trans (max_le (by rw [degreeOf_X]; simp) (by rw [degreeOf_X]; simp))
        · have hc : (X 6 - X 4 : MvPolynomial (Fin 7) K).coeff (Finsupp.single 4 1) = -1 := by
            simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ]
          have := le_degreeOf_of_mem_support (4 : Fin 7) (mem_support_iff.mpr (by rw [hc]; exact neg_ne_zero.mpr one_ne_zero))
          simpa using this
      have hdeg := degreeOf_mul_eq (n := (4 : Fin 7)) (mul_ne_zero hX54 hX64) h0
      rw [← hP_fac, degreeOf_mul_eq hX54 hX64, hd54, hd64] at hdeg; omega
  -- Take `pderiv 4 (pderiv 4 P)` to deduce `C κ * aeval Pi1 (pderiv 4 A) = p56`!
  have hpd44_1 : pderiv (4 : Fin 7) (pderiv 4 P) = C 2 * p56 := by
    rw [hP_fac]
    have h0 : pderiv (4 : Fin 7) p56 = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hp56_d4
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, pderiv_X, Pi.single_apply, Fin.reduceEq,
      ↓reduceIte, h0, mul_zero, zero_mul, add_zero, zero_add, zero_sub, neg_mul, one_mul, map_neg,
      map_add, pderiv_C, Derivation.map_one_eq_zero]
    rw [show (C 2 : MvPolynomial (Fin 7) K) = 1 + 1 by rw [map_ofNat]; ring]; ring
  have hpd44_2 : pderiv (4 : Fin 7) (pderiv 4 P) = C 2 * C κ * aeval Pi1 (pderiv 4 A) := by
    have hP_AB : P = aeval Pi1 B + (C κ * X 4 + C c) * aeval Pi1 A := by
      simp only [P, W, map_add, map_mul, aeval_C, aeval_X, Pi1, Matrix.cons_val, MvPolynomial.algebraMap_eq]
    have hB44 : pderiv (4 : Fin 7) (pderiv 4 (aeval Pi1 B)) = 0 := by
      rw [hpd_comm 4 B (by simp), hpd_comm 4 (pderiv 4 B) (by simp),
        pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var 4 (hB_ma 4)).2.1, map_zero]
    have hA44 : pderiv (4 : Fin 7) (pderiv 4 (aeval Pi1 A)) = 0 := by
      rw [hpd_comm 4 A (by simp), hpd_comm 4 (pderiv 4 A) (by simp),
        pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var 4 (hA_ma 4)).2.1, map_zero]
    rw [hP_AB]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
      ↓reduceIte, Derivation.map_one_eq_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      one_mul, hB44, hA44]
    rw [hpd_comm 4 A (by simp), show (C 2 : MvPolynomial (Fin 7) K) = 1 + 1 by rw [map_ofNat]; ring]; ring
  have hκA4 : C κ * aeval Pi1 (pderiv 4 A) = p56 := by
    have h2 : C (2 : K) * (C κ * aeval Pi1 (pderiv 4 A) - p56) = 0 := by
      linear_combination hpd44_2.symm.trans hpd44_1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (C_ne_zero.mpr (by norm_num)))
  exact ⟨p56, hp56_d2, hp56_d3, hp56_d4, hp_d5.1, hp56_d6, hP_fac, hκA4⟩

/-- Commutation of `pderiv i` with `coefficientShift pt`. -/
private theorem pderiv_coefficientShift {L : Type*} [Field L] [Algebra K L]
    (pt : Fin 7 → L) (i : Fin 7) (P : MvPolynomial (Fin 7) K) :
    pderiv i (coefficientShift pt P) = coefficientShift pt (pderiv i P) := by
  have hC : ∀ a : K, coefficientShift pt (C a : MvPolynomial (Fin 7) K) = C (algebraMap K L a) := fun a => by
    simp [coefficientShift, shiftHom]
  have hX : ∀ k : Fin 7, coefficientShift pt (X k : MvPolynomial (Fin 7) K) = X k + C (pt k) := fun k => by
    simp [coefficientShift, shiftHom]
  induction P using MvPolynomial.induction_on with
  | C a => simp [hC, pderiv_C]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f k hf =>
    simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hX, pderiv_C, add_zero, hf]
    by_cases hki : k = i
    · subst hki; rw [pderiv_X_self, pderiv_X_self, map_one]
    · rw [pderiv_X_of_ne hki, pderiv_X_of_ne hki, map_zero]

/-- Evaluating `coefficientShift pt P` at `0` equals `aeval pt P`. -/
private theorem eval_zero_coefficientShift {L : Type*} [Field L] [Algebra K L]
    (pt : Fin 7 → L) (P : MvPolynomial (Fin 7) K) :
    eval 0 (coefficientShift pt P) = aeval pt P := by
  have hC : ∀ a : K, coefficientShift pt (C a : MvPolynomial (Fin 7) K) = C (algebraMap K L a) := fun a => by
    simp [coefficientShift, shiftHom]
  have hX : ∀ k : Fin 7, coefficientShift pt (X k : MvPolynomial (Fin 7) K) = X k + C (pt k) := fun k => by
    simp [coefficientShift, shiftHom]
  induction P using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f k hf =>
    rw [map_mul, map_mul, map_mul, hX, map_add, eval_X, eval_C, Pi.zero_apply, zero_add, aeval_X, hf]

/-- Evaluation at `0` of `pderiv` extracts degree-0, degree-1, and degree-2 coefficients. -/
private theorem eval_zero_eq_coeff_zero {L : Type*} [Field L] (Q : MvPolynomial (Fin 7) L) :
    eval 0 Q = Q.coeff 0 := by
  rw [Q.as_sum, map_sum]
  rw [Finset.sum_eq_single (0 : Fin 7 →₀ ℕ)]
  · simp
  · intro d _ hd0
    have hex : ∃ i, d i ≠ 0 := by
      by_contra hall; push Not at hall; exact hd0 (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]
  · intro h0; simp [notMem_support_iff.mp h0]

private theorem eval_zero_pderiv {L : Type*} [Field L] (j : Fin 7) (Q : MvPolynomial (Fin 7) L) :
    eval 0 (pderiv j Q) = Q.coeff (Finsupp.single j 1) := by
  rw [eval_zero_eq_coeff_zero, coeff_pderiv]; simp

private theorem eval_zero_pderiv2 {L : Type*} [Field L] (i j : Fin 7) (Q : MvPolynomial (Fin 7) L) :
    eval 0 (pderiv i (pderiv j Q)) =
      (if i = j then 2 else 1) * Q.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  rw [eval_zero_eq_coeff_zero, coeff_pderiv, coeff_pderiv]
  by_cases hij : i = j
  · subst hij; simp [add_comm]; ring
  · simp [Finsupp.single_apply, hij, add_comm]

set_option maxHeartbeats 800000 in
/-- **Lemma 121.1 (3)**: at ANY point `pt = lowerLevel7 λ₀ λ₁ λ₂` over a characteristic-zero
field extension `L / K`, `Wshift = coefficientShift pt W` has zero degree-0 and degree-1 parts,
and exact Hessian form
`W₂ = F₁₁ (X 1 - X 3)(X 4 - X 6) + F₁₂ (X 1 - X 3)(X 5 - X 6) + F₂₁ (X 2 - X 3)(X 4 - X 6) +
      F₂₂ (X 2 - X 3)(X 5 - X 6) + w₃(pt) * (X 4 - X 5)(X 4 - X 6)`. -/
private theorem Wshift_hessian_form {L : Type*} [Field L] [CharZero L] [Algebra K L]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) {κ c : K} (hκ : κ ≠ 0)
    (hW_L7 : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
      (const7Free R + (C κ * X 4 + C c) * pivot7Free R) = 0)
    (hW_dL7 : ∀ j : Fin 7,
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
        (pderiv j (const7Free R + (C κ * X 4 + C c) * pivot7Free R)) = 0)
    {w₃ : MvPolynomial (Fin 7) K}
    (hw3_eq : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (const7Free R + (C κ * X 4 + C c) * pivot7Free R) = (X 5 - X 4) * (X 6 - X 4) * w₃)
    (hw3_d4 : w₃.degreeOf 4 = 0)
    (l₀ l₁ l₂ : L) :
    let pt := lowerLevel7 l₀ l₁ l₂
    let W := const7Free R + (C κ * X 4 + C c) * pivot7Free R
    let Wshift := coefficientShift pt W
    homogeneousComponent 0 Wshift = 0 ∧
    homogeneousComponent 1 Wshift = 0 ∧
    ∃ F₁₁ F₁₂ F₂₁ F₂₂ : L,
      homogeneousComponent 2 Wshift =
        C F₁₁ * (X 1 - X 3) * (X 4 - X 6) +
        C F₁₂ * (X 1 - X 3) * (X 5 - X 6) +
        C F₂₁ * (X 2 - X 3) * (X 4 - X 6) +
        C F₂₂ * (X 2 - X 3) * (X 5 - X 6) +
        C (aeval pt w₃) * (X 4 - X 5) * (X 4 - X 6) := by
  intro pt W Wshift
  let L7 : Fin 7 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 1, X 1, X 2, X 2, X 2]
  have hL7_ev : ∀ P : MvPolynomial (Fin 7) K, aeval L7 P = 0 → aeval pt P = 0 := by
    intro P hP
    have h1 := congrArg (aeval (![l₀, l₁, l₂] : Fin 3 → L)) hP
    rw [map_zero, aeval_comp_aeval] at h1
    have hcomp : (fun i : Fin 7 => aeval (![l₀, l₁, l₂] : Fin 3 → L) (L7 i)) = pt := by
      funext i; fin_cases i <;> simp [L7, pt, lowerLevel7]
    rwa [hcomp] at h1
  -- Degree 0 = 0
  have hH0 : homogeneousComponent 0 Wshift = 0 := by
    ext m; rw [coeff_homogeneousComponent]
    change _ = (0 : MvPolynomial (Fin 7) L).coeff m
    by_cases hm : m.degree = 0
    · have hm0 : m = 0 := by
        ext i; by_contra hi
        have : 0 < m.degree := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
        omega
      subst hm0; rw [ite_eq_left_iff.mpr (fun h => absurd hm h), ← eval_zero_eq_coeff_zero,
        eval_zero_coefficientShift, hL7_ev W hW_L7]; rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]; rfl
  -- Degree 1 = 0
  have hH1 : homogeneousComponent 1 Wshift = 0 := by
    ext m; rw [coeff_homogeneousComponent]
    change _ = (0 : MvPolynomial (Fin 7) L).coeff m
    by_cases hm : m.degree = 1
    · have hex : ∃ j : Fin 7, m = Finsupp.single j 1 := by
        have hsum : ∑ i : Fin 7, m i = 1 := by
          rw [← Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
          exact hm
        obtain ⟨j, hj⟩ : ∃ j : Fin 7, m j ≠ 0 := by
          by_contra hall; push Not at hall
          rw [Finset.sum_eq_zero (fun i _ => hall i)] at hsum; omega
        have hj1 : m j = 1 := by
          have hle : m j ≤ ∑ i : Fin 7, m i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        refine ⟨j, Finsupp.ext fun i => ?_⟩
        by_cases hij : i = j
        · subst hij; simp [hj1]
        · have hle : m i + m j ≤ ∑ k : Fin 7, m k := by
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset (Fin 7)))
              (fun _ _ _ => Nat.zero_le _) (f := fun k => m k)
            rwa [Finset.sum_pair hij] at h1
          simp [Finsupp.single_apply, Ne.symm hij]; omega
      obtain ⟨j, rfl⟩ := hex
      rw [ite_eq_left_iff.mpr (fun h => absurd hm h), ← eval_zero_pderiv j Wshift,
        pderiv_coefficientShift, eval_zero_coefficientShift, hL7_ev _ (hW_dL7 j)]; rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]; rfl
  -- Second derivatives `M i j = aeval pt (pderiv i (pderiv j W))`:
  let M : Fin 7 → Fin 7 → L := fun i j => aeval pt (pderiv i (pderiv j W))
  have hM_sym : ∀ i j, M i j = M j i := fun i j => by
    dsimp only [M]; congr 1; ext m; simp only [coeff_pderiv]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [Finsupp.add_apply, Finsupp.single_apply, hij, Ne.symm hij, ↓reduceIte, add_zero, add_right_comm]; ring
  have hM_0 : ∀ j, M 0 j = 0 := fun j => by
    have h := congrArg (pderiv (0 : Fin 3)) (hW_dL7 j)
    rw [map_zero, pderiv_aeval_oe, Finset.sum_eq_single (0 : Fin 7)] at h
    · simp only [L7, Matrix.cons_val_zero, pderiv_X_self, mul_one] at h
      exact hL7_ev _ h
    · intro k _ hk; fin_cases k <;> simp [L7, pderiv_X] at hk ⊢
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hM_123 : ∀ j, M 1 j + M 2 j + M 3 j = 0 := fun j => by
    have h := congrArg (pderiv (1 : Fin 3)) (hW_dL7 j)
    rw [map_zero, pderiv_aeval_oe] at h
    have hsum : ∑ i : Fin 7, aeval L7 (pderiv i (pderiv j W)) * pderiv (1 : Fin 3) (L7 i) =
        aeval L7 (pderiv 1 (pderiv j W) + pderiv 2 (pderiv j W) + pderiv 3 (pderiv j W)) := by
      simp [Fin.sum_univ_seven, L7, pderiv_X, map_add]
    rw [hsum] at h
    have := hL7_ev _ h
    simpa [M, map_add] using this
  have hM_456 : ∀ j, M 4 j + M 5 j + M 6 j = 0 := fun j => by
    have h := congrArg (pderiv (2 : Fin 3)) (hW_dL7 j)
    rw [map_zero, pderiv_aeval_oe] at h
    have hsum : ∑ i : Fin 7, aeval L7 (pderiv i (pderiv j W)) * pderiv (2 : Fin 3) (L7 i) =
        aeval L7 (pderiv 4 (pderiv j W) + pderiv 5 (pderiv j W) + pderiv 6 (pderiv j W)) := by
      simp [Fin.sum_univ_seven, L7, pderiv_X, map_add]
    rw [hsum] at h
    have := hL7_ev _ h
    simpa [M, map_add] using this
  have hM_diag : ∀ j : Fin 7, j ≠ 4 → M j j = 0 := fun j hj => by
    have hW_j : W.degreeOf j ≤ 1 := by
      refine (degreeOf_add_le _ _ _).trans (max_le (polyMA_const7Free hR j) ((degreeOf_mul_le _ _ _).trans ?_))
      have hd : (C κ * X (4 : Fin 7) + C c : MvPolynomial (Fin 7) K).degreeOf j = 0 := Nat.eq_zero_of_le_zero <|
        (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp [hj])) (by rw [degreeOf_C]))
      rw [hd, zero_add]; exact polyMA_pivot7Free hR j
    have h0 : pderiv j (pderiv j W) = 0 := pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var j hW_j).2.1
    simp [M, h0]
  have hM_44 : M 4 4 = 2 * aeval pt w₃ := by
    let Pi1 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 1, X 4, X 5, X 6]
    have hpd4_Pi : ∀ Q : MvPolynomial (Fin 7) K, pderiv (4 : Fin 7) (aeval Pi1 Q) = aeval Pi1 (pderiv 4 Q) := fun Q => by
      rw [pderiv_aeval_oe, Finset.sum_eq_single (4 : Fin 7)]
      · simp [Pi1, pderiv_X]
      · intro k _ hk; fin_cases k <;> simp [Pi1, pderiv_X] at hk ⊢
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have h1 := congrArg (fun Q => pderiv (4 : Fin 7) (pderiv 4 Q)) hw3_eq
    rw [hpd4_Pi, hpd4_Pi] at h1
    have h0 : pderiv (4 : Fin 7) w₃ = 0 := pderiv_eq_zero_of_degreeOf_eq_zero hw3_d4
    have h2 : pderiv (4 : Fin 7) (pderiv 4 ((X 5 - X 4) * (X 6 - X 4) * w₃)) = C 2 * w₃ := by
      simp only [Derivation.leibniz, smul_eq_mul, map_sub, pderiv_X, Pi.single_apply, Fin.reduceEq,
        ↓reduceIte, h0, mul_zero, zero_mul, add_zero, zero_add, zero_sub, neg_mul, one_mul, map_neg,
        map_add, pderiv_C, Derivation.map_one_eq_zero]
      rw [show (C 2 : MvPolynomial (Fin 7) K) = 1 + 1 by rw [map_ofNat]; ring]; ring
    rw [h2] at h1
    have hev := congrArg (aeval pt) h1
    rw [aeval_comp_aeval] at hev
    have hcomp : (fun i : Fin 7 => aeval pt (Pi1 i)) = pt := by funext i; fin_cases i <;> simp [Pi1, pt, lowerLevel7]
    rw [hcomp, map_mul, aeval_C, map_ofNat] at hev
    exact hev
  -- Solve all `M i j` in terms of `F₁₁ = M 1 4, F₁₂ = M 1 5, F₂₁ = M 2 4, F₂₂ = M 2 5` and `w = aeval pt w₃`:
  set F₁₁ := M 1 4; set F₁₂ := M 1 5; set F₂₁ := M 2 4; set F₂₂ := M 2 5
  set w := aeval pt w₃
  have hM12 : M 1 2 = 0 := by
    have a := hM_123 1; have b := hM_123 2; have c := hM_123 3
    rw [hM_diag 1 (by decide), hM_sym 2 1, hM_sym 3 1] at a
    rw [hM_diag 2 (by decide), hM_sym 3 2] at b
    rw [hM_diag 3 (by decide)] at c
    have h2 : (2 : L) * M 1 2 = 0 := by linear_combination a + b - c
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hM13 : M 1 3 = 0 := by
    have a := hM_123 1; rw [hM_diag 1 (by decide), hM_sym 2 1, hM_sym 3 1, hM12] at a; linear_combination a
  have hM23 : M 2 3 = 0 := by
    have b := hM_123 2; rw [hM_diag 2 (by decide), hM_sym 3 2, hM12] at b; linear_combination b
  have hM45 : M 4 5 = -w := by
    have a := hM_456 4; have b := hM_456 5; have c := hM_456 6
    rw [hM_44, hM_sym 5 4, hM_sym 6 4] at a
    rw [hM_diag 5 (by decide), hM_sym 6 5] at b
    rw [hM_diag 6 (by decide)] at c
    have h2 : (2 : L) * (M 4 5 + w) = 0 := by linear_combination a + b - c
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hM46 : M 4 6 = -w := by
    have a := hM_456 4; rw [hM_44, hM_sym 5 4, hM_sym 6 4, hM45] at a; linear_combination a
  have hM56 : M 5 6 = w := by
    have b := hM_456 5; rw [hM_diag 5 (by decide), hM_sym 6 5, hM45] at b; linear_combination b
  have hM16 : M 1 6 = -F₁₁ - F₁₂ := by
    have h := hM_456 1; rw [hM_sym 4 1, hM_sym 5 1, hM_sym 6 1] at h; linear_combination h
  have hM26 : M 2 6 = -F₂₁ - F₂₂ := by
    have h := hM_456 2; rw [hM_sym 4 2, hM_sym 5 2, hM_sym 6 2] at h; linear_combination h
  have hM34 : M 3 4 = -F₁₁ - F₂₁ := by
    have h := hM_123 4; linear_combination h
  have hM35 : M 3 5 = -F₁₂ - F₂₂ := by
    have h := hM_123 5; linear_combination h
  have hM36 : M 3 6 = F₁₁ + F₁₂ + F₂₁ + F₂₂ := by
    have h := hM_123 6; linear_combination h - hM16 - hM26
  refine ⟨hH0, hH1, F₁₁, F₁₂, F₂₁, F₂₂, ?_⟩
  set tgt : MvPolynomial (Fin 7) L :=
    C F₁₁ * (X 1 - X 3) * (X 4 - X 6) + C F₁₂ * (X 1 - X 3) * (X 5 - X 6) +
    C F₂₁ * (X 2 - X 3) * (X 4 - X 6) + C F₂₂ * (X 2 - X 3) * (X 5 - X 6) +
    C w * (X 4 - X 5) * (X 4 - X 6)
  have htgt_hom : tgt.IsHomogeneous 2 := by
    have hlin : ∀ a b : Fin 7, (X a - X b : MvPolynomial (Fin 7) L).IsHomogeneous 1 := fun a b =>
      (isHomogeneous_X L a).sub (isHomogeneous_X L b)
    have hterm : ∀ (c0 : L) (a b d e : Fin 7),
        (C c0 * (X a - X b) * (X d - X e) : MvPolynomial (Fin 7) L).IsHomogeneous 2 := fun c0 a b d e => by
      simpa using ((isHomogeneous_C (Fin 7) c0).mul (hlin a b)).mul (hlin d e)
    exact (((hterm F₁₁ 1 3 4 6).add (hterm F₁₂ 1 3 5 6)).add (hterm F₂₁ 2 3 4 6)).add
      (hterm F₂₂ 2 3 5 6) |>.add (hterm w 4 5 4 6)
  -- Compare coefficients of `homogeneousComponent 2 Wshift` and `tgt`:
  -- Any `m` of degree 2 has `m = Finsupp.single i 1 + Finsupp.single j 1` for some `i, j : Fin 7`!
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : m.degree = 2
  · rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]
    have hex : ∃ i j : Fin 7, m = Finsupp.single i 1 + Finsupp.single j 1 := by
      have hsum : ∑ k : Fin 7, m k = 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
        exact hm
      obtain ⟨i, hi⟩ : ∃ i : Fin 7, m i ≠ 0 := by
        by_contra hall; push Not at hall
        rw [Finset.sum_eq_zero (fun k _ => hall k)] at hsum; omega
      let m' := m - Finsupp.single i 1
      have hsum' : ∑ k : Fin 7, m' k = 1 := by
        have h1 : ∑ k : Fin 7, (m' k + (Finsupp.single i 1 : Fin 7 →₀ ℕ) k) = ∑ k : Fin 7, m k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hki : k = i
          · subst hki; simp [m']; omega
          · simp [m', Finsupp.single_apply, Ne.symm hki]
        rw [Finset.sum_add_distrib, hsum] at h1
        have hsing : ∑ k : Fin 7, (Finsupp.single i (1 : ℕ) : Fin 7 →₀ ℕ) k = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hbi; simp [Finsupp.single_apply, Ne.symm hbi]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        omega
      obtain ⟨j, hj⟩ : ∃ j : Fin 7, m' j ≠ 0 := by
        by_contra hall; push Not at hall
        rw [Finset.sum_eq_zero (fun k _ => hall k)] at hsum'; omega
      refine ⟨i, j, Finsupp.ext fun k => ?_⟩
      have hmj : m' j = 1 := by
        have := Finset.single_le_sum (f := fun k => m' k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      have hmk0 : ∀ k, k ≠ j → m' k = 0 := fun k hkj => by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k, j} : Finset (Fin 7)))
          (fun _ _ _ => Nat.zero_le _) (f := fun x => m' x)
        rw [Finset.sum_pair hkj] at h1; omega
      by_cases hkj : k = j
      · subst hkj; by_cases hki : k = i
        · subst hki; simp [m'] at hmj ⊢; omega
        · simp [m', Finsupp.single_apply, Ne.symm hki] at hmj ⊢; exact hmj
      · have h0 := hmk0 k hkj
        by_cases hki : k = i
        · subst hki; simp [m', Finsupp.single_apply, Ne.symm hkj] at h0 ⊢; omega
        · simp [m', Finsupp.single_apply, Ne.symm hki, Ne.symm hkj] at h0 ⊢; exact h0
    obtain ⟨i, j, rfl⟩ := hex
    -- Compare `(if i = j then 2 else 1) * coeff (single i 1 + single j 1)` on both sides via `eval_zero_pderiv2`!
    have hcoeff_eq : (if i = j then (2 : L) else 1) * Wshift.coeff (Finsupp.single i 1 + Finsupp.single j 1) =
        (if i = j then (2 : L) else 1) * tgt.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
      rw [← eval_zero_pderiv2 i j Wshift, ← eval_zero_pderiv2 i j tgt,
        pderiv_coefficientShift, pderiv_coefficientShift, eval_zero_coefficientShift]
      change M i j = eval 0 (pderiv i (pderiv j tgt))
      have hle_eq : ∀ a b : Fin 7, a ≤ b → M a b = eval 0 (pderiv a (pderiv b tgt)) := by
        intro a b hab
        have hpd_pair : ∀ (c0 : L) (u1 u2 u3 u4 : Fin 7),
            eval 0 (pderiv a (pderiv b (C c0 * (X u1 - X u2) * (X u3 - X u4) : MvPolynomial (Fin 7) L))) =
              c0 * (((if u1 = a then (1 : L) else 0) - (if u2 = a then 1 else 0)) *
                    ((if u3 = b then 1 else 0) - (if u4 = b then 1 else 0)) +
                    ((if u1 = b then 1 else 0) - (if u2 = b then 1 else 0)) *
                    ((if u3 = a then 1 else 0) - (if u4 = a then 1 else 0))) := fun c0 u1 u2 u3 u4 => by
          simp only [Derivation.leibniz, smul_eq_mul, map_sub, pderiv_C, pderiv_X, Pi.single_apply,
            map_add, eval_mul, eval_add, eval_sub, eval_C, eval_X, Pi.zero_apply,
            mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
          have h1 : ∀ x y : Fin 7, eval 0 (if y = x then (1 : MvPolynomial (Fin 7) L) else 0) = if y = x then 1 else 0 := fun x y => by
            split_ifs <;> simp
          have h2 : ∀ x y z : Fin 7, pderiv z (if y = x then (1 : MvPolynomial (Fin 7) L) else 0) = 0 := fun x y z => by
            split_ifs <;> simp
          simp only [h1, h2, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
          ring
        have htgt_val : eval 0 (pderiv a (pderiv b tgt)) =
            F₁₁ * (((if (1 : Fin 7) = a then 1 else 0) - (if (3 : Fin 7) = a then 1 else 0)) *
                   ((if (4 : Fin 7) = b then 1 else 0) - (if (6 : Fin 7) = b then 1 else 0)) +
                   ((if (1 : Fin 7) = b then 1 else 0) - (if (3 : Fin 7) = b then 1 else 0)) *
                   ((if (4 : Fin 7) = a then 1 else 0) - (if (6 : Fin 7) = a then 1 else 0))) +
            F₁₂ * (((if (1 : Fin 7) = a then 1 else 0) - (if (3 : Fin 7) = a then 1 else 0)) *
                   ((if (5 : Fin 7) = b then 1 else 0) - (if (6 : Fin 7) = b then 1 else 0)) +
                   ((if (1 : Fin 7) = b then 1 else 0) - (if (3 : Fin 7) = b then 1 else 0)) *
                   ((if (5 : Fin 7) = a then 1 else 0) - (if (6 : Fin 7) = a then 1 else 0))) +
            F₂₁ * (((if (2 : Fin 7) = a then 1 else 0) - (if (3 : Fin 7) = a then 1 else 0)) *
                   ((if (4 : Fin 7) = b then 1 else 0) - (if (6 : Fin 7) = b then 1 else 0)) +
                   ((if (2 : Fin 7) = b then 1 else 0) - (if (3 : Fin 7) = b then 1 else 0)) *
                   ((if (4 : Fin 7) = a then 1 else 0) - (if (6 : Fin 7) = a then 1 else 0))) +
            F₂₂ * (((if (2 : Fin 7) = a then 1 else 0) - (if (3 : Fin 7) = a then 1 else 0)) *
                   ((if (5 : Fin 7) = b then 1 else 0) - (if (6 : Fin 7) = b then 1 else 0)) +
                   ((if (2 : Fin 7) = b then 1 else 0) - (if (3 : Fin 7) = b then 1 else 0)) *
                   ((if (5 : Fin 7) = a then 1 else 0) - (if (6 : Fin 7) = a then 1 else 0))) +
            w * (((if (4 : Fin 7) = a then 1 else 0) - (if (5 : Fin 7) = a then 1 else 0)) *
                 ((if (4 : Fin 7) = b then 1 else 0) - (if (6 : Fin 7) = b then 1 else 0)) +
                 ((if (4 : Fin 7) = b then 1 else 0) - (if (5 : Fin 7) = b then 1 else 0)) *
                 ((if (4 : Fin 7) = a then 1 else 0) - (if (6 : Fin 7) = a then 1 else 0))) := by
          simp only [tgt, map_add, hpd_pair]
        rw [htgt_val]
        have hf0 : (⟨0, by decide⟩ : Fin 7) = 0 := rfl
        have hf1 : (⟨1, by decide⟩ : Fin 7) = 1 := rfl
        have hf2 : (⟨2, by decide⟩ : Fin 7) = 2 := rfl
        have hf3 : (⟨3, by decide⟩ : Fin 7) = 3 := rfl
        have hf4 : (⟨4, by decide⟩ : Fin 7) = 4 := rfl
        have hf5 : (⟨5, by decide⟩ : Fin 7) = 5 := rfl
        have hf6 : (⟨6, by decide⟩ : Fin 7) = 6 := rfl
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd hab (by decide)
          | (simp only [hf0, hf1, hf2, hf3, hf4, hf5, hf6, Fin.reduceEq, ↓reduceIte,
              hM_0, hM_44, hM12, hM13, hM23, hM45, hM46, hM56, hM16, hM26, hM34, hM35, hM36];
             try rw [hM_diag _ (by decide)];
             ring)
      rcases le_total i j with hij | hji
      · exact hle_eq i j hij
      · have hcomm : pderiv i (pderiv j tgt) = pderiv j (pderiv i tgt) := by
          ext m; simp only [coeff_pderiv]
          by_cases hij' : i = j
          · subst hij'; rfl
          · simp only [Finsupp.add_apply, Finsupp.single_apply, hij', Ne.symm hij', ↓reduceIte, add_zero, add_right_comm]; ring
        rw [hM_sym i j, hcomm]; exact hle_eq j i hji
    have hne : (if i = j then (2 : L) else 1) ≠ 0 := by split_ifs <;> norm_num
    exact mul_left_cancel₀ hne hcoeff_eq
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
    by_contra hne
    exact hm (by simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, smul_eq_mul, mul_one] using htgt_hom (Ne.symm hne))

/-- **Lemma 121.1 (4)**: at `b = upperLevel7 p q (κ q + c)` on `M_γ`, `Ashift = coefficientShift b A`
has `homog 0 = 0`, `homog 1 = ∑_{i=1}^6 C (α i) * X i`, `α 1 + α 2 + α 3 + κ * (α 4 + α 5 + α 6) = 0`,
and `κ * α 4 = aeval b w₃`. -/
private theorem Ashift_linear_form_on_Mg {L : Type*} [Field L] [CharZero L] [Algebra K L]
    {R : MvPolynomial (Fin 8) K} {κ c : K}
    (hA_Mg : aeval (![X 0, X 1, X 1, X 1, C κ * X 1 + C c, C κ * X 1 + C c, C κ * X 1 + C c] :
      Fin 7 → MvPolynomial (Fin 2) K) (pivot7Free R) = 0)
    {w₃ : MvPolynomial (Fin 7) K}
    (hκA4 : C κ * aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pderiv 4 (pivot7Free R)) = w₃)
    (p q : L) :
    let κL : L := algebraMap K L κ
    let cL : L := algebraMap K L c
    let b := upperLevel7 p q (κL * q + cL)
    let Ashift := coefficientShift b (pivot7Free R)
    let α : Fin 7 → L := fun i => aeval b (pderiv i (pivot7Free R))
    homogeneousComponent 0 Ashift = 0 ∧
    homogeneousComponent 1 Ashift =
      C (α 1) * X 1 + C (α 2) * X 2 + C (α 3) * X 3 +
      C (α 4) * X 4 + C (α 5) * X 5 + C (α 6) * X 6 ∧
    α 0 = 0 ∧
    α 1 + α 2 + α 3 + κL * (α 4 + α 5 + α 6) = 0 ∧
    κL * α 4 = aeval b w₃ := by
  intro κL cL b Ashift α
  let Mg : Fin 7 → MvPolynomial (Fin 2) K :=
    ![X 0, X 1, X 1, X 1, C κ * X 1 + C c, C κ * X 1 + C c, C κ * X 1 + C c]
  have hMg_ev : ∀ P : MvPolynomial (Fin 7) K, aeval Mg P = 0 → aeval b P = 0 := by
    intro P hP
    have h1 := congrArg (aeval (![p, q] : Fin 2 → L)) hP
    rw [map_zero, aeval_comp_aeval] at h1
    have hcomp : (fun i : Fin 7 => aeval (![p, q] : Fin 2 → L) (Mg i)) = b := by
      funext i; fin_cases i <;> simp [Mg, b, upperLevel7, κL, cL]
    rwa [hcomp] at h1
  have hα0 : α 0 = 0 := by
    have h := congrArg (pderiv (0 : Fin 2)) hA_Mg
    rw [map_zero, pderiv_aeval_oe, Finset.sum_eq_single (0 : Fin 7)] at h
    · simp only [Mg, Matrix.cons_val_zero, pderiv_X_self, mul_one] at h
      exact hMg_ev _ h
    · intro k _ hk; fin_cases k <;> simp [Mg, pderiv_X, pderiv_C] at hk ⊢
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hα_sum : α 1 + α 2 + α 3 + κL * (α 4 + α 5 + α 6) = 0 := by
    have h := congrArg (pderiv (1 : Fin 2)) hA_Mg
    rw [map_zero, pderiv_aeval_oe] at h
    have hsum : ∑ i : Fin 7, aeval Mg (pderiv i (pivot7Free R)) * pderiv (1 : Fin 2) (Mg i) =
        aeval Mg (pderiv 1 (pivot7Free R) + pderiv 2 (pivot7Free R) + pderiv 3 (pivot7Free R) +
          C κ * (pderiv 4 (pivot7Free R) + pderiv 5 (pivot7Free R) + pderiv 6 (pivot7Free R))) := by
      simp [Fin.sum_univ_seven, Mg, pderiv_X, pderiv_C, Derivation.leibniz, map_add, map_mul]; ring
    rw [hsum] at h
    have := hMg_ev _ h
    simpa [α, κL, map_add, map_mul] using this
  have hκ4 : κL * α 4 = aeval b w₃ := by
    have hev := congrArg (aeval b) hκA4
    rw [map_mul, aeval_C, aeval_comp_aeval] at hev
    have hcomp : (fun i : Fin 7 => aeval b ((![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) = b := by
      funext i; fin_cases i <;> simp [b, upperLevel7]
    rwa [hcomp] at hev
  have hH0 : homogeneousComponent 0 Ashift = 0 := by
    ext m; rw [coeff_homogeneousComponent]
    change _ = (0 : MvPolynomial (Fin 7) L).coeff m
    by_cases hm : m.degree = 0
    · have hm0 : m = 0 := by
        ext i; by_contra hi
        have : 0 < m.degree := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
        omega
      subst hm0; rw [ite_eq_left_iff.mpr (fun h => absurd hm h), ← eval_zero_eq_coeff_zero,
        eval_zero_coefficientShift, hMg_ev _ hA_Mg]; rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]; rfl
  have hH1 : homogeneousComponent 1 Ashift =
      C (α 1) * X 1 + C (α 2) * X 2 + C (α 3) * X 3 +
      C (α 4) * X 4 + C (α 5) * X 5 + C (α 6) * X 6 := by
    set lin : MvPolynomial (Fin 7) L :=
      C (α 1) * X 1 + C (α 2) * X 2 + C (α 3) * X 3 +
      C (α 4) * X 4 + C (α 5) * X 5 + C (α 6) * X 6
    have hlin_hom : lin.IsHomogeneous 1 := by
      have ht : ∀ (c0 : L) (k : Fin 7), (C c0 * X k : MvPolynomial (Fin 7) L).IsHomogeneous 1 := fun c0 k => by
        simpa using (isHomogeneous_C (Fin 7) c0).mul (isHomogeneous_X L k)
      exact (((((ht (α 1) 1).add (ht (α 2) 2)).add (ht (α 3) 3)).add (ht (α 4) 4)).add (ht (α 5) 5)).add (ht (α 6) 6)
    ext m; rw [coeff_homogeneousComponent]
    by_cases hm : m.degree = 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]
      have hex : ∃ j : Fin 7, m = Finsupp.single j 1 := by
        have hsum : ∑ i : Fin 7, m i = 1 := by
          rw [← Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
          exact hm
        obtain ⟨j, hj⟩ : ∃ j : Fin 7, m j ≠ 0 := by
          by_contra hall; push Not at hall
          rw [Finset.sum_eq_zero (fun i _ => hall i)] at hsum; omega
        have hj1 : m j = 1 := by
          have := Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        refine ⟨j, Finsupp.ext fun i => ?_⟩
        by_cases hij : i = j
        · subst hij; simp [hj1]
        · have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset (Fin 7)))
            (fun _ _ _ => Nat.zero_le _) (f := fun k => m k)
          rw [Finset.sum_pair hij] at h1; simp [Finsupp.single_apply, Ne.symm hij]; omega
      obtain ⟨j, rfl⟩ := hex
      rw [← eval_zero_pderiv j Ashift, ← eval_zero_pderiv j lin,
        pderiv_coefficientShift, eval_zero_coefficientShift]
      change α j = eval 0 (pderiv j lin)
      fin_cases j <;> simp [lin, Derivation.leibniz, pderiv_X, pderiv_C, hα0]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
      by_contra hne
      exact hm (by simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, smul_eq_mul, mul_one] using hlin_hom (Ne.symm hne))
  exact ⟨hH0, hH1, hα0, hα_sum, hκ4⟩

end Lemma1211

/-! ## Section 4: Lemma 121.2 (First-Order Classification `(W-a)` vs `(W-b)`) & PowerSeries Taylor -/

section Lemma1212

set_option maxHeartbeats 600000 in
/-- **Lemma 121.2 (pure algebraic core)**: given `κ ≠ 0`, `α₄ ≠ 0`,
`α₁ + α₂ + α₃ + κ * (α₄ + α₅ + α₆) = 0`, and the first-order cross identities at `v⁰` and `v²`
against `v³`, either `(W-a)` or `(W-b)` holds. -/
private theorem edge_first_order_dichotomy {L : Type*} [Field L] [CharZero L]
    {κ α₁ α₂ α₃ α₄ α₅ α₆ F₁₁ F₁₂ F₂₁ F₂₂ : L}
    (hκ : κ ≠ 0) (hα₄ : α₄ ≠ 0)
    (hsum : α₁ + α₂ + α₃ + κ * (α₄ + α₅ + α₆) = 0)
    (h0 :
      let αP : MvPolynomial (Fin 7) L :=
        C α₁ * X 1 + C α₂ * X 2 + C α₃ * X 3 + C α₄ * X 4 + C α₅ * X 5 + C α₆ * X 6
      let W2P : MvPolynomial (Fin 7) L :=
        C F₁₁ * (X 1 - X 3) * (X 4 - X 6) + C F₁₂ * (X 1 - X 3) * (X 5 - X 6) +
        C F₂₁ * (X 2 - X 3) * (X 4 - X 6) + C F₂₂ * (X 2 - X 3) * (X 5 - X 6) +
        C (κ * α₄) * (X 4 - X 5) * (X 4 - X 6)
      let v0 : Fin 7 → SrcPoly L := ![X 0, X 4, X 5, X 6, C κ * X 4, C κ * X 4, C κ * X 5]
      let v3 : Fin 7 → SrcPoly L := ![X 3, X 6, X 8, X 9, C κ * X 4, C κ * X 5, C κ * X 7]
      aeval v0 αP * aeval v3 W2P = aeval v3 αP * aeval v0 W2P)
    (h2 :
      let αP : MvPolynomial (Fin 7) L :=
        C α₁ * X 1 + C α₂ * X 2 + C α₃ * X 3 + C α₄ * X 4 + C α₅ * X 5 + C α₆ * X 6
      let W2P : MvPolynomial (Fin 7) L :=
        C F₁₁ * (X 1 - X 3) * (X 4 - X 6) + C F₁₂ * (X 1 - X 3) * (X 5 - X 6) +
        C F₂₁ * (X 2 - X 3) * (X 4 - X 6) + C F₂₂ * (X 2 - X 3) * (X 5 - X 6) +
        C (κ * α₄) * (X 4 - X 5) * (X 4 - X 6)
      let v2 : Fin 7 → SrcPoly L := ![X 2, X 5, X 7, X 9, C κ * X 4, C κ * X 5, C κ * X 7]
      let v3 : Fin 7 → SrcPoly L := ![X 3, X 6, X 8, X 9, C κ * X 4, C κ * X 5, C κ * X 7]
      aeval v2 αP * aeval v3 W2P = aeval v3 αP * aeval v2 W2P) :
    -- (W-a):
    (α₁ = 0 ∧ α₂ = 0 ∧ α₃ = 0 ∧ α₅ = -α₄ ∧ α₆ = 0 ∧
      F₁₁ = 0 ∧ F₁₂ = 0 ∧ F₂₁ = 0 ∧ F₂₂ = 0) ∨
    -- (W-b):
    (α₁ = -κ * α₄ ∧ α₂ = κ * α₄ ∧ α₃ = 0 ∧ α₅ = 0 ∧ α₆ = -α₄ ∧
      F₁₁ = -(κ ^ 2 * α₄) ∧ F₁₂ = κ ^ 2 * α₄ ∧ F₂₁ = κ ^ 2 * α₄ ∧ F₂₂ = -(κ ^ 2 * α₄)) := by
  have hev0 : ∀ z4 z5 z6 z7 z8 z9 : L,
      (α₁ * z4 + α₂ * z5 + α₃ * z6 + α₄ * (κ * z4) + α₅ * (κ * z4) + α₆ * (κ * z5)) *
        (F₁₁ * (z6 - z9) * (κ * z4 - κ * z7) + F₁₂ * (z6 - z9) * (κ * z5 - κ * z7) +
         F₂₁ * (z8 - z9) * (κ * z4 - κ * z7) + F₂₂ * (z8 - z9) * (κ * z5 - κ * z7) +
         κ * α₄ * (κ * z4 - κ * z5) * (κ * z4 - κ * z7)) =
      (α₁ * z6 + α₂ * z8 + α₃ * z9 + α₄ * (κ * z4) + α₅ * (κ * z5) + α₆ * (κ * z7)) *
        (F₁₁ * (z4 - z6) * (κ * z4 - κ * z5) + F₁₂ * (z4 - z6) * (κ * z4 - κ * z5) +
         F₂₁ * (z5 - z6) * (κ * z4 - κ * z5) + F₂₂ * (z5 - z6) * (κ * z4 - κ * z5) +
         κ * α₄ * (κ * z4 - κ * z4) * (κ * z4 - κ * z5)) := fun z4 z5 z6 z7 z8 z9 => by
    have h := congrArg (MvPolynomial.eval ![0, 0, 0, 0, z4, z5, z6, z7, z8, z9]) h0
    simpa only [map_mul, map_add, map_sub, aeval_X, aeval_C, eval_X, eval_C,
      MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] using h
  have hev2 : ∀ z4 z5 z6 z7 z8 z9 : L,
      (α₁ * z5 + α₂ * z7 + α₃ * z9 + α₄ * (κ * z4) + α₅ * (κ * z5) + α₆ * (κ * z7)) *
        (F₁₁ * (z6 - z9) * (κ * z4 - κ * z7) + F₁₂ * (z6 - z9) * (κ * z5 - κ * z7) +
         F₂₁ * (z8 - z9) * (κ * z4 - κ * z7) + F₂₂ * (z8 - z9) * (κ * z5 - κ * z7) +
         κ * α₄ * (κ * z4 - κ * z5) * (κ * z4 - κ * z7)) =
      (α₁ * z6 + α₂ * z8 + α₃ * z9 + α₄ * (κ * z4) + α₅ * (κ * z5) + α₆ * (κ * z7)) *
        (F₁₁ * (z5 - z9) * (κ * z4 - κ * z7) + F₁₂ * (z5 - z9) * (κ * z5 - κ * z7) +
         F₂₁ * (z7 - z9) * (κ * z4 - κ * z7) + F₂₂ * (z7 - z9) * (κ * z5 - κ * z7) +
         κ * α₄ * (κ * z4 - κ * z5) * (κ * z4 - κ * z7)) := fun z4 z5 z6 z7 z8 z9 => by
    have h := congrArg (MvPolynomial.eval ![0, 0, 0, 0, z4, z5, z6, z7, z8, z9]) h2
    simpa only [map_mul, map_add, map_sub, aeval_X, aeval_C, eval_X, eval_C,
      MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] using h
  -- 1) `X 4 = 1, X 6 = 1` in `h2` ⇒ `F₁₁ = κ * α₁`
  have hF11 : F₁₁ = κ * α₁ := by
    have h := hev2 1 0 1 0 0 0
    have hmul : (κ ^ 2 * α₄) * (F₁₁ - κ * α₁) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hκ) hα₄))
  -- 2) `X 4 = 1, X 8 = 1` in `h2` ⇒ `F₂₁ = κ * α₂`
  have hF21 : F₂₁ = κ * α₂ := by
    have h := hev2 1 0 0 0 1 0
    have hmul : (κ ^ 2 * α₄) * (F₂₁ - κ * α₂) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hκ) hα₄))
  -- 3) `X 4 = 1` in `h0` ⇒ `F₁₂ = κ^2 * (α₄ + α₅)`
  have hF12 : F₁₂ = κ ^ 2 * (α₄ + α₅) := by
    have h := hev0 1 0 0 0 0 0
    have hmul : (κ ^ 2 * α₄) * (F₁₂ - κ ^ 2 * (α₄ + α₅)) = 0 := by
      linear_combination -h - κ ^ 2 * α₄ * hF11
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hκ) hα₄))
  -- 4) `X 5 = 1` in `h2` ⇒ `α₅ = 0 ∨ α₅ = -α₄`
  have hα5_dich : α₅ = 0 ∨ α₅ = -α₄ := by
    have h := hev2 0 1 0 0 0 0
    have hmul : κ ^ 4 * (α₅ * (α₄ + α₅)) = 0 := by
      linear_combination -h - κ ^ 2 * α₅ * hF12
    have hprod := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hκ)
    rcases mul_eq_zero.mp hprod with h0' | h1'
    · exact Or.inl h0'
    · exact Or.inr (eq_neg_of_add_eq_zero_right h1')
  -- 5) `X 4 = 1, X 6 = ±1` in `h0` ⇒ `κ * α₃ + (F₁₁ + F₁₂ + F₂₁ + F₂₂) = 0`
  have hFsum_rel : κ * α₃ + (F₁₁ + F₁₂ + F₂₁ + F₂₂) = 0 := by
    have hp := hev0 1 0 1 0 0 0
    have hm := hev0 1 0 (-1) 0 0 0
    have hmul' : (2 * κ ^ 2 * α₄) * (κ * α₃ + (F₁₁ + F₁₂ + F₂₁ + F₂₂)) = 0 := by
      rw [hF11, hF12] at hp hm ⊢
      linear_combination hp - hm
    exact (mul_eq_zero.mp hmul').resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hκ)) hα₄)
  -- 6) `X 4 = 1, X 5 = 1, X 9 = 1` in `h0` ⇒ `α₃ = 0` and `F₁₁ + F₁₂ + F₂₁ + F₂₂ = 0`
  have hα3 : α₃ = 0 := by
    have h := hev0 1 1 0 0 0 1
    have hmul : κ ^ 2 * α₃ ^ 2 = 0 := by
      linear_combination -h + α₃ * κ * hFsum_rel - κ * (F₁₁ + F₁₂ + F₂₁ + F₂₂) * hsum
    have hsq := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hκ)
    exact eq_zero_of_pow_eq_zero hsq
  have hF22 : F₂₂ = -(F₁₁ + F₁₂ + F₂₁) := by
    rw [hα3, mul_zero, zero_add] at hFsum_rel; linear_combination hFsum_rel
  -- 7) Split on `α₅ = -α₄` (`W-a`) vs `α₅ = 0` (`W-b`)!
  rcases hα5_dich with hα5 | hα5
  · -- Branch (W-b): `α₅ = 0`
    have hα1 : α₁ = -(κ * α₄) := by
      have h := hev2 1 1 0 0 0 0
      rw [hF11, hF12, hα5] at h
      have hmul : (κ ^ 3 * α₄) * (α₁ + κ * α₄) = 0 := by linear_combination -h
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 3 hκ) hα₄))
    have hα2 : α₂ = -(κ * α₆) := by
      rw [hα1, hα3, hα5] at hsum; linear_combination hsum
    have hα6 : α₆ = -α₄ := by
      have h := hev2 0 1 0 1 0 0
      rw [hF11, hF12, hF21, hF22, hα1, hα2, hα3, hα5] at h
      have hmul : κ ^ 4 * (α₄ + α₆) ^ 2 = 0 := by linear_combination -h
      exact eq_neg_of_add_eq_zero_right (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hκ)))
    right
    refine ⟨by linear_combination hα1, by rw [hα2, hα6]; ring, hα3, hα5, hα6,
      by rw [hF11, hα1]; ring, by rw [hF12, hα5]; ring,
      by rw [hF21, hα2, hα6]; ring, by rw [hF22, hF11, hF12, hF21, hα1, hα2, hα5, hα6]; ring⟩
  · -- Branch (W-a): `α₅ = -α₄`
    have hα6 : α₆ = 0 := by
      have h := hev2 0 1 0 1 0 0
      have h12 : α₁ + α₂ = -(κ * α₆) := by rw [hα3, hα5] at hsum; linear_combination hsum
      have hmul : κ ^ 4 * α₆ ^ 2 = 0 := by
        rw [hF11, hF12, hF21, hF22, hα5] at h
        linear_combination -h + κ ^ 3 * α₆ * h12
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hκ))
    have hα2 : α₂ = -α₁ := by rw [hα3, hα5, hα6] at hsum; linear_combination hsum
    have hα1 : α₁ = 0 := by
      have h := hev0 1 0 0 1 0 0
      rw [hF11, hF12, hα5, hα6] at h
      have hmul : (κ ^ 3 * α₄) * α₁ = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 3 hκ) hα₄)
    left
    refine ⟨hα1, by rw [hα2, hα1, neg_zero], hα3, hα5, hα6,
      by rw [hF11, hα1, mul_zero], by rw [hF12, hα5]; ring,
      by rw [hF21, hα2, hα1]; ring, by rw [hF22, hF11, hF12, hF21, hα2, hα1, hα5]; ring⟩

/-! ### PowerSeries Taylor expansion to order 3 for `aeval U P` (`coeff 0 (U i) = 0`) -/

section PowerSeriesTaylor

variable {L : Type*} [Field L]

private theorem ps_coeff_mul_of_vanish {R : Type*} [CommRing R] {f g : PowerSeries R} {a b : ℕ}
    (hf : ∀ k < a, PowerSeries.coeff k f = 0) (hg : ∀ k < b, PowerSeries.coeff k g = 0) :
    (∀ k < a + b, PowerSeries.coeff k (f * g) = 0) ∧
    PowerSeries.coeff (a + b) (f * g) = PowerSeries.coeff a f * PowerSeries.coeff b g ∧
    PowerSeries.coeff (a + b + 1) (f * g) =
      PowerSeries.coeff (a + 1) f * PowerSeries.coeff b g +
      PowerSeries.coeff a f * PowerSeries.coeff (b + 1) g := by
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    by_cases h1 : p.1 < a
    · rw [hf p.1 h1, zero_mul]
    · rw [hg p.2 (by omega), mul_zero]
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (a, b)]
    · intro p hp hne
      have hp' := Finset.mem_antidiagonal.mp hp
      by_cases h1 : p.1 < a
      · rw [hf p.1 h1, zero_mul]
      · have h2 : p.2 < b := by
          by_contra hge; apply hne; ext <;> omega
        rw [hg p.2 h2, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) h
  · rw [PowerSeries.coeff_mul]
    have hsub : ({(a + 1, b), (a, b + 1)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (a + b + 1) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega)]
    · intro p hp hnot
      have hp' := Finset.mem_antidiagonal.mp hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases h1 : p.1 < a
      · rw [hf p.1 h1, zero_mul]
      · have h2 : p.2 < b := by
          by_contra hge
          have hcase : p.1 = a ∨ p.1 = a + 1 := by omega
          rcases hcase with hpa | hpa
          · exact hnot.2 (Prod.ext hpa (by omega))
          · exact hnot.1 (Prod.ext hpa (by omega))
        rw [hg p.2 h2, mul_zero]

private theorem sum_pderiv_mul_eq
    (U₁ U₂ : Fin 7 → SrcPoly L) (P Q : MvPolynomial (Fin 7) L) :
    ∑ j : Fin 7, aeval U₁ (pderiv j (P * Q)) * U₂ j =
      (∑ j : Fin 7, aeval U₁ (pderiv j P) * U₂ j) * aeval U₁ Q +
      aeval U₁ P * ∑ j : Fin 7, aeval U₁ (pderiv j Q) * U₂ j := by
  have hterm : ∀ j : Fin 7, aeval U₁ (pderiv j (P * Q)) * U₂ j =
      aeval U₁ (pderiv j P) * U₂ j * aeval U₁ Q +
      aeval U₁ P * (aeval U₁ (pderiv j Q) * U₂ j) := fun j => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, add_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- For `U : Fin 7 → PowerSeries (SrcPoly L)` with `coeff 0 (U i) = 0`, any monomial `monomial d 1`
satisfies exact vanishing below `d.degree`, leading term `aeval U₁` at `d.degree`, and subleading
polar term `∑ i, aeval U₁ (pderiv i ·) * U₂ i` at `d.degree + 1`. -/
private theorem coeff_aeval_monomial_ps
    (U : Fin 7 → PowerSeries (SrcPoly L)) (hU0 : ∀ i, PowerSeries.coeff 0 (U i) = 0)
    (d : Fin 7 →₀ ℕ) :
    let U₁ : Fin 7 → SrcPoly L := fun i => PowerSeries.coeff 1 (U i)
    let U₂ : Fin 7 → SrcPoly L := fun i => PowerSeries.coeff 2 (U i)
    let P : MvPolynomial (Fin 7) L := monomial d 1
    (∀ k < d.degree, PowerSeries.coeff k (aeval U P) = 0) ∧
    PowerSeries.coeff d.degree (aeval U P) = aeval U₁ P ∧
    PowerSeries.coeff (d.degree + 1) (aeval U P) = ∑ i : Fin 7, aeval U₁ (pderiv i P) * U₂ i := by
  intro U₁ U₂
  induction d using Finsupp.induction_linear with
  | zero =>
    refine ⟨fun k hk => by simp at hk, ?_, ?_⟩
    · simp [monomial_zero']
    · simp [monomial_zero']
  | single i n =>
    induction n with
    | zero =>
      refine ⟨fun k hk => by simp at hk, ?_, ?_⟩
      · simp [monomial_zero']
      · simp [monomial_zero']
    | succ n ih =>
      have hdeg : (Finsupp.single i (n + 1)).degree = n + 1 := Finsupp.degree_single i (n + 1)
      have hdeg_n : (Finsupp.single i n).degree = n := Finsupp.degree_single i n
      have hmon : (monomial (Finsupp.single i (n + 1)) (1 : L) : MvPolynomial (Fin 7) L) =
          monomial (Finsupp.single i n) 1 * X i := by
        rw [MvPolynomial.X, monomial_mul_monomial, mul_one, ← Finsupp.single_add]
      dsimp only
      rw [hmon, map_mul, aeval_X, hdeg]
      have ih1 : ∀ k < n, PowerSeries.coeff k (aeval U (monomial (Finsupp.single i n) (1 : L))) = 0 :=
        fun k hk => ih.1 k (by rw [hdeg_n]; exact hk)
      have ih21 : PowerSeries.coeff n (aeval U (monomial (Finsupp.single i n) (1 : L))) =
          aeval U₁ (monomial (Finsupp.single i n) (1 : L)) := by
        have h := ih.2.1; rw [hdeg_n] at h; exact h
      have ih22 : PowerSeries.coeff (n + 1) (aeval U (monomial (Finsupp.single i n) (1 : L))) =
          ∑ j : Fin 7, aeval U₁ (pderiv j (monomial (Finsupp.single i n) (1 : L))) * U₂ j := by
        have h := ih.2.2; rw [hdeg_n] at h; exact h
      have hmul := ps_coeff_mul_of_vanish (f := aeval U (monomial (Finsupp.single i n) (1 : L))) (g := U i) (a := n) (b := 1)
        ih1 (fun k hk => by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hU0 i)
      refine ⟨hmul.1, ?_, ?_⟩
      · rw [hmul.2.1, ih21, map_mul, aeval_X]
      · rw [hmul.2.2, ih22, ih21, sum_pderiv_mul_eq U₁ U₂, aeval_X]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp only [pderiv_X_self, map_one, one_mul]; rfl
        · intro j _ hji; simp [pderiv_X_of_ne (Ne.symm hji)]
        · intro h; exact absurd (Finset.mem_univ _) h
  | add d₁ d₂ hd₁ hd₂ =>
    have hdeg : (d₁ + d₂).degree = d₁.degree + d₂.degree := map_add Finsupp.degree d₁ d₂
    have hmon : (monomial (d₁ + d₂) (1 : L) : MvPolynomial (Fin 7) L) =
        monomial d₁ 1 * monomial d₂ 1 := by rw [monomial_mul_monomial, mul_one]
    dsimp only
    rw [hmon, map_mul, hdeg]
    have hmul := ps_coeff_mul_of_vanish (f := aeval U (monomial d₁ 1)) (g := aeval U (monomial d₂ 1)) hd₁.1 hd₂.1
    refine ⟨hmul.1, ?_, ?_⟩
    · rw [hmul.2.1, hd₁.2.1, hd₂.2.1, map_mul]
    · rw [hmul.2.2, hd₁.2.2, hd₂.2.2, hd₁.2.1, hd₂.2.1, sum_pderiv_mul_eq U₁ U₂]

/-- Exact `PowerSeries.coeff` extraction for a homogeneous polynomial `H` of degree `d`:
vanishes below `d`, equals `aeval U₁ H` at `d`, and equals `∑ i, aeval U₁ (pderiv i H) * U₂ i` at `d + 1`. -/
private theorem coeff_aeval_homog_ps
    (U : Fin 7 → PowerSeries (SrcPoly L)) (hU0 : ∀ i, PowerSeries.coeff 0 (U i) = 0)
    (d : ℕ) (P : MvPolynomial (Fin 7) L) :
    let U₁ : Fin 7 → SrcPoly L := fun i => PowerSeries.coeff 1 (U i)
    let U₂ : Fin 7 → SrcPoly L := fun i => PowerSeries.coeff 2 (U i)
    let H := homogeneousComponent d P
    (∀ k < d, PowerSeries.coeff k (aeval U H) = 0) ∧
    PowerSeries.coeff d (aeval U H) = aeval U₁ H ∧
    PowerSeries.coeff (d + 1) (aeval U H) = ∑ i : Fin 7, aeval U₁ (pderiv i H) * U₂ i := by
  intro U₁ U₂ H
  let PropD : MvPolynomial (Fin 7) L → Prop := fun Q =>
    (∀ k < d, PowerSeries.coeff k (aeval U Q) = 0) ∧
    PowerSeries.coeff d (aeval U Q) = aeval U₁ Q ∧
    PowerSeries.coeff (d + 1) (aeval U Q) = ∑ i : Fin 7, aeval U₁ (pderiv i Q) * U₂ i
  change PropD H
  have h0 : PropD 0 := ⟨fun _ _ => by simp, by simp, by simp⟩
  have hadd : ∀ f g, PropD f → PropD g → PropD (f + g) := fun f g hf hg => by
    refine ⟨fun k hk => by rw [map_add, map_add, hf.1 k hk, hg.1 k hk, add_zero],
      by rw [map_add, map_add, map_add, hf.2.1, hg.2.1], ?_⟩
    rw [map_add, map_add, hf.2.2, hg.2.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, add_mul]
  have hC_ps : ∀ (a : L) (f : PowerSeries (SrcPoly L)) (k : ℕ),
      PowerSeries.coeff k (algebraMap L (PowerSeries (SrcPoly L)) a * f) =
        algebraMap L (SrcPoly L) a * PowerSeries.coeff k f := fun a f k => by
    have ha : algebraMap L (PowerSeries (SrcPoly L)) a = PowerSeries.C (algebraMap L (SrcPoly L) a) := by
      rw [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L))]; rfl
    rw [ha, PowerSeries.coeff_C_mul]
  have hCmul : ∀ (a : L) (f : MvPolynomial (Fin 7) L), PropD f → PropD (C a * f) := fun a f hf => by
    refine ⟨fun k hk => by rw [map_mul, aeval_C, hC_ps, hf.1 k hk, mul_zero],
      by rw [map_mul, aeval_C, hC_ps, hf.2.1, map_mul, aeval_C], ?_⟩
    rw [map_mul, aeval_C, hC_ps, hf.2.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      map_mul, aeval_C, mul_assoc]
  have hH_sum : H = ∑ m ∈ H.support, C (H.coeff m) * monomial m 1 := by
    conv_lhs => rw [H.as_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial, mul_one]
  have hdeg_m : ∀ m ∈ H.support, m.degree = d := fun m hm => by
    simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, smul_eq_mul, mul_one] using
      homogeneousComponent_isHomogeneous d P (mem_support_iff.mp hm)
  rw [hH_sum]
  have hind : ∀ (S : Finset (Fin 7 →₀ ℕ)), (∀ m ∈ S, m.degree = d) →
      PropD (∑ m ∈ S, C (H.coeff m) * monomial m 1) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | insert m s hm ih =>
      rw [Finset.sum_insert hm]
      refine hadd _ _ (hCmul (H.coeff m) (monomial m 1) ?_) (ih fun x hx => hS x (Finset.mem_insert_of_mem hx))
      have hmd : m.degree = d := hS m (Finset.mem_insert_self m s)
      have hm_ps := coeff_aeval_monomial_ps U hU0 m
      rw [hmd] at hm_ps
      exact hm_ps
  exact hind H.support hdeg_m

/-- Decomposition of any polynomial `P` into its homogeneous components `≤ N` plus tail of degree `> N`. -/
private theorem coeff_aeval_ps_0123
    (U : Fin 7 → PowerSeries (SrcPoly L)) (hU0 : ∀ i, PowerSeries.coeff 0 (U i) = 0)
    (P : MvPolynomial (Fin 7) L) :
    let U₁ : Fin 7 → SrcPoly L := fun i => PowerSeries.coeff 1 (U i)
    let U₂ : Fin 7 → SrcPoly L := fun i => PowerSeries.coeff 2 (U i)
    (homogeneousComponent 0 P = 0 →
      PowerSeries.coeff 0 (aeval U P) = 0 ∧
      PowerSeries.coeff 1 (aeval U P) = aeval U₁ (homogeneousComponent 1 P) ∧
      PowerSeries.coeff 2 (aeval U P) =
        aeval U₁ (homogeneousComponent 2 P) +
        ∑ i : Fin 7, aeval U₁ (pderiv i (homogeneousComponent 1 P)) * U₂ i) ∧
    (homogeneousComponent 0 P = 0 → homogeneousComponent 1 P = 0 →
      PowerSeries.coeff 0 (aeval U P) = 0 ∧
      PowerSeries.coeff 1 (aeval U P) = 0 ∧
      PowerSeries.coeff 2 (aeval U P) = aeval U₁ (homogeneousComponent 2 P) ∧
      PowerSeries.coeff 3 (aeval U P) =
        aeval U₁ (homogeneousComponent 3 P) +
        ∑ i : Fin 7, aeval U₁ (pderiv i (homogeneousComponent 2 P)) * U₂ i) := by
  intro U₁ U₂
  have hsum_P : P = ∑ d ∈ Finset.range (P.totalDegree + 4), homogeneousComponent d P := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    apply Finset.sum_subset (Finset.range_mono (by omega : P.totalDegree + 1 ≤ P.totalDegree + 4))
    intro d _ hd
    exact homogeneousComponent_eq_zero d P (by simp [Finset.mem_range] at hd; omega)
  have hcoeff_k : ∀ k : ℕ, k ≤ 3 →
      PowerSeries.coeff k (aeval U P) =
        ∑ d ∈ Finset.range 4, PowerSeries.coeff k (aeval U (homogeneousComponent d P)) := by
    intro k hk
    conv_lhs => rw [hsum_P]
    rw [map_sum, map_sum]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : 4 ≤ P.totalDegree + 4))
    intro d _ hd
    have hge4 : 4 ≤ d := by simp [Finset.mem_range] at hd; omega
    exact (coeff_aeval_homog_ps U hU0 d P).1 k (by omega)
  constructor
  · intro h0
    refine ⟨?_, ?_, ?_⟩
    · rw [hcoeff_k 0 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, h0, map_zero, map_zero,
        (coeff_aeval_homog_ps U hU0 1 P).1 0 (by omega),
        (coeff_aeval_homog_ps U hU0 2 P).1 0 (by omega),
        (coeff_aeval_homog_ps U hU0 3 P).1 0 (by omega)]; ring
    · rw [hcoeff_k 1 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, h0, map_zero, map_zero,
        (coeff_aeval_homog_ps U hU0 1 P).2.1,
        (coeff_aeval_homog_ps U hU0 2 P).1 1 (by omega),
        (coeff_aeval_homog_ps U hU0 3 P).1 1 (by omega)]; ring
    · rw [hcoeff_k 2 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, h0, map_zero, map_zero,
        (coeff_aeval_homog_ps U hU0 1 P).2.2,
        (coeff_aeval_homog_ps U hU0 2 P).2.1,
        (coeff_aeval_homog_ps U hU0 3 P).1 2 (by omega)]; ring
  · intro h0 h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcoeff_k 0 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, h0, h1, map_zero, map_zero,
        (coeff_aeval_homog_ps U hU0 2 P).1 0 (by omega),
        (coeff_aeval_homog_ps U hU0 3 P).1 0 (by omega)]; ring
    · rw [hcoeff_k 1 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, h0, h1, map_zero, map_zero,
        (coeff_aeval_homog_ps U hU0 2 P).1 1 (by omega),
        (coeff_aeval_homog_ps U hU0 3 P).1 1 (by omega)]; ring
    · rw [hcoeff_k 2 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, h0, h1, map_zero, map_zero,
        (coeff_aeval_homog_ps U hU0 2 P).2.1,
        (coeff_aeval_homog_ps U hU0 3 P).1 2 (by omega)]; ring
    · rw [hcoeff_k 3 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, h0, h1, map_zero, map_zero,
        (coeff_aeval_homog_ps U hU0 2 P).2.2,
        (coeff_aeval_homog_ps U hU0 3 P).2.1]; ring

end PowerSeriesTaylor

end Lemma1212

/-! ## Section 5: Proposition 121.3 & Affine Theorem 121.4 (`e₄` and `e₆`) -/

section AffineOuterEdge

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 800000 in
/-- **Affine-exit Theorem 121.4 (`e₄` case, `docs/conjectures/o2-jet-tower.md` §121)**:
No `GoodRule R` over a characteristic-zero field `K` has `W = const7Free R + (C κ * X 4 + C c) * pivot7Free R`
(`κ ≠ 0`) vanishing to order ≥ 2 along `L₇`, with `pivot7Free R ≠ 0` on `L₇` and `pivot7Free R = 0` on `M_γ`. -/
theorem false_of_goodRule_affine_outerEdge_e4
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) {κ c : K} (hκ : κ ≠ 0)
    (hW_L7 : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
      (const7Free R + (C κ * X 4 + C c) * pivot7Free R) = 0)
    (hW_dL7 : ∀ j : Fin 7,
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
        (pderiv j (const7Free R + (C κ * X 4 + C c) * pivot7Free R)) = 0)
    (hA_L7 : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
      (pivot7Free R) ≠ 0)
    (hA_Mg : aeval (![X 0, X 1, X 1, X 1, C κ * X 1 + C c, C κ * X 1 + C c, C κ * X 1 + C c] :
      Fin 7 → MvPolynomial (Fin 2) K) (pivot7Free R) = 0) : False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set A := pivot7Free R
  set B := const7Free R
  set W := B + (C κ * X 4 + C c) * A
  -- Lemma 121.1 (1)–(2): extract `w₃(X 0, X 1)`!
  obtain ⟨w₃, hw3_d2, hw3_d3, hw3_d4, hw3_d5, hw3_d6, hW_Pi1_eq, hκA4⟩ :=
    w3_decomp_of_W_order2_L7 hGood.1 hκ hW_L7 hW_dL7
  -- Case (A): `w₃ = 0` ⇒ `W|_{Π₁} = 0` ⇒ contradiction by Theorem 120.1!
  by_cases hw3_0 : w₃ = 0
  · have hW_Pi1 : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) W = 0 := by
      rw [hW_Pi1_eq, hw3_0, mul_zero]
    have hA_Pi1 : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A ≠ 0 := by
      intro hz; apply hA_L7
      let σ : Fin 7 → MvPolynomial (Fin 3) K := ![X 0, X 1, 0, 0, X 2, X 2, X 2]
      have h1 := congrArg (aeval σ) hz
      rw [map_zero, aeval_comp_aeval] at h1
      have hcomp : (fun i : Fin 7 => aeval σ ((![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) =
          ![X 0, X 1, X 1, X 1, X 2, X 2, X 2] := by funext i; fin_cases i <;> simp [σ]
      rwa [hcomp] at h1
    exact false_of_goodRule_affine_f_eq_X4_on_Pi1 hGood hκ hW_Pi1 hA_Pi1
  -- Now `w₃ ≠ 0`! Work over `L := LevelField K = FractionRing (MvPolynomial (Fin 3) K)`!
  let L := LevelField K
  let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  let κL : L := algebraMap K L κ; let cL : L := algebraMap K L c
  have hκL : κL ≠ 0 := by
    intro h0; exact hκ ((algebraMap K L).injective (by rwa [map_zero]))
  let y₀ : L := κL * q + cL
  let a_pt : Fin 7 → L := lowerLevel7 x p q
  let b_pt : Fin 7 → L := upperLevel7 p q y₀
  have hvec_xpq : (![x, p, q] : Fin 3 → L) = fun i : Fin 3 => emb (X i) := by
    funext i; fin_cases i <;> rfl
  have heval_L7 : ∀ P : MvPolynomial (Fin 7) K,
      aeval a_pt P = emb (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) P) := fun P => by
    have hcomp : a_pt = fun i => aeval (![x, p, q] : Fin 3 → L) ((![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) i) := by
      funext i; fin_cases i <;> simp [a_pt, lowerLevel7]
    rw [hcomp, ← aeval_comp_aeval, hvec_xpq, aeval_levelField_X]
  -- Nonvanishing of `a₀ = A(a_pt)`, `w₃(a_pt)`, and `w₃(b_pt)`!
  have ha₀ : eval a_pt (MvPolynomial.map (algebraMap K L) A) ≠ 0 := by
    rw [eval_map, ← aeval_def, heval_L7]
    exact fun h0 => hA_L7 (hemb_inj (by rwa [map_zero]))
  set a₀ : L := eval a_pt (MvPolynomial.map (algebraMap K L) A)
  have hw3_ne_2 : ∀ (u v : L) (hu : ∀ Q : MvPolynomial (Fin 2) K, Q ≠ 0 → aeval (![u, v] : Fin 2 → L) Q ≠ 0)
      (pt : Fin 7 → L), pt 0 = u → pt 1 = v → aeval pt w₃ ≠ 0 := by
    intro u v hu pt h0 h1
    let Q2 : MvPolynomial (Fin 2) K := aeval (![X 0, X 1, 0, 0, 0, 0, 0] : Fin 7 → MvPolynomial (Fin 2) K) w₃
    have hw3_eq_ren : w₃ = rename (![0, 1] : Fin 2 → Fin 7) Q2 := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_X_left_apply w₃]
      refine aeval_eq_of_vars_subset_oe fun j hj => ?_
      fin_cases j
      · simp
      · simp
      · exact absurd hw3_d2 hj
      · exact absurd hw3_d3 hj
      · exact absurd hw3_d4 hj
      · exact absurd hw3_d5 hj
      · exact absurd hw3_d6 hj
    have hQ2_ne : Q2 ≠ 0 := fun hz => hw3_0 (by rw [hw3_eq_ren, hz, map_zero])
    rw [hw3_eq_ren, aeval_rename]
    have hcomp : pt ∘ ![0, 1] = ![u, v] := by funext i; fin_cases i <;> simp [h0, h1]
    rw [hcomp]; exact hu Q2 hQ2_ne
  have hw3_a_ne : aeval a_pt w₃ ≠ 0 := by
    refine hw3_ne_2 x p (fun Q hQ hz => hQ ?_) a_pt rfl rfl
    have h1 : emb (rename (![0, 1] : Fin 2 → Fin 3) Q) = 0 := by
      rw [← aeval_levelField_X, ← hvec_xpq, aeval_rename]
      have hcomp : (![x, p, q] : Fin 3 → L) ∘ ![0, 1] = ![x, p] := by funext i; fin_cases i <;> rfl
      rwa [hcomp]
    exact rename_injective (![0, 1] : Fin 2 → Fin 3) (by decide) ((hemb_inj (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
  have hw3_b_ne : aeval b_pt w₃ ≠ 0 := by
    refine hw3_ne_2 p q (fun Q hQ hz => hQ ?_) b_pt rfl rfl
    have h1 : emb (rename (![1, 2] : Fin 2 → Fin 3) Q) = 0 := by
      rw [← aeval_levelField_X, ← hvec_xpq, aeval_rename]
      have hcomp : (![x, p, q] : Fin 3 → L) ∘ ![1, 2] = ![p, q] := by funext i; fin_cases i <;> rfl
      rwa [hcomp]
    exact rename_injective (![1, 2] : Fin 2 → Fin 3) (by decide) ((hemb_inj (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
  -- Apply Lemma 121.1 at `a_pt` and `b_pt`!
  obtain ⟨hWa0, hWa1, Fa11, Fa12, Fa21, Fa22, hWa2⟩ :=
    Wshift_hessian_form hGood.1 hκ hW_L7 hW_dL7 hW_Pi1_eq hw3_d4 x p q
  obtain ⟨hWb0, hWb1, Fb11, Fb12, Fb21, Fb22, hWb2⟩ :=
    Wshift_hessian_form hGood.1 hκ hW_L7 hW_dL7 hW_Pi1_eq hw3_d4 p q y₀
  obtain ⟨hAb0, hAb1, hα0, hα_sum, hκ4⟩ := Ashift_linear_form_on_Mg hA_Mg hκA4 p q
  set α : Fin 7 → L := fun i => aeval b_pt (pderiv i A)
  have hα4_ne : α 4 ≠ 0 := fun h0 => hw3_b_ne (by rw [← hκ4, h0, mul_zero])
  set Ashift := coefficientShift b_pt A
  set Bshift := coefficientShift b_pt B
  set Wshift := coefficientShift b_pt W
  set Washift := coefficientShift a_pt W
  -- Express `Wshift` in terms of `Bshift` and `Ashift`:
  -- `Wshift = Bshift + (C (κL * y₀ + cL) + C κL * X 4) * Ashift`!
  have hWshift_rel : Wshift = Bshift + (C (κL * y₀ + cL) + C κL * X 4) * Ashift := by
    have hC : ∀ r : K, coefficientShift b_pt (C r : MvPolynomial (Fin 7) K) = C (algebraMap K L r) := fun r => by
      simp [coefficientShift, shiftHom]
    have hX4 : coefficientShift b_pt (X 4 : MvPolynomial (Fin 7) K) = X 4 + C y₀ := by
      simp [coefficientShift, shiftHom, b_pt, upperLevel7]
    dsimp only [Wshift, Bshift, Ashift, W]
    rw [map_add, map_mul, map_add, map_mul, hC, hC, hX4]
    change _ = _ + (C (algebraMap K L κ * y₀ + algebraMap K L c) + C (algebraMap K L κ) * X 4) * _
    simp only [map_add, map_mul]; ring
  -- Compute `coeff 0, 1, 2` of `y_ℓ := lowSolveSeries hGood.1 ha₀ ℓ - PowerSeries.C (C y₀)`!
  let yS : Fin 4 → PowerSeries (SrcPoly L) := fun ℓ =>
    lowSolveSeries hGood.1 ha₀ ℓ - PowerSeries.C (C y₀)
  let slot4_10 : Fin 4 → Fin 10 := ![4, 4, 5, 7]
  let η : Fin 4 → SrcPoly L := fun ℓ =>
    -C a₀⁻¹ * aeval (fun i : Fin 7 => if h : i = 0 then (0 : SrcPoly L) else X (lowerFace6 ℓ (i.pred h)))
      (homogeneousComponent 2 Washift)
  have hyS_012 : ∀ ℓ : Fin 4,
      PowerSeries.coeff 0 (yS ℓ) = 0 ∧
      PowerSeries.coeff 1 (yS ℓ) = C κL * X (slot4_10 ℓ) ∧
      PowerSeries.coeff 2 (yS ℓ) = η ℓ := by
    intro ℓ
    -- `lowASeries ℓ * (yS ℓ - ε * κL * X (slot4_10 ℓ)) = -aeval (epsFace ℓ) Washift`!
    let epsFace : Fin 7 → PowerSeries (SrcPoly L) := fun i =>
      if h : i = 0 then 0 else PowerSeries.X * PowerSeries.C (X (lowerFace6 ℓ (i.pred h)))
    have hface_eq : lowBSeries R x p q ℓ +
        (PowerSeries.C (C y₀) + PowerSeries.X * PowerSeries.C (C κL * X (slot4_10 ℓ))) *
          lowASeries R x p q ℓ = aeval epsFace Washift := by
      have h1 : lowBSeries R x p q ℓ = aeval (initSeries x p q ∘ lowerFaceMap ℓ) B := by
        rw [lowBSeries, lowerB_eq_rename hGood.1 ℓ, aeval_rename]
      have h2 : lowASeries R x p q ℓ = aeval (initSeries x p q ∘ lowerFaceMap ℓ) A := by
        rw [lowASeries, lowerA_eq_rename hGood.1 ℓ, aeval_rename]
      have hinit_eq : initSeries x p q ∘ lowerFaceMap ℓ =
          fun i : Fin 7 => epsFace i + PowerSeries.C (C (a_pt i)) := by
        funext i; fin_cases ℓ <;> fin_cases i <;>
          first | exact (zero_add _).symm | exact add_comm _ _
      have hWash : aeval epsFace Washift =
          aeval (initSeries x p q ∘ lowerFaceMap ℓ) W := by
        rw [hinit_eq]
        dsimp only [Washift, coefficientShift]
        have hhom : ∀ Q : MvPolynomial (Fin 7) K,
            aeval epsFace (aeval (fun i : Fin 7 => X i + C (a_pt i)) (MvPolynomial.map (algebraMap K L) Q)) =
              aeval (fun i : Fin 7 => epsFace i + PowerSeries.C (C (a_pt i))) Q := fun Q => by
          induction Q using MvPolynomial.induction_on with
          | C a =>
            simp only [MvPolynomial.map_C, aeval_C, MvPolynomial.algebraMap_eq]
            rw [IsScalarTower.algebraMap_apply K L (PowerSeries (SrcPoly L))]
          | add f g hf hg => simp only [map_add, hf, hg]
          | mul_X f k hf =>
            simp only [map_mul, map_X, aeval_X, map_add, aeval_C, hf]
            congr 1; congr 1
            rw [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)), MvPolynomial.algebraMap_eq]; rfl
        exact hhom W
      rw [hWash, h1, h2]
      have h4 : (initSeries x p q ∘ lowerFaceMap ℓ) 4 =
          PowerSeries.C (C q) + PowerSeries.X * PowerSeries.C (X (slot4_10 ℓ)) := by
        fin_cases ℓ <;> rfl
      have hκ_ps : algebraMap K (PowerSeries (SrcPoly L)) κ = PowerSeries.C (C κL) := by
        rw [IsScalarTower.algebraMap_apply K L (PowerSeries (SrcPoly L)),
          IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)), MvPolynomial.algebraMap_eq]; rfl
      have hc_ps : algebraMap K (PowerSeries (SrcPoly L)) c = PowerSeries.C (C cL) := by
        rw [IsScalarTower.algebraMap_apply K L (PowerSeries (SrcPoly L)),
          IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)), MvPolynomial.algebraMap_eq]; rfl
      have hy0_ps : PowerSeries.C (C y₀) + PowerSeries.X * PowerSeries.C (C κL * X (slot4_10 ℓ)) =
          PowerSeries.C (C κL) * (PowerSeries.C (C q) + PowerSeries.X * PowerSeries.C (X (slot4_10 ℓ))) +
            PowerSeries.C (C cL) := by
        simp only [y₀, map_add, map_mul]; ring
      conv_rhs => simp only [W, map_add, map_mul, aeval_C, aeval_X, h4, hκ_ps, hc_ps]
      rw [hy0_ps]
    have hdiff_mul : lowASeries R x p q ℓ *
        (yS ℓ - PowerSeries.X * PowerSeries.C (C κL * X (slot4_10 ℓ))) = -aeval epsFace Washift := by
      have hsol := lowASeries_mul_lowSolveSeries hGood.1 ha₀ ℓ
      dsimp only [yS]
      linear_combination hsol - hface_eq
    have heps0 : ∀ i : Fin 7, PowerSeries.coeff 0 (epsFace i) = 0 := fun i => by
      by_cases hi : i = 0
      · simp [epsFace, hi]
      · simp [epsFace, hi]
    have heps1 : (fun i : Fin 7 => PowerSeries.coeff 1 (epsFace i)) =
        fun i : Fin 7 => if h : i = 0 then (0 : SrcPoly L) else X (lowerFace6 ℓ (i.pred h)) := by
      funext i; by_cases hi : i = 0
      · simp [epsFace, hi]
      · simp [epsFace, hi]
    have hW_012 := (coeff_aeval_ps_0123 epsFace heps0 Washift).2 hWa0 hWa1
    have hA_c0 : PowerSeries.coeff 0 (lowASeries R x p q ℓ) = C a₀ := by
      simpa [a₀, a_pt] using constantCoeff_lowASeries hGood.1 x p q ℓ
    set D := yS ℓ - PowerSeries.X * PowerSeries.C (C κL * X (slot4_10 ℓ))
    have hD0 : PowerSeries.coeff 0 D = 0 := by
      have h := congrArg (PowerSeries.coeff 0) hdiff_mul
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
        hA_c0, map_neg, hW_012.1, neg_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr ha₀)
    have hD1 : PowerSeries.coeff 1 D = 0 := by
      have h := congrArg (PowerSeries.coeff 1) hdiff_mul
      have hmul := (ps_coeff_mul_of_vanish (f := lowASeries R x p q ℓ) (g := D) (a := 0) (b := 1)
        (fun k hk => by omega) (fun k hk => by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hD0)).2.1
      rw [zero_add] at hmul
      rw [hmul, hA_c0, map_neg, hW_012.2.1, neg_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr ha₀)
    have hD2 : PowerSeries.coeff 2 D = η ℓ := by
      have h := congrArg (PowerSeries.coeff 2) hdiff_mul
      have hmul := (ps_coeff_mul_of_vanish (f := lowASeries R x p q ℓ) (g := D) (a := 0) (b := 2)
        (fun k hk => by omega) (fun k hk => by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl; exact hD0; exact hD1)).2.1
      rw [zero_add] at hmul
      rw [hmul, hA_c0, map_neg, hW_012.2.2.1, heps1] at h
      have hinv : (C a₀⁻¹ * C a₀ : SrcPoly L) = 1 := by rw [← map_mul, inv_mul_cancel₀ ha₀, map_one]
      have h2 := congrArg (C a₀⁻¹ * ·) h
      dsimp only [η]
      linear_combination h2 - PowerSeries.coeff 2 D * hinv
    have hX0 : PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.C (C κL * X (slot4_10 ℓ))) = 0 := by simp
    have hX1 : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C (C κL * X (slot4_10 ℓ))) = C κL * X (slot4_10 ℓ) := by simp
    have hX2 : PowerSeries.coeff 2 (PowerSeries.X * PowerSeries.C (C κL * X (slot4_10 ℓ))) = 0 := by simp
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (PowerSeries.coeff 0) (show yS ℓ = D + PowerSeries.X * PowerSeries.C (C κL * X (slot4_10 ℓ)) by simp [D])
      rw [map_add, hD0, hX0, add_zero] at this; exact this
    · have := congrArg (PowerSeries.coeff 1) (show yS ℓ = D + PowerSeries.X * PowerSeries.C (C κL * X (slot4_10 ℓ)) by simp [D])
      rw [map_add, hD1, hX1, zero_add] at this; exact this
    · have := congrArg (PowerSeries.coeff 2) (show yS ℓ = D + PowerSeries.X * PowerSeries.C (C κL * X (slot4_10 ℓ)) by simp [D])
      rw [map_add, hD2, hX2, add_zero] at this; exact this
  -- Let `U l := upperInputSeries hGood.1 ha₀ y₀ l` and compute `coeff 0, 1, 2` of `U l`!
  let U : Fin 4 → Fin 7 → PowerSeries (SrcPoly L) := upperInputSeries hGood.1 ha₀ y₀
  let v : Fin 4 → Fin 7 → SrcPoly L :=
    ![![X 0, X 4, X 5, X 6, C κL * X 4, C κL * X 4, C κL * X 5],
      ![X 1, X 4, X 7, X 8, C κL * X 4, C κL * X 4, C κL * X 7],
      ![X 2, X 5, X 7, X 9, C κL * X 4, C κL * X 5, C κL * X 7],
      ![X 3, X 6, X 8, X 9, C κL * X 4, C κL * X 5, C κL * X 7]]
  have hy0 : ∀ ℓ : Fin 4, PowerSeries.coeff 0 (lowSolveSeries hGood.1 ha₀ ℓ - PowerSeries.C (C y₀)) = 0 :=
    fun ℓ => (hyS_012 ℓ).1
  have hy1 : ∀ ℓ : Fin 4, PowerSeries.coeff 1 (lowSolveSeries hGood.1 ha₀ ℓ - PowerSeries.C (C y₀)) = C κL * X (slot4_10 ℓ) :=
    fun ℓ => (hyS_012 ℓ).2.1
  have hy2 : ∀ ℓ : Fin 4, PowerSeries.coeff 2 (lowSolveSeries hGood.1 ha₀ ℓ - PowerSeries.C (C y₀)) = η ℓ :=
    fun ℓ => (hyS_012 ℓ).2.2
  have hU0 : ∀ l i, PowerSeries.coeff 0 (U l i) = 0 := fun l i => by
    fin_cases l <;> fin_cases i <;> simp [U, upperInputSeries, hy0, ← PowerSeries.coeff_zero_eq_constantCoeff]
  have hU1 : ∀ l, (fun i => PowerSeries.coeff 1 (U l i)) = v l := fun l => by
    have hy1' : ∀ ℓ : Fin 4, PowerSeries.coeff 1 (lowSolveSeries hGood.1 ha₀ ℓ) = C κL * X (slot4_10 ℓ) := fun ℓ => by
      have h := hy1 ℓ; simp only [map_sub, PowerSeries.coeff_C, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero] at h; exact h
    funext i; fin_cases l <;> fin_cases i <;> simp [U, upperInputSeries, v, hy1', slot4_10]
  have hU2_0 : (fun i => PowerSeries.coeff 2 (U 0 i)) = ![0, 0, 0, 0, η 0, η 1, η 2] := by
    have hy2' : ∀ ℓ : Fin 4, PowerSeries.coeff 2 (lowSolveSeries hGood.1 ha₀ ℓ) = η ℓ := fun ℓ => by
      have h := hy2 ℓ; simp only [map_sub, PowerSeries.coeff_C, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero] at h; exact h
    funext i; fin_cases i <;> simp [U, upperInputSeries, hy2', PowerSeries.coeff_X]
  -- Cross identity in `(Ashift, Wshift)` for all `l, m : Fin 4`:
  have hcr_AW : ∀ l m : Fin 4,
      aeval (U l) Ashift * aeval (U m) Wshift - aeval (U m) Ashift * aeval (U l) Wshift =
      PowerSeries.C (C κL) * (U m 4 - U l 4) * aeval (U l) Ashift * aeval (U m) Ashift := by
    intro l m
    have hcr := cross_upperInputSeries hGood.1 hGood.2.2.2 ha₀ y₀ l m
    have hW_ev : ∀ k : Fin 4, aeval (U k) Wshift =
        aeval (U k) Bshift + (PowerSeries.C (C (κL * y₀ + cL)) + PowerSeries.C (C κL) * U k 4) * aeval (U k) Ashift := fun k => by
      have hc : ∀ a : L, algebraMap L (PowerSeries (SrcPoly L)) a = PowerSeries.C (C a) := fun a => by
        rw [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)), MvPolynomial.algebraMap_eq]; rfl
      rw [hWshift_rel, map_add, map_mul, map_add, map_mul, aeval_C, aeval_C, aeval_X, hc, hc]
    rw [hW_ev l, hW_ev m]
    linear_combination hcr
  -- Extract `coeff 3` of `hcr_AW l 3` for `l = 0, 2` → Lemma 121.2!
  have hcr_deg3 : ∀ l : Fin 4,
      aeval (v l) (homogeneousComponent 1 Ashift) * aeval (v 3) (homogeneousComponent 2 Wshift) =
      aeval (v 3) (homogeneousComponent 1 Ashift) * aeval (v l) (homogeneousComponent 2 Wshift) := by
    intro l
    have h := congrArg (PowerSeries.coeff 3) (hcr_AW l 3)
    have hAl := (coeff_aeval_ps_0123 (U l) (hU0 l) Ashift).1 hAb0
    have hA3 := (coeff_aeval_ps_0123 (U 3) (hU0 3) Ashift).1 hAb0
    have hWl := (coeff_aeval_ps_0123 (U l) (hU0 l) Wshift).2 hWb0 hWb1
    have hW3 := (coeff_aeval_ps_0123 (U 3) (hU0 3) Wshift).2 hWb0 hWb1
    have hLHS1 := (ps_coeff_mul_of_vanish (a := 1) (b := 2)
      (fun k hk => by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hAl.1)
      (fun k hk => by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl; exact hW3.1; exact hW3.2.1)).2.1
    have hLHS2 := (ps_coeff_mul_of_vanish (a := 1) (b := 2)
      (fun k hk => by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hA3.1)
      (fun k hk => by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl; exact hWl.1; exact hWl.2.1)).2.1
    have hdiff_01 : ∀ k < 2, PowerSeries.coeff k (U 3 4 - U l 4) = 0 := fun k hk => by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp [map_sub, hU0]
      · rw [map_sub, show PowerSeries.coeff 1 (U 3 4) = (v 3) 4 from congrFun (hU1 3) 4,
          show PowerSeries.coeff 1 (U l 4) = (v l) 4 from congrFun (hU1 l) 4]
        fin_cases l <;> simp [v]
    have hRHS0 : PowerSeries.coeff 3 (PowerSeries.C (C κL) * (U 3 4 - U l 4) * aeval (U l) Ashift * aeval (U 3) Ashift) = 0 := by
      have h1 := (ps_coeff_mul_of_vanish (a := 2) (b := 1) hdiff_01
        (fun k hk => by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hAl.1)).1
      have h2 := (ps_coeff_mul_of_vanish (a := 3) (b := 1) h1
        (fun k hk => by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hA3.1)).1 3 (by omega)
      rw [show PowerSeries.C (C κL) * (U 3 4 - U l 4) * aeval (U l) Ashift * aeval (U 3) Ashift =
          PowerSeries.C (C κL) * (((U 3 4 - U l 4) * aeval (U l) Ashift) * aeval (U 3) Ashift) by ring,
        PowerSeries.coeff_C_mul, h2, mul_zero]
    rw [map_sub, hLHS1, hLHS2, hRHS0, hAl.2.1, hA3.2.1, hWl.2.2.1, hW3.2.2.1, hU1 l, hU1 3] at h
    exact sub_eq_zero.mp h
  have h0_lem := hcr_deg3 0
  have h2_lem := hcr_deg3 2
  have hκ4' : κL * α 4 = aeval (lowerLevel7 p q y₀) w₃ := hκ4
  have hWb2' : homogeneousComponent 2 Wshift =
      C Fb11 * (X 1 - X 3) * (X 4 - X 6) + C Fb12 * (X 1 - X 3) * (X 5 - X 6) +
      C Fb21 * (X 2 - X 3) * (X 4 - X 6) + C Fb22 * (X 2 - X 3) * (X 5 - X 6) +
      C (aeval (lowerLevel7 p q y₀) w₃) * (X 4 - X 5) * (X 4 - X 6) := hWb2
  rw [hAb1, hWb2', ← hκ4'] at h0_lem h2_lem
  -- Invoke Lemma 121.2 (`edge_first_order_dichotomy`)!
  have hdich := edge_first_order_dichotomy hκL hα4_ne hα_sum h0_lem h2_lem
  -- **Proposition 121.3**: extract `coeff 4` of `hcr_AW 0 3` in BOTH `(W-a)` and `(W-b)`!
  -- First compute `α(v 3) ≠ 0`:
  have hα_v3_ne : aeval (v 3) (homogeneousComponent 1 Ashift) ≠ 0 := by
    rw [hAb1]
    intro hz
    have hev := congrArg (MvPolynomial.eval ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]) hz
    simp only [map_add, map_mul, aeval_C, aeval_X, eval_C, eval_X, map_zero, v,
      MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero, zero_add, mul_one] at hev
    exact mul_ne_zero hα4_ne hκL (by linear_combination hev)
  -- Helper: `pderiv 8 (η 1) ≠ 0` and `pderiv 9 (η 2) ≠ 0`, while `pderiv 8 (η 0) = 0` and `pderiv 9 (η 0) = 0`!
  have hη_eval : ∀ ℓ : Fin 4, η ℓ =
      -C a₀⁻¹ * (C Fa11 * (X (lowerFace6 ℓ 0) - X (lowerFace6 ℓ 2)) * (X (lowerFace6 ℓ 3) - X (lowerFace6 ℓ 5)) +
        C Fa12 * (X (lowerFace6 ℓ 0) - X (lowerFace6 ℓ 2)) * (X (lowerFace6 ℓ 4) - X (lowerFace6 ℓ 5)) +
        C Fa21 * (X (lowerFace6 ℓ 1) - X (lowerFace6 ℓ 2)) * (X (lowerFace6 ℓ 3) - X (lowerFace6 ℓ 5)) +
        C Fa22 * (X (lowerFace6 ℓ 1) - X (lowerFace6 ℓ 2)) * (X (lowerFace6 ℓ 4) - X (lowerFace6 ℓ 5)) +
        C (aeval a_pt w₃) * (X (lowerFace6 ℓ 3) - X (lowerFace6 ℓ 4)) * (X (lowerFace6 ℓ 3) - X (lowerFace6 ℓ 5))) := fun ℓ => by
    dsimp only [η]; rw [hWa2]
    simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
    have h1 : (1 : Fin 7) ≠ 0 := by decide
    have h2 : (2 : Fin 7) ≠ 0 := by decide
    have h3 : (3 : Fin 7) ≠ 0 := by decide
    have h4 : (4 : Fin 7) ≠ 0 := by decide
    have h5 : (5 : Fin 7) ≠ 0 := by decide
    have h6 : (6 : Fin 7) ≠ 0 := by decide
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
    rfl
  have hη0_d8 : pderiv (8 : Fin 10) (η 0) = 0 := by
    rw [hη_eval 0]
    simp only [lowerFace6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, map_mul, map_add, map_sub, map_neg, Derivation.leibniz,
      smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
  have hη0_d9 : pderiv (9 : Fin 10) (η 0) = 0 := by
    rw [hη_eval 0]
    simp only [lowerFace6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, map_mul, map_add, map_sub, map_neg, Derivation.leibniz,
      smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
  have hη1_d48 : pderiv (4 : Fin 10) (pderiv 8 (η 1)) = C (a₀⁻¹ * aeval a_pt w₃) := by
    rw [hη_eval 1]
    simp only [lowerFace6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_neg, Derivation.leibniz,
      smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      Derivation.map_one_eq_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
      mul_one, one_mul, neg_zero, neg_neg, map_mul]
    ring
  have hη2_d59 : pderiv (5 : Fin 10) (pderiv 9 (η 2)) = C (a₀⁻¹ * aeval a_pt w₃) := by
    rw [hη_eval 2]
    simp only [lowerFace6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_neg, Derivation.leibniz,
      smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      Derivation.map_one_eq_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
      mul_one, one_mul, neg_zero, neg_neg, map_mul]
    ring
  have hpd_v0_free : ∀ (k : Fin 10) (P : MvPolynomial (Fin 7) L), k = 8 ∨ k = 9 →
      pderiv k (aeval (v 0) P) = 0 := fun k P hk => by
    rw [pderiv_aeval_oe]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hk with rfl | rfl <;> (fin_cases i <;> simp [v, pderiv_X, pderiv_C])
  -- Common `coeff 4` extraction from `hcr_AW 0 3` whenever `α(v 0) = 0` and `W₂^b(v 0) = 0`!
  have hcoeff4_rel :
      aeval (v 0) (homogeneousComponent 1 Ashift) = 0 →
      aeval (v 0) (homogeneousComponent 2 Wshift) = 0 →
      (aeval (v 0) (homogeneousComponent 2 Ashift) +
        ∑ i : Fin 7, aeval (v 0) (pderiv i (homogeneousComponent 1 Ashift)) * (![0, 0, 0, 0, η 0, η 1, η 2] : Fin 7 → SrcPoly L) i) *
        aeval (v 3) (homogeneousComponent 2 Wshift) =
      aeval (v 3) (homogeneousComponent 1 Ashift) *
        (aeval (v 0) (homogeneousComponent 3 Wshift) +
          ∑ i : Fin 7, aeval (v 0) (pderiv i (homogeneousComponent 2 Wshift)) * (![0, 0, 0, 0, η 0, η 1, η 2] : Fin 7 → SrcPoly L) i) := by
    intro hA0_v0 hW0_v0
    have h := congrArg (PowerSeries.coeff 4) (hcr_AW 0 3)
    have hA0 := (coeff_aeval_ps_0123 (U 0) (hU0 0) Ashift).1 hAb0
    have hA3 := (coeff_aeval_ps_0123 (U 3) (hU0 3) Ashift).1 hAb0
    have hW0 := (coeff_aeval_ps_0123 (U 0) (hU0 0) Wshift).2 hWb0 hWb1
    have hW3 := (coeff_aeval_ps_0123 (U 3) (hU0 3) Wshift).2 hWb0 hWb1
    have hA0_lt2 : ∀ k < 2, PowerSeries.coeff k (aeval (U 0) Ashift) = 0 := fun k hk => by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact hA0.1
      · rw [hA0.2.1, hU1 0, hA0_v0]
    have hW0_lt3 : ∀ k < 3, PowerSeries.coeff k (aeval (U 0) Wshift) = 0 := fun k hk => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact hW0.1
      · exact hW0.2.1
      · rw [hW0.2.2.1, hU1 0, hW0_v0]
    have hLHS1 := (ps_coeff_mul_of_vanish (a := 2) (b := 2) hA0_lt2
      (fun k hk => by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl; exact hW3.1; exact hW3.2.1)).2.1
    have hLHS2 := (ps_coeff_mul_of_vanish (a := 1) (b := 3)
      (fun k hk => by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hA3.1) hW0_lt3).2.1
    have hdiff_01 : ∀ k < 2, PowerSeries.coeff k (U 3 4 - U 0 4) = 0 := fun k hk => by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp [map_sub, hU0]
      · rw [map_sub, show PowerSeries.coeff 1 (U 3 4) = (v 3) 4 from congrFun (hU1 3) 4,
          show PowerSeries.coeff 1 (U 0 4) = (v 0) 4 from congrFun (hU1 0) 4]; simp [v]
    have hRHS0 : PowerSeries.coeff 4 (PowerSeries.C (C κL) * (U 3 4 - U 0 4) * aeval (U 0) Ashift * aeval (U 3) Ashift) = 0 := by
      have h1 := (ps_coeff_mul_of_vanish (a := 2) (b := 2) hdiff_01 hA0_lt2).1
      have h2 := (ps_coeff_mul_of_vanish (a := 4) (b := 1) h1
        (fun k hk => by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hA3.1)).1 4 (by omega)
      rw [show PowerSeries.C (C κL) * (U 3 4 - U 0 4) * aeval (U 0) Ashift * aeval (U 3) Ashift =
          PowerSeries.C (C κL) * (((U 3 4 - U 0 4) * aeval (U 0) Ashift) * aeval (U 3) Ashift) by ring,
        PowerSeries.coeff_C_mul, h2, mul_zero]
    rw [map_sub, hLHS1, hLHS2, hRHS0, hA0.2.2, hA3.2.1, hW0.2.2.2, hW3.2.2.1, hU1 0, hU1 3, hU2_0] at h
    exact sub_eq_zero.mp h
  rcases hdich with ⟨hα1, hα2, hα3, hα5, hα6, hF11, hF12, hF21, hF22⟩ |
      ⟨hα1, hα2, hα3, hα5, hα6, hF11, hF12, hF21, hF22⟩
  · -- **Case (W-a)**: `α = α₄ (X 4 - X 5)` and `W₂^b = κ α₄ (X 4 - X 5)(X 4 - X 6)`
    have hA_form : homogeneousComponent 1 Ashift = C (α 4) * (X 4 - X 5) := by
      rw [hAb1, hα1, hα2, hα3, hα5, hα6]; simp only [map_zero, map_neg, zero_mul, zero_add, add_zero]; ring
    have hW_form : homogeneousComponent 2 Wshift = C (κL * α 4) * (X 4 - X 5) * (X 4 - X 6) := by
      rw [hWb2', hF11, hF12, hF21, hF22, ← hκ4']
      simp only [map_zero, zero_mul, zero_add]
    have hA0_v0 : aeval (v 0) (homogeneousComponent 1 Ashift) = 0 := by
      rw [hA_form]; simp [v]
    have hW0_v0 : aeval (v 0) (homogeneousComponent 2 Wshift) = 0 := by
      rw [hW_form]; simp [v]
    have hrel := hcoeff4_rel hA0_v0 hW0_v0
    -- Simplify the polar sums and cancel `aeval (v 3) (homogeneousComponent 1 Ashift) ≠ 0`!
    have hpolA : ∑ i : Fin 7, aeval (v 0) (pderiv i (homogeneousComponent 1 Ashift)) *
        (![0, 0, 0, 0, η 0, η 1, η 2] : Fin 7 → SrcPoly L) i = C (α 4) * (η 0 - η 1) := by
      rw [hA_form]
      simp [Fin.sum_univ_seven, Derivation.leibniz, pderiv_X, pderiv_C]; ring
    have hpolW : ∑ i : Fin 7, aeval (v 0) (pderiv i (homogeneousComponent 2 Wshift)) *
        (![0, 0, 0, 0, η 0, η 1, η 2] : Fin 7 → SrcPoly L) i =
        C (κL ^ 2 * α 4) * (X 4 - X 5) * (η 0 - η 1) := by
      rw [hW_form]
      simp [Fin.sum_univ_seven, Derivation.leibniz, pderiv_X, pderiv_C, v]; ring
    have hW3_fac : aeval (v 3) (homogeneousComponent 2 Wshift) =
        C (κL ^ 2) * (X 4 - X 7) * aeval (v 3) (homogeneousComponent 1 Ashift) := by
      rw [hW_form, hA_form]; simp [v]; ring
    rw [hpolA, hpolW, hW3_fac] at hrel
    have hcancel : (aeval (v 0) (homogeneousComponent 2 Ashift) + C (α 4) * (η 0 - η 1)) *
        (C (κL ^ 2) * (X 4 - X 7)) =
        aeval (v 0) (homogeneousComponent 3 Wshift) + C (κL ^ 2 * α 4) * (X 4 - X 5) * (η 0 - η 1) := by
      have hmul : aeval (v 3) (homogeneousComponent 1 Ashift) *
          ((aeval (v 0) (homogeneousComponent 2 Ashift) + C (α 4) * (η 0 - η 1)) * (C (κL ^ 2) * (X 4 - X 7)) -
           (aeval (v 0) (homogeneousComponent 3 Wshift) + C (κL ^ 2 * α 4) * (X 4 - X 5) * (η 0 - η 1))) = 0 := by
        linear_combination hrel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα_v3_ne)
    -- Apply `pderiv 8` (`∂/∂ξ₂₄`), then `pderiv 4` (`∂/∂ξ₁₂`)!
    have hd8 := congrArg (pderiv (8 : Fin 10)) hcancel
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
      hpd_v0_free 8 _ (Or.inl rfl), hη0_d8] at hd8
    simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub] at hd8
    have hd8' : C (κL ^ 2 * α 4) * (X 5 - X 7) * pderiv (8 : Fin 10) (η 1) = 0 := by
      rw [MvPolynomial.C_mul] at hd8 ⊢; linear_combination -hd8
    have hd8_0 : pderiv (8 : Fin 10) (η 1) = 0 := by
      have hX57 : (X 5 - X 7 : SrcPoly L) ≠ 0 := fun hz => by
        have := congrArg (fun Q : SrcPoly L => Q.coeff (Finsupp.single 5 1)) hz
        simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
      exact (mul_eq_zero.mp hd8').resolve_left
        (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hκL) hα4_ne)) hX57)
    have hcontr := congrArg (pderiv (4 : Fin 10)) hd8_0
    rw [hη1_d48, map_zero] at hcontr
    exact mul_ne_zero (inv_ne_zero ha₀) hw3_a_ne (C_injective _ _ (hcontr.trans (map_zero _).symm))
  · -- **Case (W-b)**: `α = α₄ (X 4 - X 6 - κ (X 1 - X 2))` and `W₂^b = κ (X 4 - X 5) * α`
    have hA_form : homogeneousComponent 1 Ashift = C (α 4) * (X 4 - X 6 - C κL * (X 1 - X 2)) := by
      rw [hAb1, hα1, hα2, hα3, hα5, hα6]; simp only [map_zero, map_neg, map_mul, zero_mul, zero_add, add_zero]; ring
    have hW_form : homogeneousComponent 2 Wshift =
        C κL * (X 4 - X 5) * homogeneousComponent 1 Ashift := by
      rw [hWb2', hA_form, hF11, hF12, hF21, hF22, ← hκ4']
      simp only [map_neg, map_mul, map_pow]; ring
    have hA0_v0 : aeval (v 0) (homogeneousComponent 1 Ashift) = 0 := by
      rw [hA_form]
      simp only [map_mul, map_sub, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hW0_v0 : aeval (v 0) (homogeneousComponent 2 Wshift) = 0 := by
      rw [hW_form, map_mul, hA0_v0, mul_zero]
    have hrel := hcoeff4_rel hA0_v0 hW0_v0
    have hpolA : ∑ i : Fin 7, aeval (v 0) (pderiv i (homogeneousComponent 1 Ashift)) *
        (![0, 0, 0, 0, η 0, η 1, η 2] : Fin 7 → SrcPoly L) i = C (α 4) * (η 0 - η 2) := by
      rw [hA_form]
      simp [Fin.sum_univ_seven, Derivation.leibniz, pderiv_X, pderiv_C]; ring
    have hpolW : ∑ i : Fin 7, aeval (v 0) (pderiv i (homogeneousComponent 2 Wshift)) *
        (![0, 0, 0, 0, η 0, η 1, η 2] : Fin 7 → SrcPoly L) i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hW_form, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
        hA0_v0, zero_mul, add_zero]
      have h45 : aeval (v 0) (X 4 - X 5 : MvPolynomial (Fin 7) L) = 0 := by simp [v]
      rw [h45, mul_zero, zero_mul, zero_mul]
    have hW3_fac : aeval (v 3) (homogeneousComponent 2 Wshift) =
        C (κL ^ 2) * (X 4 - X 5) * aeval (v 3) (homogeneousComponent 1 Ashift) := by
      rw [hW_form, map_mul, map_mul, map_sub, aeval_C, aeval_X, aeval_X, MvPolynomial.algebraMap_eq]
      simp only [v, Matrix.cons_val, map_pow]; ring
    rw [hpolA, hpolW, add_zero, hW3_fac] at hrel
    have hcancel : (aeval (v 0) (homogeneousComponent 2 Ashift) + C (α 4) * (η 0 - η 2)) *
        (C (κL ^ 2) * (X 4 - X 5)) = aeval (v 0) (homogeneousComponent 3 Wshift) := by
      have hmul : aeval (v 3) (homogeneousComponent 1 Ashift) *
          ((aeval (v 0) (homogeneousComponent 2 Ashift) + C (α 4) * (η 0 - η 2)) * (C (κL ^ 2) * (X 4 - X 5)) -
           aeval (v 0) (homogeneousComponent 3 Wshift)) = 0 := by
        linear_combination hrel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα_v3_ne)
    -- Apply `pderiv 9` (`∂/∂ξ₃₄`), then `pderiv 5` (`∂/∂ξ₁₃`)!
    have hd9 := congrArg (pderiv (9 : Fin 10)) hcancel
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X,
      hpd_v0_free 9 _ (Or.inr rfl), hη0_d9] at hd9
    simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub] at hd9
    have hd9' : C (κL ^ 2 * α 4) * (X 4 - X 5) * pderiv (9 : Fin 10) (η 2) = 0 := by
      rw [MvPolynomial.C_mul]; linear_combination -hd9
    have hd9_0 : pderiv (9 : Fin 10) (η 2) = 0 := by
      have hX45 : (X 4 - X 5 : SrcPoly L) ≠ 0 := fun hz => by
        have := congrArg (fun Q : SrcPoly L => Q.coeff (Finsupp.single 4 1)) hz
        simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] at this
      exact (mul_eq_zero.mp hd9').resolve_left
        (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hκL) hα4_ne)) hX45)
    have hcontr := congrArg (pderiv (5 : Fin 10)) hd9_0
    rw [hη2_d59, map_zero] at hcontr
    exact mul_ne_zero (inv_ne_zero ha₀) hw3_a_ne (C_injective _ _ (hcontr.trans (map_zero _).symm))

/-- **Affine-exit Theorem 121.4 (`e₆` case)**: proved from `false_of_goodRule_affine_outerEdge_e4`
by the proved cube order reversal `Symmetry.gen 2` (`1 ↔ 3, 4 ↔ 6`). -/
theorem false_of_goodRule_affine_outerEdge_e6
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) {κ c : K} (hκ : κ ≠ 0)
    (hW_L7 : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
      (const7Free R + (C κ * X 6 + C c) * pivot7Free R) = 0)
    (hW_dL7 : ∀ j : Fin 7,
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
        (pderiv j (const7Free R + (C κ * X 6 + C c) * pivot7Free R)) = 0)
    (hA_L7 : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
      (pivot7Free R) ≠ 0)
    (hA_Mg : aeval (![X 0, X 1, X 1, X 1, C κ * X 1 + C c, C κ * X 1 + C c, C κ * X 1 + C c] :
      Fin 7 → MvPolynomial (Fin 2) K) (pivot7Free R) = 0) : False := by
  let R' := rename (Symmetry.gen 2) R
  have hGood' : GoodRule R' :=
    ⟨polyMA_rename_gen_two hGood.1, (irreducible_rename_iff R).mpr hGood.2.1,
     vars_rename_eq_univ R hGood.2.2.1, (genericAgree_rename_iff R).mpr hGood.2.2.2⟩
  have hpiv' : pivot7Free R' = rename rev7 (pivot7Free R) := pivot7Free_rename_gen2 hGood.1
  have hconst' : const7Free R' = rename rev7 (const7Free R) := const7Free_rename_gen2 hGood.1
  have hW' : const7Free R' + (C κ * X 4 + C c) * pivot7Free R' =
      rename rev7 (const7Free R + (C κ * X 6 + C c) * pivot7Free R) := by
    rw [hpiv', hconst', map_add, map_mul, map_add, map_mul, rename_C, rename_C, rename_X]
    rfl
  let L7 : Fin 7 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 1, X 1, X 2, X 2, X 2]
  let Mg : Fin 7 → MvPolynomial (Fin 2) K :=
    ![X 0, X 1, X 1, X 1, C κ * X 1 + C c, C κ * X 1 + C c, C κ * X 1 + C c]
  have hL7_rev : L7 ∘ rev7 = L7 := by funext i; fin_cases i <;> rfl
  have hMg_rev : Mg ∘ rev7 = Mg := by funext i; fin_cases i <;> rfl
  refine false_of_goodRule_affine_outerEdge_e4 (c := c) hGood' hκ ?_ ?_ ?_ ?_
  · rw [hW', aeval_rename, hL7_rev]; exact hW_L7
  · intro j
    rw [hW', pderiv_rename_equiv, aeval_rename, hL7_rev]
    exact hW_dL7 (rev7.symm j)
  · rw [hpiv', aeval_rename, hL7_rev]; exact hA_L7
  · rw [hpiv', aeval_rename, hMg_rev]; exact hA_Mg

end AffineOuterEdge

/-! ## Section 6: Möbius Normalization & Theorem 121.4 (`false_of_goodRule_mobius_outerEdge`) -/

section MobiusOuterEdge

variable {K : Type*} [Field K]

/-- Exact partial derivative of `cubePull P (fun _ ↦ (t₀, 1, 1, 0))` off `{w k = 0}`:
`(∂_j P')(w) = (∏ k, w k) * ((w j)⁻¹ * P(t₀ + w⁻¹) - (w j)⁻¹ ^ 2 * (∂_j P)(t₀ + w⁻¹))`. -/
private theorem eval_pderiv_cubePull_inv_shift {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (t₀ : K) (j : Fin 8) (w : Fin 8 → K) (hw : ∀ k : Fin 8, w k ≠ 0) :
    eval w (pderiv j (cubePull P (fun _ ↦ (t₀, 1, 1, 0)))) =
      (∏ k : Fin 8, w k) *
        ((w j)⁻¹ * eval (fun k => t₀ + (w k)⁻¹) P -
         (w j)⁻¹ ^ 2 * eval (fun k => t₀ + (w k)⁻¹) (pderiv j P)) := by
  let u : Fin 8 → K := fun k => t₀ + (w k)⁻¹
  have hpd_prod : ∀ (S : Finset (Fin 8)) (f : Fin 8 → MvPolynomial (Fin 8) K),
      (∀ k, k ≠ j → pderiv j (f k) = 0) →
      pderiv j (∏ k ∈ S, f k) = if j ∈ S then pderiv j (f j) * ∏ k ∈ S.erase j, f k else 0 := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
      by_cases haj : a = j
      · subst haj
        simp only [ha, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
          Finset.mem_insert_self, Finset.erase_insert ha]
        ring
      · rw [hf a haj]
        by_cases hjs : j ∈ s
        · have ha' : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
          simp only [hjs, Finset.mem_insert_of_mem hjs, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
            Finset.erase_insert_of_ne haj, Finset.prod_insert ha']
          ring
        · simp only [hjs, show j ∉ insert a s by simp [Ne.symm haj, hjs], ↓reduceIte, mul_zero, zero_mul, add_zero]
  have hP_rec : P = ∑ S : Finset (Fin 8), C (P.coeff (Multiaffine.squarefreeExponent S)) * ∏ k ∈ S, X k := by
    conv_lhs => rw [← Multiaffine.polynomial_recover P hP]
    simp [Multiaffine.polynomial, Multiaffine.recover]
  have hpd_P : eval u (pderiv j P) =
      ∑ S : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent S) *
        if j ∈ S then ∏ k ∈ S.erase j, u k else 0 := by
    conv_lhs => rw [hP_rec]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul,
      hpd_prod S X (fun k hk => by simp [pderiv_X, Ne.symm hk]), pderiv_X_self]
    simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, map_mul, eval_C]
    split_ifs <;> simp
  have hev_P : eval u P =
      ∑ S : Finset (Fin 8), P.coeff (Multiaffine.squarefreeExponent S) * ∏ k ∈ S, u k := by
    conv_lhs => rw [hP_rec]
    simp [map_sum, map_mul, map_prod]
  rw [hev_P, hpd_P, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  unfold cubePull
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hL : pderiv j (C (P.coeff (Multiaffine.squarefreeExponent S)) *
      (∏ k ∈ S, (C t₀ * X k + C 1)) * ∏ k ∈ Sᶜ, (C 1 * X k + C 0)) =
      C (P.coeff (Multiaffine.squarefreeExponent S)) *
        ((if j ∈ S then C t₀ * ∏ k ∈ S.erase j, (C t₀ * X k + C 1) else 0) * ∏ k ∈ Sᶜ, (C 1 * X k + C 0) +
         (∏ k ∈ S, (C t₀ * X k + C 1)) * (if j ∈ Sᶜ then 1 * ∏ k ∈ Sᶜ.erase j, (C 1 * X k + C 0) else 0)) := by
    rw [mul_assoc, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hpd_prod S (fun k => C t₀ * X k + C 1) (fun k hk => by simp [Derivation.leibniz, pderiv_X, pderiv_C, Ne.symm hk]),
      hpd_prod Sᶜ (fun k => C 1 * X k + C 0) (fun k hk => by simp [Derivation.leibniz, pderiv_X, pderiv_C, Ne.symm hk])]
    have h1 : pderiv j (C t₀ * X j + C 1 : MvPolynomial (Fin 8) K) = C t₀ := by simp [Derivation.leibniz, pderiv_X, pderiv_C]
    have h2 : pderiv j (C 1 * X j + C 0 : MvPolynomial (Fin 8) K) = 1 := by simp [Derivation.leibniz, pderiv_X, pderiv_C]
    rw [h1, h2]; ring
  rw [hL, map_mul, eval_C, map_add, map_mul, map_mul]
  have hfac_u : ∀ k : Fin 8, t₀ * w k + 1 = w k * u k := fun k => by
    dsimp only [u]; field_simp [hw k]
  have hprod_S : ∀ T : Finset (Fin 8), (∏ k ∈ T, (t₀ * w k + 1)) = (∏ k ∈ T, w k) * (∏ k ∈ T, u k) := fun T => by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ => hfac_u k
  have hprod_w : ∀ T : Finset (Fin 8), (∏ k ∈ T, w k) * (∏ k ∈ Tᶜ, w k) = ∏ k : Fin 8, w k := fun T =>
    Finset.prod_mul_prod_compl T w
  by_cases hjS : j ∈ S
  · have hjSc : j ∉ Sᶜ := by simp [hjS]
    simp only [hjS, hjSc, ↓reduceIte, map_zero, mul_zero, add_zero, map_mul, eval_C, map_prod,
      map_add, eval_X, one_mul]
    rw [hprod_S (S.erase j)]
    have hw_er : (∏ k ∈ S.erase j, w k) * (∏ k ∈ Sᶜ, w k) = (∏ k : Fin 8, w k) * (w j)⁻¹ := by
      have h1 : w j * ((∏ k ∈ S.erase j, w k) * (∏ k ∈ Sᶜ, w k)) = ∏ k : Fin 8, w k := by
        rw [← mul_assoc, Finset.mul_prod_erase S w hjS, hprod_w S]
      field_simp [hw j]; linear_combination h1
    have hu_er : ∏ k ∈ S, u k = u j * ∏ k ∈ S.erase j, u k := (Finset.mul_prod_erase S u hjS).symm
    rw [hu_er]
    have hkey : (w j)⁻¹ * u j - (w j)⁻¹ ^ 2 = t₀ * (w j)⁻¹ := by dsimp only [u]; ring
    calc P.coeff (Multiaffine.squarefreeExponent S) *
            (t₀ * ((∏ k ∈ S.erase j, w k) * ∏ k ∈ S.erase j, u k) * ∏ k ∈ Sᶜ, w k)
        = P.coeff (Multiaffine.squarefreeExponent S) * t₀ *
            ((∏ k ∈ S.erase j, w k) * ∏ k ∈ Sᶜ, w k) * ∏ k ∈ S.erase j, u k := by ring
      _ = (∏ k : Fin 8, w k) * (P.coeff (Multiaffine.squarefreeExponent S) *
            (t₀ * (w j)⁻¹) * ∏ k ∈ S.erase j, u k) := by rw [hw_er]; ring
      _ = (∏ k : Fin 8, w k) *
            ((w j)⁻¹ * (P.coeff (Multiaffine.squarefreeExponent S) * (u j * ∏ k ∈ S.erase j, u k)) -
             (w j)⁻¹ ^ 2 * (P.coeff (Multiaffine.squarefreeExponent S) * ∏ k ∈ S.erase j, u k)) := by
          linear_combination (∏ k : Fin 8, w k) * P.coeff (Multiaffine.squarefreeExponent S) *
            (∏ k ∈ S.erase j, u k) * (-hkey)
  · have hjSc : j ∈ Sᶜ := by simp [hjS]
    simp only [hjS, hjSc, ↓reduceIte, map_zero, zero_mul, zero_add, mul_zero, sub_zero, map_mul,
      map_one, one_mul, map_prod, map_add, eval_C, eval_X, add_zero]
    rw [hprod_S S]
    have hw_er : (∏ k ∈ S, w k) * (∏ k ∈ Sᶜ.erase j, w k) = (∏ k : Fin 8, w k) * (w j)⁻¹ := by
      have h1 : w j * ((∏ k ∈ S, w k) * (∏ k ∈ Sᶜ.erase j, w k)) = ∏ k : Fin 8, w k := by
        rw [mul_left_comm, Finset.mul_prod_erase Sᶜ w hjSc, hprod_w S]
      field_simp [hw j]; linear_combination h1
    calc P.coeff (Multiaffine.squarefreeExponent S) *
            ((∏ k ∈ S, w k) * (∏ k ∈ S, u k) * ∏ k ∈ Sᶜ.erase j, w k)
        = P.coeff (Multiaffine.squarefreeExponent S) *
            ((∏ k ∈ S, w k) * ∏ k ∈ Sᶜ.erase j, w k) * ∏ k ∈ S, u k := by ring
      _ = (∏ k : Fin 8, w k) *
            ((w j)⁻¹ * (P.coeff (Multiaffine.squarefreeExponent S) * ∏ k ∈ S, u k)) := by
          rw [hw_er]; ring

/-- Bilinear decomposition of a polynomial `P : MvPolynomial (Fin 2) K` of bidegree `≤ (1, 1)`. -/
private theorem bilinear_fin2_oe {P : MvPolynomial (Fin 2) K}
    (hd0 : P.degreeOf 0 ≤ 1) (hd1 : P.degreeOf 1 ≤ 1) :
    ∃ a b d e : K, P = C a * X 0 * X 1 + C b * X 0 + C d * X 1 + C e := by
  obtain ⟨h0, h10, h00⟩ := affine_decomp_var (0 : Fin 2) hd0
  obtain ⟨h1a, h11, h01⟩ := affine_decomp_var (1 : Fin 2) ((degreeOf_pderiv_le 0 1 P).trans hd1)
  obtain ⟨h1b, h12, h02⟩ := affine_decomp_var (1 : Fin 2) ((degreeOf_aeval_update_zero_le 0 1 P).trans hd1)
  have hconst : ∀ Q : MvPolynomial (Fin 2) K, Q.degreeOf 0 = 0 → Q.degreeOf 1 = 0 → Q = C (Q.coeff 0) := by
    intro Q hq0 hq1; ext m; by_cases hm : m = 0
    · subst hm; simp
    · rw [coeff_C, ite_eq_right_iff.mpr (fun h => absurd h.symm hm)]
      by_contra hne
      have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 (mem_support_iff.mpr hne)).trans hq0.le)
      have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 (mem_support_iff.mpr hne)).trans hq1.le)
      exact hm (Finsupp.ext fun i => by fin_cases i; exact hm0; exact hm1)
  set q11 := pderiv (1 : Fin 2) (pderiv 0 P)
  set q10 := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) (pderiv 0 P)
  set q01 := pderiv (1 : Fin 2) (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 0 0) P)
  set q00 := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 0 0) P)
  refine ⟨q11.coeff 0, q10.coeff 0, q01.coeff 0, q00.coeff 0, ?_⟩
  conv_lhs =>
    rw [h0, h1a, h1b,
      hconst q11 (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 1 0 _).trans h10.le)) h11,
      hconst q10 (Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le 1 0 _).trans h10.le)) h01,
      hconst q01 (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 1 0 _).trans h00.le)) h12,
      hconst q00 (Nat.eq_zero_of_le_zero ((degreeOf_aeval_update_zero_le 1 0 _).trans h00.le)) h02]
  ring

/-- Nondegeneracy `a * e - b * d ≠ 0` for an irreducible bilinear polynomial `c₀₂ : MvPolynomial (Fin 2) K`. -/
private theorem bilinear_det_ne_zero_oe {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hd0 : c₀₂.degreeOf 0 = 1) (hd1 : c₀₂.degreeOf 1 = 1)
    {a b d e : K} (heq : c₀₂ = C a * X 0 * X 1 + C b * X 0 + C d * X 1 + C e) :
    a * e - b * d ≠ 0 := by
  intro hdet
  by_cases ha : a = 0
  · have hbd : b * d = 0 := by linear_combination -hdet + ha * e
    rcases mul_eq_zero.mp hbd with hb | hd
    · have h0 : c₀₂.degreeOf 0 = 0 := by
        rw [heq, ha, hb]; simp only [map_zero, zero_mul, zero_add]
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
          ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp)) (by rw [degreeOf_C])))
      omega
    · have h1 : c₀₂.degreeOf 1 = 0 := by
        rw [heq, ha, hd]; simp only [map_zero, zero_mul, zero_add, add_zero]
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
          ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp)) (by rw [degreeOf_C])))
      omega
  · have hfac : c₀₂ = (X 0 + C (a⁻¹ * d)) * (C a * X 1 + C b) := by
      have hae : a * e = b * d := sub_eq_zero.mp hdet
      have h1 : (C a * C (a⁻¹ * d) : MvPolynomial (Fin 2) K) = C d := by
        rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      have h2 : (C (a⁻¹ * d) * C b : MvPolynomial (Fin 2) K) = C e := by
        rw [← map_mul, show a⁻¹ * d * b = a⁻¹ * (b * d) by ring, ← hae, ← mul_assoc,
          inv_mul_cancel₀ ha, one_mul]
      rw [heq]; linear_combination -h1 * X 1 - h2
    rcases hc₂.isUnit_or_isUnit hfac with hu1 | hu2
    · obtain ⟨v, hv⟩ := hu1.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have h0 := degreeOf_mul_eq (n := (0 : Fin 2)) hu1.ne_zero hv0
      rw [hv, degreeOf_one] at h0
      have hc1 : (X 0 + C (a⁻¹ * d) : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
        simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ]
      have := le_degreeOf_of_mem_support (0 : Fin 2) (mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero))
      simp only [Finsupp.single_eq_same] at this; omega
    · obtain ⟨v, hv⟩ := hu2.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have h1 := degreeOf_mul_eq (n := (1 : Fin 2)) hu2.ne_zero hv0
      rw [hv, degreeOf_one] at h1
      have hc1 : (C a * X 1 + C b : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 1) = a := by
        simp [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ]
      have := le_degreeOf_of_mem_support (1 : Fin 2) (mem_support_iff.mpr (by rw [hc1]; exact ha))
      simp only [Finsupp.single_eq_same] at this; omega

set_option maxHeartbeats 800000 in
/-- **Theorem 121.4 (`docs/conjectures/o2-jet-tower.md` §121, Möbius exit)**:
Over an algebraically closed characteristic-zero field `K`, no `GoodRule R` with a Möbius-exit
doubly singular D2 level factorization (`c₀₂` irreducible of bidegree `(1, 1)`, `c₀ = rename midToRight c₀₂`,
`c₀₂ ∣ ς₂`) has outer-edge lower gradient `ψ'(q) e₄` or `ψ'(q) e₆` at the generic level datum. -/
theorem false_of_goodRule_mobius_outerEdge [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {ς₂ c₀₂ : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid ς₂ * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1)
    (hc₀ : Irreducible c₀) (hc₀_d2 : c₀.degreeOf 2 = 1) (hς₂_ne : ς₂ ≠ 0)
    (hc₀₂ : Irreducible c₀₂) (hc₀₂_d0 : c₀₂.degreeOf 0 = 1) (hc₀₂_d1 : c₀₂.degreeOf 1 = 1)
    (hc_eq : c₀ = rename midToRight c₀₂) (hc_dvd : c₀₂ ∣ ς₂)
    (hOuter :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
      let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
      let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      (∃ g : L, ∀ k : Fin 6,
        aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) =
        -(a * (![0, 0, 0, g, 0, 0] : Fin 6 → L) k)) ∨
      (∃ g : L, ∀ k : Fin 6,
        aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) =
        -(a * (![0, 0, 0, 0, 0, g] : Fin 6 → L) k))) : False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  let L := LevelField K
  let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
  let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
  let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
  -- Express `c₀₂` in bilinear form `a X₀ X₁ + b X₀ + d X₁ + e` with `a e - b d ≠ 0`!
  obtain ⟨a, b, d, e, hc₂_eq⟩ := bilinear_fin2_oe (le_of_eq hc₀₂_d0) (le_of_eq hc₀₂_d1)
  have hdet : a * e - b * d ≠ 0 := bilinear_det_ne_zero_oe hc₀₂ hc₀₂_d0 hc₀₂_d1 hc₂_eq
  -- Identify `aeval ![p, q, 0] c₀A = a * q + d` and `aeval ![p, q, 0] c₀B = b * q + e`!
  have hc₀_eq : c₀ = C a * X 1 * X 2 + C b * X 1 + C d * X 2 + C e := by
    rw [hc_eq, hc₂_eq]; simp [midToRight]
  have hc₀A_eq : c₀A = C a * X 1 + C d := by
    dsimp only [c₀A]; rw [hc₀_eq]
    simp [Derivation.leibniz, pderiv_X, pderiv_C]
  have hc₀B_eq : c₀B = C b * X 1 + C e := by
    dsimp only [c₀B]; rw [hc₀_eq]
    simp [update]
  have hc₀A_ev : aeval (![p, q, 0] : Fin 3 → L) c₀A = algebraMap K L a * q + algebraMap K L d := by
    rw [hc₀A_eq]; simp
  have hc₀B_ev : aeval (![p, q, 0] : Fin 3 → L) c₀B = algebraMap K L b * q + algebraMap K L e := by
    rw [hc₀B_eq]; simp
  have hden_ne : algebraMap K L a * q + algebraMap K L d ≠ 0 := by
    rw [← hc₀A_ev]; intro h0
    have h1 : emb (C a * X 2 + C d) = 0 := by
      have hvec : (![x, p, q] : Fin 3 → L) = fun i => emb (X i) := by funext i; fin_cases i <;> rfl
      rw [← aeval_levelField_X, ← hvec]
      simpa [hc₀A_eq] using h0
    have hpoly : (C a * X 2 + C d : MvPolynomial (Fin 3) K) = 0 := hemb_inj (h1.trans (map_zero _).symm)
    have ha0 : a = 0 := by
      have := congrArg (fun Q : MvPolynomial (Fin 3) K => Q.coeff (Finsupp.single 2 1)) hpoly
      simpa [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] using this
    have hd0 : d = 0 := by
      have := congrArg (fun Q : MvPolynomial (Fin 3) K => Q.coeff 0) hpoly
      simpa [MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_succ] using this
    exact hdet (by rw [ha0, hd0]; ring)
  -- Convert the vanishing of `(∂_j B)(x, p³, q³) + y * (∂_j A)(x, p³, q³) = 0` in `L` to a polynomial identity in `K[X₀, X₁, X₂]`!
  let L7 : Fin 7 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 1, X 1, X 2, X 2, X 2]
  have hgrad_poly : ∀ j : Fin 7,
      aeval (lowerLevel7 x p q) (pderiv j (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv j (pivot7Free R)) = 0 →
      (C a * X 2 + C d) * aeval L7 (pderiv j (const7Free R)) -
        (C b * X 2 + C e) * aeval L7 (pderiv j (pivot7Free R)) = 0 := by
    intro j hj
    apply hemb_inj; rw [map_zero]
    have hvec : (![x, p, q] : Fin 3 → L) = fun i => emb (X i) := by funext i; fin_cases i <;> rfl
    have hevL7 : ∀ P : MvPolynomial (Fin 7) K, emb (aeval L7 P) = aeval (lowerLevel7 x p q) P := fun P => by
      rw [← aeval_levelField_X, ← hvec, aeval_comp_aeval]
      congr 2; funext i; fin_cases i <;> simp [L7, lowerLevel7]
    rw [map_sub, map_mul, map_mul, hevL7, hevL7]
    have h1 : emb (C a * X 2 + C d) = algebraMap K L a * q + algebraMap K L d := by
      simp [emb, q]; rfl
    have h2 : emb (C b * X 2 + C e) = algebraMap K L b * q + algebraMap K L e := by
      simp [emb, q]; rfl
    rw [h1, h2]
    have hy_mul : (algebraMap K L a * q + algebraMap K L d) * y = -(algebraMap K L b * q + algebraMap K L e) := by
      dsimp only [y]; rw [hc₀A_ev, hc₀B_ev, mul_div_cancel₀ _ hden_ne]
    linear_combination (algebraMap K L a * q + algebraMap K L d) * hj -
      aeval (lowerLevel7 x p q) (pderiv j (pivot7Free R)) * hy_mul
  -- Also note `levelPoly R ≠ 0`!
  have hL_ne : levelPoly R ≠ 0 := by
    rw [hfac]
    have h1 : rename embLeft S₀ ≠ 0 := fun h0 =>
      hS₀.ne_zero (rename_injective embLeft (by decide) (h0.trans (map_zero _).symm))
    have h2 : rename embMid ς₂ ≠ 0 := fun h0 =>
      hς₂_ne (rename_injective embMid (by decide) (h0.trans (map_zero _).symm))
    have h3 : rename embRight c₀ ≠ 0 := fun h0 =>
      hc₀.ne_zero (rename_injective embRight (by decide) (h0.trans (map_zero _).symm))
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  -- Helper: once we have `R'`, `κ ≠ 0`, `c`, `GoodRule R'`, `levelPoly R' ≠ 0`,
  -- `W_e'|_{L₇} = 0` (`e ∈ {4, 6}`), `A'|_{M_γ} = 0`, and `(∂_j W_e')|_{L₇} = 0` for all `j ∈ {1,2,3,4,5,6} \ {e}`,
  -- conclude `False` via `false_of_goodRule_affine_outerEdge_e4` or `_e6`!
  have hfinish : ∀ (R' : MvPolynomial (Fin 8) K) (κ c : K),
      GoodRule R' → κ ≠ 0 → levelPoly R' ≠ 0 →
      aeval L7 (const7Free R' + (C κ * X 4 + C c) * pivot7Free R') = 0 →
      aeval (![X 0, X 1, X 1, X 1, C κ * X 1 + C c, C κ * X 1 + C c, C κ * X 1 + C c] :
        Fin 7 → MvPolynomial (Fin 2) K) (pivot7Free R') = 0 →
      ((∀ j : Fin 7, j ∈ ({1, 2, 3, 5, 6} : Finset (Fin 7)) →
          aeval L7 (pderiv j (const7Free R' + (C κ * X 4 + C c) * pivot7Free R')) = 0) ∨
       (∀ j : Fin 7, j ∈ ({1, 2, 3, 4, 5} : Finset (Fin 7)) →
          aeval L7 (pderiv j (const7Free R' + (C κ * X 6 + C c) * pivot7Free R')) = 0)) →
      False := by
    intro R' κ c hGood' hκ hL'_ne hW4_L7 hA'_Mg hside
    -- First show `aeval L7 (pivot7Free R') ≠ 0`!
    have hA'_L7 : aeval L7 (pivot7Free R') ≠ 0 := by
      intro h0
      have hrenA : rename levelMap7 (pivot7Free R') = 0 := by
        have hcomp : rename (![0, 1, 2] : Fin 3 → Fin 4) (aeval L7 (pivot7Free R')) =
            rename levelMap7 (pivot7Free R') := by
          rw [rename_eq_aeval_X, aeval_comp_aeval, rename_eq_aeval_X]
          congr 2; funext i; fin_cases i <;> simp [L7, levelMap7]
        rw [← hcomp, h0, map_zero]
      have hrenB : rename levelMap7 (const7Free R') = 0 := by
        have hB0 : aeval L7 (const7Free R') = 0 := by
          simp only [map_add, map_mul, h0, mul_zero, add_zero] at hW4_L7; exact hW4_L7
        have hcomp : rename (![0, 1, 2] : Fin 3 → Fin 4) (aeval L7 (const7Free R')) =
            rename levelMap7 (const7Free R') := by
          rw [rename_eq_aeval_X, aeval_comp_aeval, rename_eq_aeval_X]
          congr 2; funext i; fin_cases i <;> simp [L7, levelMap7]
        rw [← hcomp, hB0, map_zero]
      have hL0 := levelPoly_eq_X3_mul_add hGood'.1
      rw [hrenA, hrenB, mul_zero, add_zero] at hL0
      exact hL'_ne hL0
    -- Deduce `∂₀` and `∂₄` (or `∂₆`) on `L₇` by differentiating `aeval L7 W' = 0`!
    have hW6_L7 : aeval L7 (const7Free R' + (C κ * X 6 + C c) * pivot7Free R') = 0 := by
      simpa only [map_add, map_mul, aeval_X, aeval_C, L7, Matrix.cons_val] using hW4_L7
    have h0_of_L7 : ∀ W' : MvPolynomial (Fin 7) K, aeval L7 W' = 0 → aeval L7 (pderiv 0 W') = 0 := fun W' hW' => by
      have h := congrArg (pderiv (0 : Fin 3)) hW'
      rw [map_zero, pderiv_aeval_oe, Finset.sum_eq_single (0 : Fin 7)] at h
      · simpa [L7, pderiv_X] using h
      · intro k _ hk; fin_cases k <;> simp [L7, pderiv_X] at hk ⊢
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have h456_of_L7 : ∀ W' : MvPolynomial (Fin 7) K, aeval L7 W' = 0 →
        aeval L7 (pderiv 4 W') + aeval L7 (pderiv 5 W') + aeval L7 (pderiv 6 W') = 0 := fun W' hW' => by
      have h := congrArg (pderiv (2 : Fin 3)) hW'
      rw [map_zero, pderiv_aeval_oe] at h
      have hsum : ∑ i : Fin 7, aeval L7 (pderiv i W') * pderiv (2 : Fin 3) (L7 i) =
          aeval L7 (pderiv 4 W') + aeval L7 (pderiv 5 W') + aeval L7 (pderiv 6 W') := by
        simp [Fin.sum_univ_seven, L7, pderiv_X]
      rwa [hsum] at h
    rcases hside with h4 | h6
    · refine false_of_goodRule_affine_outerEdge_e4 hGood' hκ hW4_L7 (fun j => ?_) hA'_L7 hA'_Mg
      fin_cases j
      · exact h0_of_L7 _ hW4_L7
      · exact h4 1 (by simp)
      · exact h4 2 (by simp)
      · exact h4 3 (by simp)
      · have hs := h456_of_L7 _ hW4_L7
        rw [h4 5 (by simp), h4 6 (by simp), add_zero, add_zero] at hs; exact hs
      · exact h4 5 (by simp)
      · exact h4 6 (by simp)
    · refine false_of_goodRule_affine_outerEdge_e6 hGood' hκ hW6_L7 (fun j => ?_) hA'_L7 hA'_Mg
      fin_cases j
      · exact h0_of_L7 _ hW6_L7
      · exact h6 1 (by simp)
      · exact h6 2 (by simp)
      · exact h6 3 (by simp)
      · exact h6 4 (by simp)
      · exact h6 5 (by simp)
      · have hs := h456_of_L7 _ hW6_L7
        rw [h6 4 (by simp), h6 5 (by simp), zero_add, zero_add] at hs; exact hs
  -- Now split on `a = 0` (already affine!) vs `a ≠ 0` (conjugate fixed point `t₀` to `∞` via `g = (t₀, 1, 1, 0)`)!
  by_cases ha : a = 0
  · have hbd : b * d ≠ 0 := fun h0 => hdet (by rw [ha, zero_mul, h0, sub_self])
    have hb : b ≠ 0 := left_ne_zero_of_mul hbd
    have hd : d ≠ 0 := right_ne_zero_of_mul hbd
    let κ : K := -b / d; let c : K := -e / d
    have hκ : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hd
    have hW4_L7 : aeval L7 (const7Free R + (C κ * X 4 + C c) * pivot7Free R) = 0 := by
      have h1 := congrArg (aeval (![X 0, X 1, X 2, C κ * X 2 + C c] : Fin 4 → MvPolynomial (Fin 3) K))
        (levelPoly_eq_X3_mul_add hGood.1)
      rw [hfac, hc_eq] at h1
      simp only [map_add, map_mul, aeval_rename, aeval_X] at h1
      have hc0_z : aeval ((![X 0, X 1, X 2, C κ * X 2 + C c] : Fin 4 → MvPolynomial (Fin 3) K) ∘ embRight ∘ midToRight)
          c₀₂ = 0 := by
        rw [hc₂_eq, ha]
        simp only [map_add, map_mul, aeval_C, aeval_X, map_zero, zero_mul, zero_add,
          Function.comp_apply, embRight, midToRight, Matrix.cons_val, MvPolynomial.algebraMap_eq, κ, c]
        have h1' : (C d * C (-b / d) : MvPolynomial (Fin 3) K) = C (-b) := by rw [← map_mul, mul_div_cancel₀ _ hd]
        have h2' : (C d * C (-e / d) : MvPolynomial (Fin 3) K) = C (-e) := by rw [← map_mul, mul_div_cancel₀ _ hd]
        simp only [map_neg] at h1' h2'
        linear_combination h1' * X 2 + h2'
      rw [Function.comp_assoc, hc0_z, mul_zero] at h1
      have hcomp : (![X 0, X 1, X 2, C κ * X 2 + C c] : Fin 4 → MvPolynomial (Fin 3) K) ∘ levelMap7 = L7 := by
        funext i; fin_cases i <;> rfl
      rw [hcomp] at h1
      simp only [Matrix.cons_val] at h1
      simp only [map_add, map_mul, aeval_X, aeval_C, L7, Matrix.cons_val, MvPolynomial.algebraMap_eq]
      linear_combination -h1
    have hA_Mg : aeval (![X 0, X 1, X 1, X 1, C κ * X 1 + C c, C κ * X 1 + C c, C κ * X 1 + C c] :
        Fin 7 → MvPolynomial (Fin 2) K) (pivot7Free R) = 0 := by
      have hpiv := pderiv_3_levelPoly hGood.1
      rw [hfac] at hpiv
      obtain ⟨qς, hqς⟩ := hc_dvd
      have h1 := congrArg (aeval (![X 0, X 1, C κ * X 1 + C c, 0] : Fin 4 → MvPolynomial (Fin 2) K)) hpiv
      have hpd_L : pderiv (3 : Fin 4) (rename embLeft S₀) = 0 :=
        pderiv_eq_zero_of_notMem_vars fun hm => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embLeft S₀ hm); fin_cases i <;> simp [embLeft] at hi
      have hpd_M : pderiv (3 : Fin 4) (rename embMid ς₂) = 0 :=
        pderiv_eq_zero_of_notMem_vars fun hm => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embMid ς₂ hm); fin_cases i <;> simp [embMid] at hi
      simp only [Derivation.leibniz, smul_eq_mul, hpd_L, hpd_M, mul_zero, add_zero] at h1
      rw [hqς] at h1
      simp only [map_mul, aeval_rename] at h1
      have hcomp : (![X 0, X 1, C κ * X 1 + C c, 0] : Fin 4 → MvPolynomial (Fin 2) K) ∘ levelMap7 =
          ![X 0, X 1, X 1, X 1, C κ * X 1 + C c, C κ * X 1 + C c, C κ * X 1 + C c] := by
        funext i; fin_cases i <;> rfl
      rw [hcomp] at h1
      have hc0_m : aeval ((![X 0, X 1, C κ * X 1 + C c, 0] : Fin 4 → MvPolynomial (Fin 2) K) ∘ embMid) c₀₂ = 0 := by
        rw [hc₂_eq, ha]
        simp only [map_add, map_mul, aeval_C, aeval_X, map_zero, zero_mul, zero_add,
          Function.comp_apply, embMid, Matrix.cons_val, MvPolynomial.algebraMap_eq, κ, c]
        have h1' : (C d * C (-b / d) : MvPolynomial (Fin 2) K) = C (-b) := by rw [← map_mul, mul_div_cancel₀ _ hd]
        have h2' : (C d * C (-e / d) : MvPolynomial (Fin 2) K) = C (-e) := by rw [← map_mul, mul_div_cancel₀ _ hd]
        simp only [map_neg] at h1' h2'
        linear_combination h1' * X 1 + h2'
      rw [hc0_m, zero_mul, mul_zero, zero_mul] at h1
      exact h1.symm
    have hpd_L7 : ∀ (j eIdx : Fin 7), j ≠ eIdx → eIdx = 4 ∨ eIdx = 6 →
        aeval (lowerLevel7 x p q) (pderiv j (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv j (pivot7Free R)) = 0 →
        aeval L7 (pderiv j (const7Free R + (C κ * X eIdx + C c) * pivot7Free R)) = 0 := by
      intro j eIdx hje heIdx hj
      have hp := hgrad_poly j hj
      rw [ha, map_zero, zero_mul, zero_add] at hp
      have hpd_eq : pderiv j (const7Free R + (C κ * X eIdx + C c) * pivot7Free R) =
          pderiv j (const7Free R) + (C κ * X eIdx + C c) * pderiv j (pivot7Free R) := by
        simp [Derivation.leibniz, pderiv_X, pderiv_C, Ne.symm hje]
      rw [hpd_eq, map_add, map_mul, map_add, map_mul, aeval_C, aeval_C, aeval_X]
      have hmul : C d * (aeval L7 (pderiv j (const7Free R)) +
          (C κ * L7 eIdx + C c) * aeval L7 (pderiv j (pivot7Free R))) = 0 := by
        have h1' : (C d * C (-b / d) : MvPolynomial (Fin 3) K) = C (-b) := by rw [← map_mul, mul_div_cancel₀ _ hd]
        have h2' : (C d * C (-e / d) : MvPolynomial (Fin 3) K) = C (-e) := by rw [← map_mul, mul_div_cancel₀ _ hd]
        simp only [map_neg] at h1' h2'
        have heIdx' : L7 eIdx = X 2 := by rcases heIdx with rfl | rfl <;> rfl
        rw [heIdx']
        linear_combination hp + (h1' * X 2 + h2') * aeval L7 (pderiv j (pivot7Free R))
      exact (mul_eq_zero.mp hmul).resolve_left (C_ne_zero.mpr hd)
    refine hfinish R κ c hGood hκ hL_ne hW4_L7 hA_Mg ?_
    rcases hOuter with ⟨g, hg⟩ | ⟨g, hg⟩
    · left; intro j hj
      have hj4 : j ≠ 4 := by fin_cases j <;> simp at hj ⊢
      have hval : aeval (lowerLevel7 x p q) (pderiv j (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv j (pivot7Free R)) = 0 := by
        fin_cases j <;> simp at hj
        · have h := hg 0; simp only [Matrix.cons_val_zero, mul_zero, neg_zero] at h; exact h
        · have h := hg 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, neg_zero] at h; exact h
        · have h := hg 2; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
        · have h := hg 4; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
        · have h := hg 5; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
      exact hpd_L7 j 4 hj4 (Or.inl rfl) hval
    · right; intro j hj
      have hj6 : j ≠ 6 := by fin_cases j <;> simp at hj ⊢
      have hval : aeval (lowerLevel7 x p q) (pderiv j (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv j (pivot7Free R)) = 0 := by
        fin_cases j <;> simp at hj
        · have h := hg 0; simp only [Matrix.cons_val_zero, mul_zero, neg_zero] at h; exact h
        · have h := hg 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, neg_zero] at h; exact h
        · have h := hg 2; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
        · have h := hg 3; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
        · have h := hg 4; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
      exact hpd_L7 j 6 hj6 (Or.inr rfl) hval
  · -- `a ≠ 0`: conjugate a fixed point `t₀` of `a t² + (b + d) t + e = 0` to `∞` via `g = (t₀, 1, 1, 0)`!
    let qpoly : Polynomial K :=
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b + d) * Polynomial.X + Polynomial.C e
    have hdeg_q : qpoly.degree ≠ 0 := by
      have hnd : qpoly.natDegree = 2 := by
        have h1 : (Polynomial.C a * Polynomial.X ^ 2).natDegree = 2 := Polynomial.natDegree_C_mul_X_pow 2 a ha
        have h2 : (Polynomial.C (b + d) * Polynomial.X + Polynomial.C e).natDegree < 2 :=
          lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
            (max_lt (lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp)) (by simp))
        rw [show qpoly = Polynomial.C a * Polynomial.X ^ 2 +
              (Polynomial.C (b + d) * Polynomial.X + Polynomial.C e) by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hnd; omega), hnd]
      decide
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root qpoly hdeg_q
    have hroot : a * t₀ ^ 2 + (b + d) * t₀ + e = 0 := by simpa [qpoly, Polynomial.IsRoot] using ht₀
    have hprod_ne : (a * t₀ + d) * (a * t₀ + b) ≠ 0 := by
      have hid : (a * t₀ + d) * (a * t₀ + b) = a * (a * t₀ ^ 2 + (b + d) * t₀ + e) - (a * e - b * d) := by ring
      rw [hid, hroot, mul_zero, zero_sub]; exact neg_ne_zero.mpr hdet
    have hA_ne : a * t₀ + d ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hB_ne : a * t₀ + b ≠ 0 := right_ne_zero_of_mul hprod_ne
    let g : K × K × K × K := (t₀, 1, 1, 0)
    have hg : gdet g ≠ 0 := by simp [g, gdet]
    let R' := cubePull R (fun _ ↦ g)
    have hGood' : GoodRule R' := goodRule_cubePull_const_of_gdet hGood hg
    have hL'_ne : levelPoly R' ≠ 0 := fun h0 => hL_ne ((typeAlpha_cubePull_const_iff hGood.1 hg).mp h0)
    let κ : K := -(a * t₀ + d) / (a * t₀ + b)
    let c : K := -a / (a * t₀ + b)
    have hκ : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hA_ne) hB_ne
    have hc₂_zero_at : ∀ s t : K, s ≠ 0 → t ≠ 0 → t = κ * s + c →
        eval ![t₀ + s⁻¹, t₀ + t⁻¹] c₀₂ = 0 := fun s t hs ht hts => by
      rw [hc₂_eq]
      simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hlin : (a * t₀ + d) * s + (a * t₀ + b) * t + a = 0 := by
        rw [hts]; simp only [κ, c]; field_simp [hB_ne]; ring
      have hmul : s * t * (a * (t₀ + s⁻¹) * (t₀ + t⁻¹) + b * (t₀ + s⁻¹) + d * (t₀ + t⁻¹) + e) =
          (a * t₀ ^ 2 + (b + d) * t₀ + e) * s * t + ((a * t₀ + d) * s + (a * t₀ + b) * t + a) := by
        field_simp [hs, ht]; ring
      rw [hroot, hlin, zero_mul, zero_mul, zero_add] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hs ht)
    -- Helper: polynomial in `MvPolynomial (Fin m) K` vanishing on open `{H ≠ 0}` is 0!
    have hzar : ∀ {m : ℕ} (P H : MvPolynomial (Fin m) K), H ≠ 0 →
        (∀ z : Fin m → K, eval z H ≠ 0 → eval z P = 0) → P = 0 := fun P H hH hev => by
      have hPH : P * H = 0 := MvPolynomial.funext fun z => by
        rw [map_mul, map_zero]
        by_cases hz : eval z H = 0
        · rw [hz, mul_zero]
        · rw [hev z hz, zero_mul]
      exact (mul_eq_zero.mp hPH).resolve_right hH
    have hlin_ne : ∀ {m : ℕ} (i : Fin m), (C κ * X i + C c : MvPolynomial (Fin m) K) ≠ 0 := fun i h0 => by
      have h1 := congrArg (MvPolynomial.eval (Pi.single i 1)) h0
      have h2 := congrArg (MvPolynomial.eval 0) h0
      simp only [map_add, map_mul, eval_C, eval_X, Pi.single_eq_same, Pi.zero_apply, map_zero,
        mul_one, mul_zero, zero_add] at h1 h2
      exact hκ (by linear_combination h1 - h2)
    -- 1) `W₄'|_{L₇} = 0`!
    have hW4_L7 : aeval L7 (const7Free R' + (C κ * X 4 + C c) * pivot7Free R') = 0 := by
      refine hzar _ (X 0 * X 1 * X 2 * (C κ * X 2 + C c))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) (hlin_ne 2)) fun u hu => ?_
      simp only [map_mul, map_add, eval_X, eval_C] at hu
      have hu0 : u 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
      have hu1 : u 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
      have hu2 : u 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
      have hu3 : κ * u 2 + c ≠ 0 := right_ne_zero_of_mul hu
      have hev_L : eval ![u 0, u 1, u 2, κ * u 2 + c] (levelPoly R') =
          eval u (aeval L7 (const7Free R' + (C κ * X 4 + C c) * pivot7Free R')) := by
        have hae_ev : ∀ P : MvPolynomial (Fin 7) K, eval u (aeval L7 P) = eval (fun i => eval u (L7 i)) P := fun P => by
          induction P using MvPolynomial.induction_on with
          | C r => simp
          | add f g hf hg => simp only [map_add, hf, hg]
          | mul_X f i hf => simp only [map_mul, aeval_X, eval_X, hf]
        rw [levelPoly_eq_X3_mul_add hGood'.1, hae_ev]
        simp only [map_add, map_mul, eval_X, eval_rename, eval_C]
        have h1 : (![u 0, u 1, u 2, κ * u 2 + c] : Fin 4 → K) ∘ levelMap7 = fun i => eval u (L7 i) := by
          funext i; fin_cases i <;> simp [L7, levelMap7]
        rw [h1]; simp [L7]; ring
      rw [← hev_L, eval_levelPoly_cubePull_const hGood.1 g ![u 0, u 1, u 2, κ * u 2 + c]
        (fun i => by fin_cases i <;> simp [g, hu0, hu1, hu2, hu3]), hfac, hc_eq]
      simp only [map_mul, eval_rename]
      have hvec : (fun i : Fin 4 => (g.1 * (![u 0, u 1, u 2, κ * u 2 + c] : Fin 4 → K) i + g.2.1) /
          (g.2.2.1 * (![u 0, u 1, u 2, κ * u 2 + c] : Fin 4 → K) i + g.2.2.2)) ∘ embRight ∘ midToRight =
          ![t₀ + (u 2)⁻¹, t₀ + (κ * u 2 + c)⁻¹] := by
        funext i; fin_cases i <;> (simp [g, embRight, midToRight]; field_simp [hu2, hu3])
      rw [Function.comp_assoc, hvec, hc₂_zero_at (u 2) (κ * u 2 + c) hu2 hu3 rfl, mul_zero, mul_zero]
    -- 2) `A'|_{M_γ} = 0`!
    have hA'_Mg : aeval (![X 0, X 1, X 1, X 1, C κ * X 1 + C c, C κ * X 1 + C c, C κ * X 1 + C c] :
        Fin 7 → MvPolynomial (Fin 2) K) (pivot7Free R') = 0 := by
      -- Since `levelPoly R'` vanishes on `{X 2 = κ X 1 + c}`, its `X 3`-coeff (`pivot7Free R'`) vanishes on `M_γ`!
      have hL'_M : aeval (![X 0, X 1, C κ * X 1 + C c, X 3] : Fin 4 → MvPolynomial (Fin 4) K) (levelPoly R') = 0 := by
        refine hzar _ (X 0 * X 1 * (C κ * X 1 + C c) * X 3)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (hlin_ne 1)) (X_ne_zero 3)) fun u hu => ?_
        simp only [map_mul, map_add, eval_X, eval_C] at hu
        have hu0 : u 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
        have hu1 : u 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
        have hu2 : κ * u 1 + c ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
        have hu3 : u 3 ≠ 0 := right_ne_zero_of_mul hu
        have hev_ae : ∀ Q : MvPolynomial (Fin 4) K,
            eval u (aeval (![X 0, X 1, C κ * X 1 + C c, X 3] : Fin 4 → MvPolynomial (Fin 4) K) Q) =
            eval ![u 0, u 1, κ * u 1 + c, u 3] Q := fun Q => by
          induction Q using MvPolynomial.induction_on with
          | C r => simp
          | add f g hf hg => simp only [map_add, hf, hg]
          | mul_X f i hf => simp only [map_mul, aeval_X, eval_X, hf]; fin_cases i <;> simp
        rw [hev_ae, eval_levelPoly_cubePull_const hGood.1 g ![u 0, u 1, κ * u 1 + c, u 3]
          (fun i => by fin_cases i <;> simp [g, hu0, hu1, hu2, hu3]), hfac]
        obtain ⟨qς, hqς⟩ := hc_dvd
        rw [hqς]; simp only [map_mul, eval_rename]
        have hvec : (fun i : Fin 4 => (g.1 * (![u 0, u 1, κ * u 1 + c, u 3] : Fin 4 → K) i + g.2.1) /
            (g.2.2.1 * (![u 0, u 1, κ * u 1 + c, u 3] : Fin 4 → K) i + g.2.2.2)) ∘ embMid =
            ![t₀ + (u 1)⁻¹, t₀ + (κ * u 1 + c)⁻¹] := by
          funext i; fin_cases i <;> (simp [g, embMid]; field_simp [hu1, hu2])
        rw [hvec, hc₂_zero_at (u 1) (κ * u 1 + c) hu1 hu2 rfl, zero_mul, mul_zero, zero_mul, mul_zero]
      have hpd := congrArg (pderiv (3 : Fin 4)) hL'_M
      rw [map_zero, pderiv_aeval_oe, Finset.sum_eq_single (3 : Fin 4)] at hpd
      · simp only [Matrix.cons_val, pderiv_X_self, mul_one, pderiv_3_levelPoly hGood'.1, aeval_rename] at hpd
        have h2 := congrArg (aeval (![X 0, X 1, 0, 0] : Fin 4 → MvPolynomial (Fin 2) K)) hpd
        rw [map_zero, aeval_comp_aeval] at h2
        have hcomp : (fun i : Fin 7 => aeval (![X 0, X 1, 0, 0] : Fin 4 → MvPolynomial (Fin 2) K)
            ((![X 0, X 1, C κ * X 1 + C c, X 3] : Fin 4 → MvPolynomial (Fin 4) K) ∘ levelMap7 <| i)) =
            ![X 0, X 1, X 1, X 1, C κ * X 1 + C c, C κ * X 1 + C c, C κ * X 1 + C c] := by
          funext i; fin_cases i <;> simp [levelMap7]
        rwa [hcomp] at h2
      · intro k _ hk; fin_cases k <;> simp [pderiv_X, pderiv_C, Derivation.leibniz] at hk ⊢
      · intro h0; exact absurd (Finset.mem_univ _) h0
    -- 3) Transport the vanishing partial derivatives `(∂_j W_e')|_{L₇} = 0` (`j ≠ e`) via `eval_pderiv_cubePull_inv_shift`!
    have hpd_L7' : ∀ (j eIdx : Fin 7), j ≠ eIdx → eIdx = 4 ∨ eIdx = 6 →
        aeval (lowerLevel7 x p q) (pderiv j (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv j (pivot7Free R)) = 0 →
        aeval L7 (pderiv j (const7Free R' + (C κ * X eIdx + C c) * pivot7Free R')) = 0 := by
      intro j eIdx hje heIdx hj
      have hpoly := hgrad_poly j hj
      have hpd_eq : pderiv j (const7Free R' + (C κ * X eIdx + C c) * pivot7Free R') =
          pderiv j (const7Free R') + (C κ * X eIdx + C c) * pderiv j (pivot7Free R') := by
        simp [Derivation.leibniz, pderiv_X, pderiv_C, Ne.symm hje]
      rw [hpd_eq]
      -- Open locus: `u 0 ≠ 0, u 1 ≠ 0, u 2 ≠ 0, κ * u 2 + c ≠ 0, a * (t₀ * u 2 + 1) + d * u 2 ≠ 0`!
      have hden_poly_ne : (C (a * t₀ + d) * X 2 + C a : MvPolynomial (Fin 3) K) ≠ 0 := fun h0 => by
        have := congrArg (MvPolynomial.eval 0) h0; simp [ha] at this
      refine hzar _ (X 0 * X 1 * X 2 * (C κ * X 2 + C c) * (C (a * t₀ + d) * X 2 + C a))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2))
          (hlin_ne 2)) hden_poly_ne) fun u hu => ?_
      simp only [map_mul, map_add, eval_X, eval_C] at hu
      have hu0 : u 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu)))
      have hu1 : u 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu)))
      have hu2 : u 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
      have hu3 : κ * u 2 + c ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
      have hden_u : (a * t₀ + d) * u 2 + a ≠ 0 := right_ne_zero_of_mul hu
      let w : Fin 8 → K := ![u 0, u 1, u 1, u 1, u 2, u 2, u 2, κ * u 2 + c]
      have hw : ∀ k : Fin 8, w k ≠ 0 := fun k => by fin_cases k <;> simp [w, hu0, hu1, hu2, hu3]
      have hpd_R' : eval w (pderiv j.castSucc R') =
          eval u (aeval L7 (pderiv j (const7Free R') + (C κ * X eIdx + C c) * pderiv j (pivot7Free R'))) := by
        have h1 := congrArg (pderiv j.castSucc) (eq_X7_mul_pivot7Free_add_const7Free hGood'.1)
        have hpd_ren : ∀ F : MvPolynomial (Fin 7) K,
            pderiv j.castSucc (rename Fin.castSucc F) = rename Fin.castSucc (pderiv j F) := fun F => by
          rw [pderiv_rename_fin, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Fin.castSucc_inj, hkj]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, hpd_ren,
          Pi.single_eq_of_ne (show (7 : Fin 8) ≠ j.castSucc from (Fin.castSucc_ne_last j).symm),
          mul_zero, add_zero] at h1
        have hae_ev : ∀ P : MvPolynomial (Fin 7) K, eval u (aeval L7 P) = eval (fun i => eval u (L7 i)) P := fun P => by
          induction P using MvPolynomial.induction_on with
          | C r => simp
          | add f g hf hg => simp only [map_add, hf, hg]
          | mul_X f i hf => simp only [map_mul, aeval_X, eval_X, hf]
        have heIdx_u : eval u (L7 eIdx) = u 2 := by rcases heIdx with rfl | rfl <;> simp [L7]
        have hcomp : w ∘ Fin.castSucc = fun i => eval u (L7 i) := by funext i; fin_cases i <;> simp [w, L7]
        rw [h1, hae_ev]
        simp only [map_add, map_mul, eval_X, eval_C, eval_rename, hcomp, heIdx_u]
        change (κ * u 2 + c) * _ + _ = _; ring
      rw [← hpd_R', show R' = cubePull R (fun _ ↦ (t₀, 1, 1, 0)) from rfl,
        eval_pderiv_cubePull_inv_shift hGood.1 t₀ j.castSucc w hw]
      let u_pt : Fin 8 → K := fun k => t₀ + (w k)⁻¹
      -- Show `eval u_pt R = 0` and `eval u_pt (pderiv j.castSucc R) = 0`!
      have hev_R : eval u_pt R = 0 := by
        have h1 : eval ![t₀ + (u 0)⁻¹, t₀ + (u 1)⁻¹, t₀ + (u 2)⁻¹, t₀ + (κ * u 2 + c)⁻¹] (levelPoly R) =
            eval u_pt R := by
          rw [levelPoly, eval_rename]; congr 2; funext i; fin_cases i <;> rfl
        rw [← h1, hfac, hc_eq]
        simp only [map_mul, eval_rename]
        have hcomp : (![t₀ + (u 0)⁻¹, t₀ + (u 1)⁻¹, t₀ + (u 2)⁻¹, t₀ + (κ * u 2 + c)⁻¹] : Fin 4 → K) ∘
            embRight ∘ midToRight = ![t₀ + (u 2)⁻¹, t₀ + (κ * u 2 + c)⁻¹] := by
          funext i; fin_cases i <;> rfl
        rw [Function.comp_assoc, hcomp, hc₂_zero_at (u 2) (κ * u 2 + c) hu2 hu3 rfl, mul_zero]
      have hev_pdR : eval u_pt (pderiv j.castSucc R) = 0 := by
        have h1 := congrArg (pderiv j.castSucc) (eq_X7_mul_pivot7Free_add_const7Free hGood.1)
        have hpd_ren : ∀ F : MvPolynomial (Fin 7) K,
            pderiv j.castSucc (rename Fin.castSucc F) = rename Fin.castSucc (pderiv j F) := fun F => by
          rw [pderiv_rename_fin, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Fin.castSucc_inj, hkj]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, hpd_ren,
          Pi.single_eq_of_ne (show (7 : Fin 8) ≠ j.castSucc from (Fin.castSucc_ne_last j).symm),
          mul_zero, add_zero] at h1
        rw [h1, map_add, map_mul, eval_X, eval_rename, eval_rename]
        have hrel := congrArg (MvPolynomial.eval ![t₀ + (u 0)⁻¹, t₀ + (u 1)⁻¹, t₀ + (u 2)⁻¹]) hpoly
        rw [map_zero, map_sub, map_mul, map_mul] at hrel
        have hae_u : ∀ P : MvPolynomial (Fin 7) K,
            eval ![t₀ + (u 0)⁻¹, t₀ + (u 1)⁻¹, t₀ + (u 2)⁻¹] (aeval L7 P) = eval (u_pt ∘ Fin.castSucc) P := fun P => by
          induction P using MvPolynomial.induction_on with
          | C r => simp
          | add f g hf hg => simp only [map_add, hf, hg]
          | mul_X f i hf => simp only [map_mul, aeval_X, eval_X, hf]; fin_cases i <;> simp [L7, u_pt, w]
        rw [hae_u, hae_u] at hrel
        have hden_val : eval ![t₀ + (u 0)⁻¹, t₀ + (u 1)⁻¹, t₀ + (u 2)⁻¹] (C a * X 2 + C d) ≠ 0 := by
          simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val]
          have h1' : u 2 * (a * (t₀ + (u 2)⁻¹) + d) = (a * t₀ + d) * u 2 + a := by field_simp [hu2]; ring
          intro hz; rw [hz, mul_zero] at h1'; exact hden_u h1'.symm
        have hc2_z := hc₂_zero_at (u 2) (κ * u 2 + c) hu2 hu3 rfl
        rw [hc₂_eq] at hc2_z
        simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hc2_z
        have hprod : (a * (t₀ + (u 2)⁻¹) + d) *
            ((t₀ + (κ * u 2 + c)⁻¹) * eval (u_pt ∘ Fin.castSucc) (pderiv j (pivot7Free R)) +
              eval (u_pt ∘ Fin.castSucc) (pderiv j (const7Free R))) = 0 := by
          simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val] at hrel
          linear_combination hrel + eval (u_pt ∘ Fin.castSucc) (pderiv j (pivot7Free R)) * hc2_z
        change (t₀ + (κ * u 2 + c)⁻¹) * _ + _ = 0
        exact (mul_eq_zero.mp hprod).resolve_left (by simpa [map_add, map_mul, eval_C, eval_X, Matrix.cons_val] using hden_val)
      rw [hev_R, hev_pdR]; ring
    refine hfinish R' κ c hGood' hκ hL'_ne hW4_L7 hA'_Mg ?_
    rcases hOuter with ⟨g, hg⟩ | ⟨g, hg⟩
    · left; intro j hj
      have hj4 : j ≠ 4 := by fin_cases j <;> simp at hj ⊢
      have hval : aeval (lowerLevel7 x p q) (pderiv j (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv j (pivot7Free R)) = 0 := by
        fin_cases j <;> simp at hj
        · have h := hg 0; simp only [Matrix.cons_val_zero, mul_zero, neg_zero] at h; exact h
        · have h := hg 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, neg_zero] at h; exact h
        · have h := hg 2; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
        · have h := hg 4; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
        · have h := hg 5; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
      exact hpd_L7' j 4 hj4 (Or.inl rfl) hval
    · right; intro j hj
      have hj6 : j ≠ 6 := by fin_cases j <;> simp at hj ⊢
      have hval : aeval (lowerLevel7 x p q) (pderiv j (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv j (pivot7Free R)) = 0 := by
        fin_cases j <;> simp at hj
        · have h := hg 0; simp only [Matrix.cons_val_zero, mul_zero, neg_zero] at h; exact h
        · have h := hg 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, neg_zero] at h; exact h
        · have h := hg 2; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
        · have h := hg 3; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
        · have h := hg 4; simp only [Matrix.cons_val, mul_zero, neg_zero] at h; exact h
      exact hpd_L7' j 6 hj6 (Or.inr rfl) hval

end MobiusOuterEdge

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
