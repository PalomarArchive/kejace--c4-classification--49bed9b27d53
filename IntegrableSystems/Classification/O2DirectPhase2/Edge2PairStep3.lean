module

public import IntegrableSystems.Classification.O2DirectPhase2.Edge2PairStep12
public import IntegrableSystems.Classification.O2DirectPhase2.Edge2PairQ

/-!
# Phase 2 (`O2-EDGE2-PAIR`): Step 3 — `EqualSpan02`, `EqualSpan01`, and `Q` Reduction

Starting from the uniform canonical normal form produced by `edge2_uniform_normal`
(`Edge2PairStep12.lean`), where `P = eval4Hom Q (canA mode) (canB mode)` for one of the three
canonical modes:
* `Edge2CanMode.par c hc`: `(C c * X_{i_k} + X_{j_k}, 1)` (`c ≠ 0`),
* `Edge2CanMode.hypPos`: `(X_{i_k} * X_{j_k}, 1)`,
* `Edge2CanMode.hypNeg`: `(X_{i_k}, X_{j_k})`,

this file proves:
1. **`can_Q_props`**: `Q` is irreducible, full-support (`Q.vars = univ`), and for any cube `c`
   and any `R : MvPolynomial (Fin 4) K`, `aeval (Y c) R = 0 → Q ∣ R`.
2. **`edge2_can_equalSpan02`**: using `∂₅` (`x₁₂`) and `∂₆` (`x₁₃`) on Cubes `0, 2, 4, 5`
   (generic branch via the 2-term derivation `D = ∂₆ - (∂₆ Y₁^{(4)} / ∂₅ Y₁^{(4)}) ∂₅` +
   `exists_vars_subset_of_pderivFrac_eq_zero`; degenerate branch `∂₅ Y₁^{(4)} = 0` via explicit
   `(D, N) ∈ {(1, C c), (X 0, X 1), (X 0, -X 1)}`) together with `equalSpan02_of_div_Q`, proves
   `EqualSpan02 Q`.
3. **`edge2_can_equalSpan01`**: applying `edge2_can_equalSpan02` to `rename (Symmetry.gen 2) P`
   proves `EqualSpan01 Q` in 5 lines.
4. **`edge2_can_Q_linear_or_binomial`**: combining with `Edge2PairQ.edge2_Q_linear_or_binomial`
   yields `γ ∈ GL₂(K)` such that `mobPull4 Q (fun _ ↦ γ)` is either Linear or Complementary Binomial.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open O2MainConditional O2SepIrr O2Thm5Statement O2ListLevelTwist O2ListEdgeQuad CornerReversal HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-! ## Canonical edge-2 pair modes -/

/-- The three uniform canonical edge-2 pair modes produced by `edge2_uniform_normal`. -/
inductive Edge2CanMode (K : Type*) [Zero K] where
  | par (c : K) (hc : c ≠ 0) : Edge2CanMode K
  | hypPos : Edge2CanMode K
  | hypNeg : Edge2CanMode K

/-- Canonical numerator polynomial `A_can k` for `mode : Edge2CanMode K`. -/
def canA (mode : Edge2CanMode K) (k : Fin 4) : MvPolynomial (Fin 8) K :=
  match mode with
  | .par c _ => C c * X (edge2Pair k).1 + X (edge2Pair k).2
  | .hypPos => X (edge2Pair k).1 * X (edge2Pair k).2
  | .hypNeg => X (edge2Pair k).1

/-- Canonical denominator polynomial `B_can k` for `mode : Edge2CanMode K`. -/
def canB (mode : Edge2CanMode K) (k : Fin 4) : MvPolynomial (Fin 8) K :=
  match mode with
  | .par _ _ => 1
  | .hypPos => 1
  | .hypNeg => X (edge2Pair k).2

/-- Section substitution `σ : Fin 8 → MvPolynomial (Fin 4) K` satisfying
`aeval σ (canA mode k) = X k` and `aeval σ (canB mode k) = 1`. -/
def canSigma (mode : Edge2CanMode K) : Fin 8 → MvPolynomial (Fin 4) K :=
  match mode with
  | .par _ _ => ![0, 0, X 0, 0, X 1, 0, X 2, X 3]
  | .hypPos => ![1, 1, X 0, 1, X 1, 1, X 2, X 3]
  | .hypNeg => ![X 0, X 1, 1, X 2, 1, X 3, 1, 1]

theorem canA_canB_polyMA (mode : Edge2CanMode K) (k : Fin 4) :
    PolyMA (canA mode k) ∧ PolyMA (canB mode k) := by
  cases mode with
  | par c _ =>
    refine ⟨fun v ↦ ?_, fun v ↦ by simp [canB]⟩
    refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_C_mul_le _ v c).trans ?_) ?_)
    · by_cases h : v = (edge2Pair k).1 <;> simp [degreeOf_X, h]
    · by_cases h : v = (edge2Pair k).2 <;> simp [degreeOf_X, h]
  | hypPos =>
    have hne : (edge2Pair k).1 ≠ (edge2Pair k).2 := by fin_cases k <;> decide
    refine ⟨fun v ↦ (degreeOf_mul_le v _ _).trans ?_, fun v ↦ by simp [canB]⟩
    by_cases h1 : v = (edge2Pair k).1
    · subst h1; simp [degreeOf_X, hne]
    · by_cases h2 : v = (edge2Pair k).2
      · subst h2; simp [degreeOf_X, Ne.symm hne]
      · simp [degreeOf_X, h1, h2]
  | hypNeg =>
    refine ⟨fun v ↦ by by_cases h : v = (edge2Pair k).1 <;> simp [canA, degreeOf_X, h],
            fun v ↦ by by_cases h : v = (edge2Pair k).2 <;> simp [canB, degreeOf_X, h]⟩

theorem canA_canB_vars (mode : Edge2CanMode K) (k : Fin 4) :
    (canA mode k).vars ⊆ edge2Slots k ∧ (canB mode k).vars ⊆ edge2Slots k := by
  have h1 : (edge2Pair k).1 ∈ edge2Slots k := by fin_cases k <;> decide
  have h2 : (edge2Pair k).2 ∈ edge2Slots k := by fin_cases k <;> decide
  cases mode with
  | par c _ =>
    refine ⟨(vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans ?_) ?_), by simp [canB]⟩
    · intro v hv; simp [vars_X] at hv; exact hv ▸ h1
    · intro v hv; simp [vars_X] at hv; exact hv ▸ h2
  | hypPos =>
    refine ⟨(vars_mul _ _).trans (union_subset ?_ ?_), by simp [canB]⟩
    · intro v hv; simp [vars_X] at hv; exact hv ▸ h1
    · intro v hv; simp [vars_X] at hv; exact hv ▸ h2
  | hypNeg =>
    refine ⟨fun v hv ↦ by simp [canA, vars_X] at hv; exact hv ▸ h1,
            fun v hv ↦ by simp [canB, vars_X] at hv; exact hv ▸ h2⟩

theorem aeval_canSigma_canA (mode : Edge2CanMode K) (k : Fin 4) :
    aeval (canSigma mode) (canA mode k) = X k := by
  cases mode <;> fin_cases k <;> simp [canSigma, canA, edge2Pair]

theorem aeval_canSigma_canB (mode : Edge2CanMode K) (k : Fin 4) :
    aeval (canSigma mode) (canB mode k) = 1 := by
  cases mode <;> fin_cases k <;> simp [canSigma, canB, edge2Pair]

/-- `aeval (canSigma mode) (eval4Hom Q (canA mode) (canB mode)) = Q` for every multiaffine `Q`. -/
theorem aeval_canSigma_eval4Hom (mode : Edge2CanMode K) {Q : MvPolynomial (Fin 4) K}
    (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1) :
    aeval (canSigma mode) (eval4Hom Q (canA mode) (canB mode)) = Q := by
  rw [eval4Hom, map_sum]
  have hsum : ∀ S : Finset (Fin 4),
      aeval (canSigma mode) (C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) *
        (∏ j ∈ S, canA mode j) * (∏ j ∈ Sᶜ, canB mode j)) =
      monomial (∑ j ∈ S, Finsupp.single j 1) (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) := fun S ↦ by
    simp only [map_mul, aeval_C, map_prod, aeval_canSigma_canA, aeval_canSigma_canB,
      Finset.prod_const_one, mul_one, MvPolynomial.algebraMap_eq]
    have hprod : ∏ j ∈ S, (X j : MvPolynomial (Fin 4) K) =
        monomial (∑ j ∈ S, Finsupp.single j 1) (1 : K) := by
      induction S using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
    rw [hprod, C_mul_monomial, mul_one]
  simp_rw [hsum]
  ext m
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∀ j : Fin 4, m j ≤ 1
  · let S0 : Finset (Fin 4) := Finset.univ.filter (fun j ↦ m j = 1)
    have hS0 : ∑ j ∈ S0, Finsupp.single j 1 = m := by
      ext j
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
        Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0]
      have hmj := hm j
      by_cases h1 : m j = 1
      · simp [h1]
      · have h0 : m j = 0 := by omega
        simp [h0]
    rw [Finset.sum_eq_single S0]
    · simp [hS0]
    · intro S _ hne
      rw [if_neg]; intro heq
      apply hne; ext j
      have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
        Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0] at hv ⊢
      by_cases hj : j ∈ S <;> simp [hj] at hv ⊢ <;> omega
    · intro h; exact absurd (mem_univ S0) h
  · push Not at hm
    obtain ⟨j0, hj0⟩ := hm
    have hQ0 : Q.coeff m = 0 := by
      by_contra hnz
      have hle : m j0 ≤ Q.degreeOf j0 := by
        rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n j0) (mem_support_iff.mpr hnz)
      have := hQ j0; omega
    rw [hQ0]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [if_neg]; intro heq
    have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j0) heq
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
      Finset.filter_eq'] at hv
    split_ifs at hv <;> simp_all <;> omega

/-- `rename (Symmetry.gen 2) (eval4Hom Q (canA mode) (canB mode)) = eval4Hom (rename (Equiv.swap 1 2) Q) (canA mode) (canB mode)`. -/
theorem rename_gen_two_eval4Hom_can (mode : Edge2CanMode K) (Q : MvPolynomial (Fin 4) K) :
    rename (Symmetry.gen 2) (eval4Hom Q (canA mode) (canB mode)) =
      eval4Hom (rename (Equiv.swap 1 2) Q) (canA mode) (canB mode) := by
  classical
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hσ : ∀ k : Fin 4, σ k = ![0, 2, 1, 3] k := by decide
  have hcanA : ∀ k : Fin 4, rename (Symmetry.gen 2) (canA mode k) = canA mode (σ k) := fun k ↦ by
    cases mode <;> fin_cases k <;>
      simp [canA, edge2Pair, Symmetry.gen, Symmetry.genFun, hσ]
  have hcanB : ∀ k : Fin 4, rename (Symmetry.gen 2) (canB mode k) = canB mode (σ k) := fun k ↦ by
    cases mode <;> fin_cases k <;>
      simp [canB, edge2Pair, Symmetry.gen, Symmetry.genFun, hσ]
  rw [eval4Hom, eval4Hom, map_sum]
  refine Finset.sum_bij (fun S _ ↦ S.map σ.toEmbedding) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro S1 _ S2 _ h; ext j
    have : σ j ∈ S1.map σ.toEmbedding ↔ σ j ∈ S2.map σ.toEmbedding := by rw [h]
    simpa [Finset.mem_map] using this
  · intro T _
    refine ⟨T.map σ.toEmbedding, mem_univ _, ?_⟩
    ext j; simp [Finset.mem_map, σ]
  · intro S _
    simp only [map_mul, rename_C, map_prod, hcanA, hcanB]
    have hcoeff : Q.coeff (∑ j ∈ S, Finsupp.single j 1) =
        (rename σ Q).coeff (∑ j ∈ S.map σ.toEmbedding, Finsupp.single j 1) := by
      have hdom : ∑ j ∈ S.map σ.toEmbedding, Finsupp.single j 1 =
          Finsupp.mapDomain σ (∑ j ∈ S, Finsupp.single j 1) := by
        rw [Finset.sum_map, Finsupp.mapDomain_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.mapDomain_single]
      rw [hdom, coeff_rename_mapDomain σ σ.injective]
    have hA_p : ∏ x ∈ S, canA mode (σ x) = ∏ j ∈ S.map σ.toEmbedding, canA mode j := by
      rw [Finset.prod_map]; rfl
    have hB_p : ∏ x ∈ Sᶜ, canB mode (σ x) = ∏ j ∈ (S.map σ.toEmbedding)ᶜ, canB mode j := by
      have hc : (S.map σ.toEmbedding)ᶜ = Sᶜ.map σ.toEmbedding := by
        ext j; simp only [mem_compl, mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro h; exact ⟨σ j, fun hj ↦ h ⟨σ j, hj, by simp [σ]⟩, by simp [σ]⟩
        · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (σ.injective hab ▸ hb)
      rw [hc, Finset.prod_map]; rfl
    rw [hcoeff, hA_p, hB_p]

/-- Properties of `Q` inherited from `P = eval4Hom Q (canA mode) (canB mode)`:
1. `Irreducible Q`
2. `Q.vars = Finset.univ`
3. For every `c : Fin 8` and `k : Fin 4`, `aeval (cubeRestrict P c) (canB mode k) ≠ 0`
4. For every `c : Fin 8` and `R : MvPolynomial (Fin 4) K`, `aeval (Y c) R = 0 → Q ∣ R`. -/
theorem can_Q_props [IsAlgClosed K] [CharZero K] (mode : Edge2CanMode K)
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (canA mode) (canB mode)) :
    Irreducible Q ∧ Q.vars = Finset.univ ∧
    (∀ (c : Fin 8) (k : Fin 4), aeval (cubeRestrict P c) (canB mode k) ≠ 0) ∧
    (∀ (c : Fin 8) (R : MvPolynomial (Fin 4) K),
      aeval (fun k ↦ aeval (cubeRestrict P c) (canA mode k) / aeval (cubeRestrict P c) (canB mode k)) R = 0 →
      Q ∣ R) := by
  classical
  have hB_ne_poly : ∀ k : Fin 4, canB mode k ≠ 0 := fun k ↦ by
    cases mode <;> simp [canB, X_ne_zero]
  have hB_aeval_ne : ∀ (c : Fin 8) (k : Fin 4), aeval (cubeRestrict P c) (canB mode k) ≠ 0 := fun c k ↦ by
    have hex : ∃ v : Fin 8, v ∉ edge2Slots k := by
      fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    obtain ⟨v, hv⟩ := hex
    exact aeval_cubeRestrict_ne_zero_of_notMem hirr hMA hvars hGA c (hB_ne_poly k)
      (fun h ↦ hv ((canA_canB_vars mode k).2 h))
  -- General cleared-denominator lift `lift4Hom d R` for arbitrary `R : MvPolynomial (Fin 4) K`:
  let lift4Hom (d : ℕ) (R : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 8) K :=
    ∑ m ∈ R.support, C (R.coeff m) *
      ∏ k : Fin 4, (canA mode k) ^ (m k) * (canB mode k) ^ (d - m k)
  have hlift_sigma : ∀ (d : ℕ) (R : MvPolynomial (Fin 4) K),
      aeval (canSigma mode) (lift4Hom d R) = R := fun d R ↦ by
    simp only [lift4Hom, map_sum, map_mul, aeval_C, map_prod, map_pow,
      aeval_canSigma_canA, aeval_canSigma_canB, one_pow, mul_one, MvPolynomial.algebraMap_eq]
    conv_rhs => rw [as_sum R]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hprod : ∏ k : Fin 4, (X k : MvPolynomial (Fin 4) K) ^ (m k) = monomial m (1 : K) := by
      have : ∀ (s : Finset (Fin 4)), ∏ k ∈ s, (X k : MvPolynomial (Fin 4) K) ^ (m k) =
          monomial (∑ k ∈ s, Finsupp.single k (m k)) (1 : K) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial,
            monomial_mul_monomial, one_mul]
      rw [this Finset.univ]
      congr 1; ext k
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [hprod, C_mul_monomial, mul_one]
  have hlift_eval : ∀ (c : Fin 8) (R : MvPolynomial (Fin 4) K),
      let d := R.totalDegree
      aeval (cubeRestrict P c) (lift4Hom d R) =
        (∏ k : Fin 4, (aeval (cubeRestrict P c) (canB mode k)) ^ d) *
          aeval (fun k ↦ aeval (cubeRestrict P c) (canA mode k) / aeval (cubeRestrict P c) (canB mode k)) R := by
    intro c R d
    conv_rhs => rw [as_sum R]
    simp only [lift4Hom, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_monomial,
      Finsupp.prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : ∀ k : Fin 4, m k ≤ d := fun k ↦ by
      have h1 : m.sum (fun _ e ↦ e) ≤ R.totalDegree := by
        rw [totalDegree]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
      have h2 : m k ≤ m.sum (fun _ e ↦ e) := by
        by_cases hk : k ∈ m.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
        · rw [Finsupp.notMem_support_iff.mp hk]; exact Nat.zero_le _
      exact h2.trans h1
    have hprod_fin : ∏ k ∈ m.support,
        (aeval (cubeRestrict P c) (canA mode k) / aeval (cubeRestrict P c) (canB mode k)) ^ m k =
        ∏ k : Fin 4, (aeval (cubeRestrict P c) (canA mode k) / aeval (cubeRestrict P c) (canB mode k)) ^ m k := by
      refine Finset.prod_subset (subset_univ _) fun k _ hk ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
    rw [hprod_fin, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hBk := hB_aeval_ne c k
    rw [div_pow]
    have hsplit : (aeval (cubeRestrict P c) (canB mode k)) ^ d =
        (aeval (cubeRestrict P c) (canB mode k)) ^ (m k) *
        (aeval (cubeRestrict P c) (canB mode k)) ^ (d - m k) := by
      rw [← pow_add, Nat.add_sub_of_le (hle k)]
    rw [hsplit]
    have hpow_ne : (aeval (cubeRestrict P c) (canB mode k)) ^ (m k) ≠ 0 := pow_ne_zero _ hBk
    field_simp [hpow_ne]
  have hdvd : ∀ (c : Fin 8) (R : MvPolynomial (Fin 4) K),
      aeval (fun k ↦ aeval (cubeRestrict P c) (canA mode k) / aeval (cubeRestrict P c) (canB mode k)) R = 0 →
      Q ∣ R := by
    intro c R hR0
    have h8 : aeval (cubeRestrict P c) (lift4Hom R.totalDegree R) = 0 := by
      rw [hlift_eval c R, hR0, mul_zero]
    obtain ⟨W, hW⟩ := dvd_of_aeval_cubeRestrict_zero_any hirr hMA hvars hGA c h8
    have hsig := congrArg (aeval (canSigma mode)) hW
    rw [hlift_sigma, map_mul, hP, aeval_canSigma_eval4Hom mode hQ] at hsig
    exact ⟨aeval (canSigma mode) W, hsig⟩
  have hQ_vars : Q.vars = Finset.univ := by
    ext k; simp only [mem_univ, iff_true]
    by_contra hk
    -- If `k ∉ Q.vars`, then `canB mode k ∣ P` and `(edge2Pair k).1 ∉ P.vars`!
    have hP_no : (edge2Pair k).1 ∉ P.vars := by
      rw [hP, eval4Hom]
      intro hmem
      have hsub := vars_sum_subset _ _ hmem
      simp only [mem_biUnion, mem_univ, true_and] at hsub
      obtain ⟨S, hS⟩ := hsub
      by_cases hkS : k ∈ S
      · have hcoeff0 : Q.coeff (∑ j ∈ S, Finsupp.single j 1) = 0 := by
          by_contra hnz
          have : k ∈ Q.vars := (mem_vars_iff_mem_support k).mpr
            ⟨_, mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr (by
              simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
                Finset.filter_eq', hkS])⟩
          exact hk this
        rw [hcoeff0, map_zero, zero_mul, zero_mul] at hS; simp at hS
      · have hvars_prod_sub : ∀ (T : Finset (Fin 4)) (f : Fin 4 → MvPolynomial (Fin 8) K) (U : Finset (Fin 8)),
            (∀ j ∈ T, (f j).vars ⊆ U) → (∏ j ∈ T, f j).vars ⊆ U := by
          intro T f U hU
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            exact (vars_mul _ _).trans (union_subset (hU a (mem_insert_self _ _))
              (ih fun j hj ↦ hU j (mem_insert_of_mem hj)))
        have hnot1 : (edge2Pair k).1 ∉ (canB mode k).vars := by
          cases mode with
          | par _ _ => simp [canB]
          | hypPos => simp [canB]
          | hypNeg =>
            have hne : (edge2Pair k).1 ≠ (edge2Pair k).2 := by fin_cases k <;> decide
            simp [canB, vars_X, hne]
        have hSsub : (C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) * (∏ j ∈ S, canA mode j) *
            (∏ j ∈ Sᶜ, canB mode j)).vars ⊆ Finset.univ.erase (edge2Pair k).1 := by
          refine (vars_mul _ _).trans (union_subset ((vars_mul _ _).trans (union_subset (by simp) ?_)) ?_)
          · refine hvars_prod_sub S _ _ fun j hj ↦ ?_
            have hjk : j ≠ k := fun h ↦ hkS (h ▸ hj)
            have hdisj := edge2Slots_pairwise_disjoint k j (Ne.symm hjk)
            have h1in : (edge2Pair k).1 ∈ edge2Slots k := by fin_cases k <;> decide
            intro v hv; exact Finset.mem_erase.mpr
              ⟨fun h ↦ Finset.disjoint_left.mp hdisj h1in (h ▸ (canA_canB_vars mode j).1 hv), mem_univ v⟩
          · refine hvars_prod_sub Sᶜ _ _ fun j _ ↦ ?_
            by_cases hjk : j = k
            · subst hjk; intro v hv; exact Finset.mem_erase.mpr ⟨fun h ↦ hnot1 (h ▸ hv), mem_univ v⟩
            · have hdisj := edge2Slots_pairwise_disjoint k j (Ne.symm hjk)
              have h1in : (edge2Pair k).1 ∈ edge2Slots k := by fin_cases k <;> decide
              intro v hv; exact Finset.mem_erase.mpr
                ⟨fun h ↦ Finset.disjoint_left.mp hdisj h1in (h ▸ (canA_canB_vars mode j).2 hv), mem_univ v⟩
        exact (Finset.mem_erase.mp (hSsub hS)).1 rfl
    exact hP_no (by rw [hvars]; exact mem_univ _)
  have hQ_irr : Irreducible Q := by
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hirr.ne_zero (by rw [hP, h0, eval4Hom]; simp)
    have hQ_nu : ¬ IsUnit Q := fun hu ↦ by
      obtain ⟨V, hV⟩ := hu.exists_right_inv
      have hV0 : V ≠ 0 := fun h ↦ one_ne_zero (by rw [← hV, h, mul_zero])
      have hd := congrArg (degreeOf 0) hV
      rw [degreeOf_mul_eq_add hQ_ne hV0, degreeOf_one] at hd
      have h0 : Q.degreeOf 0 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ 0)
      omega
    refine ⟨hQ_nu, fun U V hUV ↦ ?_⟩
    have hU0 : U ≠ 0 := fun h ↦ hQ_ne (by rw [hUV, h, zero_mul])
    have hV0 : V ≠ 0 := fun h ↦ hQ_ne (by rw [hUV, h, mul_zero])
    -- Since `Q.degreeOf j ≤ 1`, `U.vars` and `V.vars` are disjoint, and each is multiaffine!
    have hdisj : Disjoint U.vars V.vars := Finset.disjoint_left.mpr fun j hjU hjV ↦ by
      have hd := congrArg (degreeOf j) hUV
      rw [degreeOf_mul_eq_add hU0 hV0] at hd
      have hU1 : U.degreeOf j ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hjU
      have hV1 : V.degreeOf j ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hjV
      have := hQ j; omega
    have hUMA : ∀ j : Fin 4, U.degreeOf j ≤ 1 := fun j ↦ by
      have hd := congrArg (degreeOf j) hUV
      rw [degreeOf_mul_eq_add hU0 hV0] at hd; have := hQ j; omega
    have hVMA : ∀ j : Fin 4, V.degreeOf j ≤ 1 := fun j ↦ by
      have hd := congrArg (degreeOf j) hUV
      rw [degreeOf_mul_eq_add hU0 hV0] at hd; have := hQ j; omega
    -- Lift `U` supported on `U.vars` and `V` supported on `(U.vars)ᶜ` into `MvPolynomial (Fin 8) K`!
    let evalSub (T : Finset (Fin 4)) (R : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 8) K :=
      ∑ S ∈ T.powerset, C (R.coeff (∑ j ∈ S, Finsupp.single j 1)) *
        (∏ j ∈ S, canA mode j) * (∏ j ∈ T \ S, canB mode j)
    have hevalSub_field : ∀ (T : Finset (Fin 4)) (R : MvPolynomial (Fin 4) K),
        (∀ j, R.degreeOf j ≤ 1) → R.vars ⊆ T →
        toRat (evalSub T R) = (∏ j ∈ T, toRat (canB mode j)) *
          aeval (fun j ↦ toRat (canA mode j) / toRat (canB mode j)) R := by
      intro T R hRMA hRvars
      have hB_toRat : ∀ j : Fin 4, toRat (canB mode j) ≠ 0 := fun j ↦ toRat_ne_zero_iff.mpr (hB_ne_poly j)
      have hR_sum : R = ∑ S ∈ T.powerset,
          monomial (∑ j ∈ S, Finsupp.single j 1) (R.coeff (∑ j ∈ S, Finsupp.single j 1)) := by
        ext m; rw [coeff_sum]; simp only [coeff_monomial]
        by_cases hm : m ∈ R.support
        · have hm_le : ∀ j, m j ≤ 1 := fun j ↦
            (degreeOf_eq_sup j R ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n j) hm).trans (hRMA j)
          let S0 := Finset.univ.filter (fun j ↦ m j = 1)
          have hS0_sub : S0 ⊆ T := fun j hj ↦ hRvars <| (mem_vars_iff_mem_support j).mpr
            ⟨m, hm, Finsupp.mem_support_iff.mpr (by have := (Finset.mem_filter.mp hj).2; omega)⟩
          have hS0 : ∑ j ∈ S0, Finsupp.single j 1 = m := by
            ext j; simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
              Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0]
            have hmj := hm_le j
            by_cases h1 : m j = 1
            · simp [h1]
            · have h0 : m j = 0 := by omega
              simp [h0]
          rw [Finset.sum_eq_single S0]
          · simp [hS0]
          · intro S _ hne; rw [if_neg]; intro heq
            apply hne; ext j
            have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
            simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
              Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0] at hv ⊢
            by_cases hj : j ∈ S <;> simp [hj] at hv ⊢ <;> omega
          · intro h; exact absurd (Finset.mem_powerset.mpr hS0_sub) h
        · rw [notMem_support_iff.mp hm]
          exact (Finset.sum_eq_zero fun S _ ↦ by
            split_ifs with heq
            · rw [heq, notMem_support_iff.mp hm]
            · rfl).symm
      conv_rhs => rw [hR_sum]
      simp only [evalSub, toRat, map_sum, map_mul, map_prod, aeval_monomial, Finsupp.prod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hST : S ⊆ T := Finset.mem_powerset.mp hS
      have hsupp : (∑ j ∈ S, Finsupp.single j (1 : ℕ)).support = S := by
        ext j; simp [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply,
          Finset.sum_boole, Finset.filter_eq']
      have hval : ∀ j ∈ S, (∑ i ∈ S, Finsupp.single i (1 : ℕ)) j = 1 := fun j hj ↦ by
        simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
          Finset.filter_eq', hj]
      have hprod_rhs : ∏ j ∈ (∑ j ∈ S, Finsupp.single j (1 : ℕ)).support,
          (algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (canA mode j) /
           algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) (canB mode j)) ^
            (∑ i ∈ S, Finsupp.single i (1 : ℕ)) j =
          ∏ j ∈ S, (toRat (canA mode j) / toRat (canB mode j)) := by
        rw [hsupp]
        exact Finset.prod_congr rfl fun j hj ↦ by rw [hval j hj, pow_one]
      rw [hprod_rhs]
      have hTsplit : ∏ j ∈ T, toRat (canB mode j) =
          (∏ j ∈ S, toRat (canB mode j)) * (∏ j ∈ T \ S, toRat (canB mode j)) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hST]
      have hcancel : (∏ j ∈ S, toRat (canB mode j)) *
          (∏ j ∈ S, toRat (canA mode j) / toRat (canB mode j)) = ∏ j ∈ S, toRat (canA mode j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hB_toRat j)
      have hC : algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K)
            (C (R.coeff (∑ j ∈ S, Finsupp.single j 1))) =
          algebraMap K (RatF (Fin 8) K) (R.coeff (∑ j ∈ S, Finsupp.single j 1)) :=
        (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) _).symm
      rw [hC]
      change algebraMap K _ _ * (∏ j ∈ S, toRat (canA mode j)) * (∏ j ∈ T \ S, toRat (canB mode j)) =
        (∏ j ∈ T, toRat (canB mode j)) *
          (algebraMap K _ _ * ∏ j ∈ S, toRat (canA mode j) / toRat (canB mode j))
      rw [hTsplit, ← hcancel]
      ring
    have hVsub : V.vars ⊆ U.varsᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj
    have hPfac : P = evalSub U.vars U * evalSub U.varsᶜ V := by
      apply toRat_injective
      rw [toRat_mul, hevalSub_field U.vars U hUMA (Subset.refl _),
        hevalSub_field U.varsᶜ V hVMA hVsub]
      have hP_rat : toRat P = (∏ j : Fin 4, toRat (canB mode j)) *
          aeval (fun j ↦ toRat (canA mode j) / toRat (canB mode j)) Q := by
        have hB_ev : ∀ j : Fin 4, aeval (fun s : Fin 8 ↦ toRat (X s : MvPolynomial (Fin 8) K)) (canB mode j) ≠ 0 := by
          intro j
          have hid : aeval (fun s : Fin 8 ↦ toRat (X s : MvPolynomial (Fin 8) K)) (canB mode j) = toRat (canB mode j) := by
            have : (aeval (fun s : Fin 8 ↦ toRat (X s : MvPolynomial (Fin 8) K))).toRingHom =
                algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) :=
              MvPolynomial.ringHom_ext
                (fun r ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
                            exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) r).symm)
                (fun s ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, toRat])
            exact RingHom.congr_fun this _
          rw [hid]; exact toRat_ne_zero_iff.mpr (hB_ne_poly j)
        have hL := aeval_eval4Hom_field (F := RatF (Fin 8) K) hQ (canA mode) (canB mode)
          (fun s : Fin 8 ↦ toRat (X s : MvPolynomial (Fin 8) K)) hB_ev
        have hid_all : ∀ F : MvPolynomial (Fin 8) K,
            aeval (fun s : Fin 8 ↦ toRat (X s : MvPolynomial (Fin 8) K)) F = toRat F := fun F ↦ by
          have : (aeval (fun s : Fin 8 ↦ toRat (X s : MvPolynomial (Fin 8) K))).toRingHom =
              algebraMap (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) :=
            MvPolynomial.ringHom_ext
              (fun r ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
                          exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) r).symm)
              (fun s ↦ by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, toRat])
          exact RingHom.congr_fun this F
        rw [hP, ← hid_all, hL]
        simp_rw [hid_all]
      rw [hP_rat, hUV, map_mul, ← Finset.prod_mul_prod_compl U.vars (fun j ↦ toRat (canB mode j))]
      ring
    have hsig_sub : ∀ (T : Finset (Fin 4)) (R : MvPolynomial (Fin 4) K),
        (∀ j, R.degreeOf j ≤ 1) → R.vars ⊆ T → aeval (canSigma mode) (evalSub T R) = R := by
      intro T R hRMA hRvars
      simp only [evalSub, map_sum, map_mul, aeval_C, map_prod, aeval_canSigma_canA,
        aeval_canSigma_canB, Finset.prod_const_one, mul_one, MvPolynomial.algebraMap_eq]
      have hprod : ∀ S : Finset (Fin 4),
          C (R.coeff (∑ j ∈ S, Finsupp.single j 1)) * ∏ j ∈ S, (X j : MvPolynomial (Fin 4) K) =
          monomial (∑ j ∈ S, Finsupp.single j 1) (R.coeff (∑ j ∈ S, Finsupp.single j 1)) := fun S ↦ by
        have hp : ∏ j ∈ S, (X j : MvPolynomial (Fin 4) K) =
            monomial (∑ j ∈ S, Finsupp.single j 1) (1 : K) := by
          induction S using Finset.induction_on with
          | empty => simp [monomial_zero']
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
        rw [hp, C_mul_monomial, mul_one]
      simp_rw [hprod]
      ext m; rw [coeff_sum]; simp only [coeff_monomial]
      by_cases hm : m ∈ R.support
      · have hm_le : ∀ j, m j ≤ 1 := fun j ↦
          (degreeOf_eq_sup j R ▸ Finset.le_sup (f := fun n : Fin 4 →₀ ℕ ↦ n j) hm).trans (hRMA j)
        let S0 := Finset.univ.filter (fun j ↦ m j = 1)
        have hS0_sub : S0 ⊆ T := fun j hj ↦ hRvars <| (mem_vars_iff_mem_support j).mpr
          ⟨m, hm, Finsupp.mem_support_iff.mpr (by have := (Finset.mem_filter.mp hj).2; omega)⟩
        have hS0 : ∑ j ∈ S0, Finsupp.single j 1 = m := by
          ext j; simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
            Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0]
          have hmj := hm_le j
          by_cases h1 : m j = 1
          · simp [h1]
          · have h0 : m j = 0 := by omega
            simp [h0]
        rw [Finset.sum_eq_single S0]
        · simp [hS0]
        · intro S _ hne; rw [if_neg]; intro heq
          apply hne; ext j
          have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
            Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0] at hv ⊢
          by_cases hj : j ∈ S <;> simp [hj] at hv ⊢ <;> omega
        · intro h; exact absurd (Finset.mem_powerset.mpr hS0_sub) h
      · rw [notMem_support_iff.mp hm]
        refine Finset.sum_eq_zero fun S _ ↦ ?_
        split_ifs with heq
        · rw [heq, notMem_support_iff.mp hm]
        · rfl
    rcases hirr.isUnit_or_isUnit hPfac with hu1 | hu2
    · left; rw [← hsig_sub U.vars U hUMA (Subset.refl _)]; exact hu1.map _
    · right; rw [← hsig_sub U.varsᶜ V hVMA hVsub]; exact hu2.map _
  exact ⟨hQ_irr, hQ_vars, hB_aeval_ne, hdvd⟩

/-! ## Step 3: `EqualSpan02 Q` and `EqualSpan01 Q` -/

set_option maxHeartbeats 1200000 in
/-- **Step 3a (`edge2_can_equalSpan02`)**: every irreducible, full-support, multi-affine, GA cube
rule `P = eval4Hom Q (canA mode) (canB mode)` satisfies `EqualSpan02 Q`. -/
theorem edge2_can_equalSpan02 [IsAlgClosed K] [CharZero K] (mode : Edge2CanMode K)
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (canA mode) (canB mode)) :
    EqualSpan02 Q := by
  classical
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨hQ_irr, hQ_vars, hB_ne, hdvd_Q⟩ := can_Q_props mode hirr hMA hvars hGA hQ hP
  let Y (c : Fin 8) (k : Fin 4) : RatF (Fin 11) K :=
    aeval (cubeRestrict P c) (canA mode k) / aeval (cubeRestrict P c) (canB mode k)
  -- `aeval (Y c) Q = 0` for all `c : Fin 8`:
  have hQY : ∀ c : Fin 8, aeval (Y c) Q = 0 := fun c ↦ by
    have h0 : aeval (cubeRestrict P c) (eval4Hom Q (canA mode) (canB mode)) = 0 := by
      rw [← hP]; exact aeval_cubeRestrict_eq_zero hMA hGA c
    rw [aeval_eval4Hom_field hQ (canA mode) (canB mode) (cubeRestrict P c) (hB_ne c)] at h0
    have hprod_ne : (∏ j : Fin 4, aeval (cubeRestrict P c) (canB mode j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hB_ne c j
    exact (mul_eq_zero.mp h0).resolve_left hprod_ne
  -- Nonvanishing of `aeval (Y c) (pderiv k Q)` for all `c : Fin 8, k : Fin 4`:
  have hQk_ne : ∀ (c : Fin 8) (k : Fin 4), aeval (Y c) (pderiv k Q) ≠ 0 := fun c k h0 ↦ by
    have hd := hdvd_Q c (pderiv k Q) h0
    have hpk_ne : pderiv k Q ≠ 0 := fun hp0 ↦ by
      have hk : k ∈ Q.vars := by rw [hQ_vars]; exact mem_univ k
      have hsp := eq_pderiv_mul_X_add_of_deg_le_one (hQ k)
      rw [hp0, zero_mul, zero_add] at hsp
      exact notMem_vars_evalVarZero k Q (hsp ▸ hk)
    obtain ⟨U, hU⟩ := hd
    have hU0 : U ≠ 0 := fun h ↦ hpk_ne (by rw [hU, h, mul_zero])
    have hdeg := congrArg (degreeOf k) hU
    rw [degreeOf_mul_eq_add hQ_irr.ne_zero hU0] at hdeg
    have hpk0 : (pderiv k Q).degreeOf k = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hQ k)))
    have hQk1 : Q.degreeOf k ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ k)
    omega
  -- Chain rule on `aeval (Y c) Q = 0`:
  have hchain : ∀ (u : Fin 11) (c : Fin 8),
      ∑ k : Fin 4, aeval (Y c) (pderiv k Q) * pderivFrac u (Y c k) = 0 := fun u c ↦ by
    have := congrArg (pderivFrac u) (hQY c)
    rwa [pderivFrac_aeval, pderivFrac_zero] at this
  -- Explicit `Y c k` and `pderivFrac u (Y c k)` formulas:
  have hY_formula : ∀ (c : Fin 8) (k : Fin 4),
      let x := cubeRestrict P c (edge2Pair k).1
      let y := cubeRestrict P c (edge2Pair k).2
      match mode with
      | .par c0 _ => Y c k = algebraMap K _ c0 * x + y
      | .hypPos => Y c k = x * y
      | .hypNeg => Y c k = x / y := fun c k ↦ by
    cases mode <;> simp [Y, canA, canB]
  have hsol_ne : ∀ i : Fin 16, solCoord P i ≠ 0 := fun i ↦ by
    have hex : ∃ c s, cubeVertex c s = i := by
      have hall : ∀ j : Fin 16, ∃ c s, cubeVertex c s = j := by decide
      exact hall i
    obtain ⟨c, s, rfl⟩ := hex
    have hnot : ∃ v : Fin 8, v ≠ s := by
      have hall : ∀ u : Fin 8, ∃ v : Fin 8, v ≠ u := by decide
      exact hall s
    obtain ⟨v, hv⟩ := hnot
    have h := aeval_cubeRestrict_ne_zero_of_notMem hirr hMA hvars hGA c (X_ne_zero (R := K) s)
      (fun h' ↦ hv (by simpa [vars_X] using h'))
    simpa [cubeRestrict] using h
  -- Basic `pderivFrac` facts for `u = 5` (`x₁₂`) and `u = 6` (`x₁₃`):
  have hd_init : ∀ (u : Fin 11) (i : Fin 16), i.val < 11 → i.val ≠ u.val → pderivFrac u (solCoord P i) = 0 := by
    intro u i hi hne
    have heq : solCoord P i = toRat (X ⟨i.val, hi⟩ : MvPolynomial (Fin 11) K) := by
      fin_cases i <;> first | exact absurd hi (by decide) | rfl
    rw [heq, pderivFrac_X]
    exact if_neg (fun h ↦ hne (congrArg Fin.val h))
  have hd5_5 : pderivFrac 5 (solCoord P 5) = 1 := by
    change pderivFrac 5 (toRat (X 5 : MvPolynomial (Fin 11) K)) = 1; simp [pderivFrac_X]
  have hd6_6 : pderivFrac 6 (solCoord P 6) = 1 := by
    change pderivFrac 6 (toRat (X 6 : MvPolynomial (Fin 11) K)) = 1; simp [pderivFrac_X]
  have hd5_13 : pderivFrac 5 (solCoord P 13) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 5 2 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  have hd5_14 : pderivFrac 5 (solCoord P 14) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 5 3 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  have hd6_12 : pderivFrac 6 (solCoord P 12) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 6 1 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  have hd6_14 : pderivFrac 6 (solCoord P 14) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 6 3 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  -- Helper: if `pderivFrac u` kills both vertices of `edge2Pair k` in cube `c`, it kills `Y c k`:
  have hdY_zero : ∀ (u : Fin 11) (c : Fin 8) (k : Fin 4),
      pderivFrac u (cubeRestrict P c (edge2Pair k).1) = 0 →
      pderivFrac u (cubeRestrict P c (edge2Pair k).2) = 0 →
      pderivFrac u (Y c k) = 0 := fun u c k h1 h2 ↦ by
    have hf := hY_formula c k
    cases mode with
    | par c0 _ => dsimp only at hf; rw [hf]; simp [pderivFrac_add, pderivFrac_mul, pderivFrac_C, h1, h2]
    | hypPos => dsimp only at hf; rw [hf]; simp [pderivFrac_mul, h1, h2]
    | hypNeg => dsimp only at hf; rw [hf]; simp [pderivFrac_div, h1, h2]
  -- Shared slots between Cubes `2, 4, 5`:
  have hY45_1 : Y 4 1 = Y 5 1 := by
    cases mode <;> simp [Y, canA, canB, cubeRestrict, cubeVertex, edge2Pair]
  have hY45_3 : Y 4 3 = Y 5 3 := by
    cases mode <;> simp [Y, canA, canB, cubeRestrict, cubeVertex, edge2Pair]
  have hY42_0 : Y 4 0 = Y 2 1 := by
    cases mode <;> simp [Y, canA, canB, cubeRestrict, cubeVertex, edge2Pair]
  have hY42_2 : Y 4 2 = Y 2 3 := by
    cases mode <;> simp [Y, canA, canB, cubeRestrict, cubeVertex, edge2Pair]
  -- Derivative vanishing for `u = 5` and `u = 6` on Cubes `0, 2, 4, 5`:
  have hd5_Y40 : pderivFrac 5 (Y 4 0) = 0 := hdY_zero 5 4 0
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 5 1 (by decide) (by decide))
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 5 6 (by decide) (by decide))
  have hd5_Y42 : pderivFrac 5 (Y 4 2) = 0 := hdY_zero 5 4 2
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 5 7 (by decide) (by decide))
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd5_13)
  have hd5_Y50 : pderivFrac 5 (Y 5 0) = 0 := hdY_zero 5 5 0
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 5 2 (by decide) (by decide))
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 5 8 (by decide) (by decide))
  have hd5_Y52 : pderivFrac 5 (Y 5 2) = 0 := hdY_zero 5 5 2
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 5 9 (by decide) (by decide))
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd5_14)
  have hd6_Y50 : pderivFrac 6 (Y 5 0) = 0 := hdY_zero 6 5 0
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 6 2 (by decide) (by decide))
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 6 8 (by decide) (by decide))
  have hd6_Y52 : pderivFrac 6 (Y 5 2) = 0 := hdY_zero 6 5 2
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 6 9 (by decide) (by decide))
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd6_14)
  have hd6_Y20 : pderivFrac 6 (Y 2 0) = 0 := hdY_zero 6 2 0
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 6 0 (by decide) (by decide))
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 6 3 (by decide) (by decide))
  have hd6_Y22 : pderivFrac 6 (Y 2 2) = 0 := hdY_zero 6 2 2
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 6 4 (by decide) (by decide))
    (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 6 10 (by decide) (by decide))
  -- Unconditional nonvanishing `pderivFrac 6 (Y 4 0) ≠ 0` (`Y 4 0 = f_can(x1, x13)`):
  have hd6_Y40_ne : pderivFrac 6 (Y 4 0) ≠ 0 := by
    have hf := hY_formula 4 0
    have h1 : pderivFrac 6 (solCoord P 1) = 0 := hd_init 6 1 (by decide) (by decide)
    cases mode with
    | par c0 _ =>
      simp only [cubeRestrict, cubeVertex, edge2Pair, Matrix.cons_val] at hf
      rw [hf, pderivFrac_add, pderivFrac_mul, pderivFrac_C, h1, hd6_6]
      simp
    | hypPos =>
      simp only [cubeRestrict, cubeVertex, edge2Pair, Matrix.cons_val] at hf
      rw [hf, pderivFrac_mul, h1, hd6_6]; simp [hsol_ne 1]
    | hypNeg =>
      simp only [cubeRestrict, cubeVertex, edge2Pair, Matrix.cons_val] at hf
      rw [hf, pderivFrac_div, h1, hd6_6]; simp [hsol_ne 1, hsol_ne 6]
  -- Case split on `pderivFrac 5 (Y 4 1) = 0`!
  by_cases hdeg5 : pderivFrac 5 (Y 4 1) = 0
  · -- **DEGENERATE BRANCH (`∂₅(Y 4 1) = 0`)**: explicit `(D, N)` from Cube 0, then C5 → C4 → C2!
    have hd5_Y00 : pderivFrac 5 (Y 0 0) = 0 := hdY_zero 5 0 0
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 5 0 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 5 2 (by decide) (by decide))
    have hd5_Y02 : pderivFrac 5 (Y 0 2) = 0 := hdY_zero 5 0 2
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 5 3 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 5 8 (by decide) (by decide))
    have hc0_5 : aeval (Y 0) (pderiv 1 Q) * pderivFrac 5 (Y 0 1) +
        aeval (Y 0) (pderiv 3 Q) * pderivFrac 5 (Y 0 3) = 0 := by
      have hc := hchain 5 0; rw [Fin.sum_univ_four, hd5_Y00, hd5_Y02] at hc
      linear_combination hc
    -- Extract explicit nonzero `(D, N)` with `Q ∣ embed24 1 3 D * Q_1 - embed24 1 3 N * Q_3`:
    have hex_DN : ∃ (D N : MvPolynomial (Fin 2) K), D ≠ 0 ∧ N ≠ 0 ∧
        Q ∣ embed24 1 3 D * pderiv 1 Q - embed24 1 3 N * pderiv 3 Q := by
      cases mode with
      | par c0 hc0 =>
        refine ⟨1, C c0, one_ne_zero, C_ne_zero.mpr hc0, ?_⟩
        apply hdvd_Q 0
        have hf41 := hY_formula 4 1
        simp only [cubeRestrict, cubeVertex, edge2Pair, Matrix.cons_val] at hf41
        rw [hf41, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd5_5] at hdeg5
        have hd5_11 : pderivFrac 5 (solCoord P 11) = -algebraMap K _ c0 := by linear_combination hdeg5
        have hf01 := hY_formula 0 1; have hf03 := hY_formula 0 3
        simp only [cubeRestrict, cubeVertex, edge2Pair, Matrix.cons_val] at hf01 hf03
        have h01 : pderivFrac 5 (Y 0 1) = 1 := by
          rw [hf01, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd_init 5 1 (by decide) (by decide), hd5_5]; simp
        have h03 : pderivFrac 5 (Y 0 3) = -algebraMap K _ c0 := by
          rw [hf03, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd_init 5 6 (by decide) (by decide), hd5_11]; simp
        rw [h01, h03] at hc0_5
        simp only [embed24, map_sub, map_mul, map_one, rename_C, aeval_C, one_mul]
        linear_combination hc0_5
      | hypPos =>
        refine ⟨X 0, X 1, X_ne_zero 0, X_ne_zero 1, ?_⟩
        apply hdvd_Q 0
        have hf41 := hY_formula 4 1
        simp only [cubeRestrict, cubeVertex, edge2Pair, Matrix.cons_val] at hf41
        rw [hf41, pderivFrac_mul, hd5_5, one_mul] at hdeg5
        have hd5_11 : solCoord P 5 * pderivFrac 5 (solCoord P 11) = -solCoord P 11 := by
          linear_combination hdeg5
        have hf01 := hY_formula 0 1; have hf03 := hY_formula 0 3
        simp only [cubeRestrict, cubeVertex, edge2Pair, Matrix.cons_val] at hf01 hf03
        have h01 : solCoord P 5 * pderivFrac 5 (Y 0 1) = Y 0 1 := by
          rw [hf01, pderivFrac_mul, hd_init 5 1 (by decide) (by decide), hd5_5]; ring
        have h03 : solCoord P 5 * pderivFrac 5 (Y 0 3) = -Y 0 3 := by
          rw [hf03, pderivFrac_mul, hd_init 5 6 (by decide) (by decide)]
          linear_combination solCoord P 6 * hd5_11
        simp only [embed24, map_sub, map_mul, rename_X, aeval_X, Matrix.cons_val]
        linear_combination solCoord P 5 * hc0_5 - aeval (Y 0) (pderiv 1 Q) * h01 - aeval (Y 0) (pderiv 3 Q) * h03
      | hypNeg =>
        refine ⟨X 0, -X 1, X_ne_zero 0, neg_ne_zero.mpr (X_ne_zero 1), ?_⟩
        apply hdvd_Q 0
        have hf41 := hY_formula 4 1
        simp only [cubeRestrict, cubeVertex, edge2Pair, Matrix.cons_val] at hf41
        rw [hf41, pderivFrac_div, hd5_5, one_mul, div_eq_zero_iff] at hdeg5
        have hnum := hdeg5.resolve_right (pow_ne_zero 2 (hsol_ne 11))
        have hd5_11 : solCoord P 5 * pderivFrac 5 (solCoord P 11) = solCoord P 11 := by
          linear_combination -hnum
        have hf01 := hY_formula 0 1; have hf03 := hY_formula 0 3
        simp only [cubeRestrict, cubeVertex, edge2Pair, Matrix.cons_val] at hf01 hf03
        have h01 : solCoord P 5 * pderivFrac 5 (Y 0 1) = -Y 0 1 := by
          rw [hf01, pderivFrac_div, hd_init 5 1 (by decide) (by decide), hd5_5]
          have h5 := hsol_ne 5; field_simp [h5]; ring
        have h03 : solCoord P 5 * pderivFrac 5 (Y 0 3) = -Y 0 3 := by
          rw [hf03, pderivFrac_div, hd_init 5 6 (by decide) (by decide)]
          have h11 := hsol_ne 11
          field_simp [h11]
          linear_combination -solCoord P 6 * hd5_11
        simp only [embed24, map_sub, map_mul, map_neg, rename_X, aeval_X, Matrix.cons_val]
        linear_combination -(solCoord P 5 * hc0_5) + aeval (Y 0) (pderiv 1 Q) * h01 + aeval (Y 0) (pderiv 3 Q) * h03
    obtain ⟨D, N, hD, hN, hdvd13⟩ := hex_DN
    have hembed24_inj : ∀ {i j : Fin 4}, i ≠ j → Injective (embed24 (K := K) i j) := fun {i j} hij ↦
      rename_injective _ fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hab
        · rfl
        · exact absurd hab hij
        · exact absurd hab.symm hij
        · rfl
    have hembed24_vars : ∀ (i j : Fin 4) (F : MvPolynomial (Fin 2) K), (embed24 i j F).vars ⊆ {i, j} := by
      intro i j F v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ F hv)
      fin_cases w <;> simp
    -- Note `aeval (Y c) (embed24 1 3 D) ≠ 0` since `Q ∤ embed24 1 3 D`:
    have hD_ev_ne : ∀ c : Fin 8, aeval (Y c) (embed24 1 3 D) ≠ 0 := fun c h0 ↦ by
      obtain ⟨U, hU⟩ := hdvd_Q c (embed24 1 3 D) h0
      have hDemb_ne : embed24 1 3 D ≠ 0 := fun h' ↦
        hD (hembed24_inj (i := 1) (j := 3) (by decide) (by unfold embed24 at *; rwa [map_zero]))
      have hU0 : U ≠ 0 := fun h' ↦ hDemb_ne (by rw [hU, h', mul_zero])
      have hdeg := congrArg (degreeOf 0) hU
      rw [degreeOf_mul_eq_add hQ_irr.ne_zero hU0] at hdeg
      have hv0 : (embed24 1 3 D).degreeOf 0 = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr
        fun h ↦ by have := hembed24_vars 1 3 D h; simp at this)
      have hQ0 : Q.degreeOf 0 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ 0)
      omega
    have hrel13 : ∀ c : Fin 8,
        aeval (Y c) (embed24 1 3 D) * aeval (Y c) (pderiv 1 Q) =
        aeval (Y c) (embed24 1 3 N) * aeval (Y c) (pderiv 3 Q) := fun c ↦ by
      obtain ⟨W, hW⟩ := hdvd13
      have h := congrArg (aeval (Y c)) hW
      rw [map_sub, map_mul, map_mul, map_mul, hQY c, zero_mul] at h
      exact sub_eq_zero.mp h
    -- Apply `∂₆` to C5, C4, and C2!
    have hc5_6 : aeval (Y 5) (pderiv 1 Q) * pderivFrac 6 (Y 5 1) +
        aeval (Y 5) (pderiv 3 Q) * pderivFrac 6 (Y 5 3) = 0 := by
      have hc := hchain 6 5; rw [Fin.sum_univ_four, hd6_Y50, hd6_Y52] at hc; linear_combination hc
    have h45_13 : aeval (Y 4) (pderiv 1 Q) * pderivFrac 6 (Y 4 1) +
        aeval (Y 4) (pderiv 3 Q) * pderivFrac 6 (Y 4 3) = 0 := by
      have hD45 : aeval (Y 4) (embed24 1 3 D) = aeval (Y 5) (embed24 1 3 D) :=
        aeval_congr_vars fun v hv ↦ by
          have := hembed24_vars 1 3 D hv; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl; exact hY45_1; exact hY45_3
      have hN45 : aeval (Y 4) (embed24 1 3 N) = aeval (Y 5) (embed24 1 3 N) :=
        aeval_congr_vars fun v hv ↦ by
          have := hembed24_vars 1 3 N hv; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl; exact hY45_1; exact hY45_3
      have hmul : aeval (Y 5) (embed24 1 3 D) * aeval (Y 5) (pderiv 3 Q) *
          (aeval (Y 4) (pderiv 1 Q) * pderivFrac 6 (Y 4 1) +
           aeval (Y 4) (pderiv 3 Q) * pderivFrac 6 (Y 4 3)) = 0 := by
        rw [hY45_1, hY45_3]
        have r4 := hrel13 4; have r5 := hrel13 5
        rw [hD45, hN45] at r4
        linear_combination aeval (Y 4) (pderiv 3 Q) * aeval (Y 5) (embed24 1 3 D) * hc5_6 +
          pderivFrac 6 (Y 5 1) * (aeval (Y 5) (pderiv 3 Q) * r4 - aeval (Y 4) (pderiv 3 Q) * r5)
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (hD_ev_ne 5) (hQk_ne 5 3))
    have hc4_6 : aeval (Y 4) (pderiv 0 Q) * pderivFrac 6 (Y 4 0) +
        aeval (Y 4) (pderiv 2 Q) * pderivFrac 6 (Y 4 2) = 0 := by
      have hc := hchain 6 4; rw [Fin.sum_univ_four] at hc; linear_combination hc - h45_13
    have hc2_6 : aeval (Y 2) (pderiv 1 Q) * pderivFrac 6 (Y 4 0) +
        aeval (Y 2) (pderiv 3 Q) * pderivFrac 6 (Y 4 2) = 0 := by
      have hc := hchain 6 2; rw [Fin.sum_univ_four, hd6_Y20, hd6_Y22, ← hY42_0, ← hY42_2] at hc
      linear_combination hc
    have hdvd02 : Q ∣ embed24 0 2 D * pderiv 0 Q - embed24 0 2 N * pderiv 2 Q := by
      apply hdvd_Q 4
      change aeval (Y 4) _ = 0
      have hD42 : aeval (Y 4) (embed24 0 2 D) = aeval (Y 2) (embed24 1 3 D) := by
        simp only [embed24, aeval_rename]
        refine aeval_congr_vars fun v _ ↦ by fin_cases v <;> simp [hY42_0, hY42_2]
      have hN42 : aeval (Y 4) (embed24 0 2 N) = aeval (Y 2) (embed24 1 3 N) := by
        simp only [embed24, aeval_rename]
        refine aeval_congr_vars fun v _ ↦ by fin_cases v <;> simp [hY42_0, hY42_2]
      simp only [map_sub, map_mul, hD42, hN42]
      have hmul : aeval (Y 2) (pderiv 3 Q) * pderivFrac 6 (Y 4 0) *
          (aeval (Y 2) (embed24 1 3 D) * aeval (Y 4) (pderiv 0 Q) -
           aeval (Y 2) (embed24 1 3 N) * aeval (Y 4) (pderiv 2 Q)) = 0 := by
        linear_combination
          aeval (Y 2) (embed24 1 3 D) * (aeval (Y 2) (pderiv 3 Q) * hc4_6 - aeval (Y 4) (pderiv 2 Q) * hc2_6) +
          aeval (Y 4) (pderiv 2 Q) * pderivFrac 6 (Y 4 0) * (hrel13 2)
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (hQk_ne 2 3) hd6_Y40_ne)
    exact equalSpan02_of_div_Q hQ_irr hQ hQ_vars hD hN hdvd13 hdvd02
  · -- **GENERIC BRANCH (`∂₅(Y 4 1) ≠ 0`)**: 2-term derivation `D = ∂₆ - α ∂₅`!
    -- From C4 and C5 under `∂₅`: `(Q_1 / Q_3)(Y 4) = (Q_1 / Q_3)(Y 5)`!
    have hc4_5 : aeval (Y 4) (pderiv 1 Q) * pderivFrac 5 (Y 4 1) +
        aeval (Y 4) (pderiv 3 Q) * pderivFrac 5 (Y 4 3) = 0 := by
      have hc := hchain 5 4; rw [Fin.sum_univ_four, hd5_Y40, hd5_Y42] at hc; linear_combination hc
    have hc5_5 : aeval (Y 5) (pderiv 1 Q) * pderivFrac 5 (Y 4 1) +
        aeval (Y 5) (pderiv 3 Q) * pderivFrac 5 (Y 4 3) = 0 := by
      have hc := hchain 5 5; rw [Fin.sum_univ_four, hd5_Y50, hd5_Y52, ← hY45_1, ← hY45_3] at hc
      linear_combination hc
    have hrat45 : aeval (Y 4) (pderiv 1 Q) / aeval (Y 4) (pderiv 3 Q) =
        aeval (Y 5) (pderiv 1 Q) / aeval (Y 5) (pderiv 3 Q) := by
      rw [div_eq_div_iff (hQk_ne 4 3) (hQk_ne 5 3)]
      have hmul : pderivFrac 5 (Y 4 1) *
          (aeval (Y 4) (pderiv 1 Q) * aeval (Y 5) (pderiv 3 Q) -
           aeval (Y 5) (pderiv 1 Q) * aeval (Y 4) (pderiv 3 Q)) = 0 := by
        linear_combination aeval (Y 5) (pderiv 3 Q) * hc4_5 - aeval (Y 4) (pderiv 3 Q) * hc5_5
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdeg5)
    -- Define the 2-term derivation `Df f := ∂₆ f - α * ∂₅ f` with `α := ∂₆(Y 4 1) / ∂₅(Y 4 1)`:
    let α : RatF (Fin 11) K := pderivFrac 6 (Y 4 1) / pderivFrac 5 (Y 4 1)
    let Df (f : RatF (Fin 11) K) : RatF (Fin 11) K := pderivFrac 6 f - α * pderivFrac 5 f
    have hDf_aeval : ∀ (c : Fin 8) (R : MvPolynomial (Fin 4) K),
        Df (aeval (Y c) R) = ∑ k : Fin 4, aeval (Y c) (pderiv k R) * Df (Y c k) := fun c R ↦ by
      simp only [Df, pderivFrac_aeval, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hDf_Y50 : Df (Y 5 0) = 0 := by simp [Df, hd6_Y50, hd5_Y50]
    have hDf_Y52 : Df (Y 5 2) = 0 := by simp [Df, hd6_Y52, hd5_Y52]
    have hDf_Y41 : Df (Y 4 1) = 0 := by
      simp only [Df, α]; field_simp [hdeg5]; ring
    have hDf_Y51 : Df (Y 5 1) = 0 := by rw [← hY45_1]; exact hDf_Y41
    have hDf_Y53 : Df (Y 5 3) = 0 := by
      have h0 : Df (aeval (Y 5) Q) = 0 := by rw [hQY 5]; simp [Df, pderivFrac_zero]
      rw [hDf_aeval 5 Q, Fin.sum_univ_four, hDf_Y50, hDf_Y51, hDf_Y52] at h0
      simp only [mul_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hQk_ne 5 3)
    have hDf_Y43 : Df (Y 4 3) = 0 := by rw [hY45_3]; exact hDf_Y53
    have hDf_Y40_eq : Df (Y 4 0) = pderivFrac 6 (Y 4 0) := by simp [Df, hd5_Y40]
    have hDf_Y40_ne : Df (Y 4 0) ≠ 0 := by rw [hDf_Y40_eq]; exact hd6_Y40_ne
    -- From C4 and C2 under `Df`: `(Q_0 / Q_2)(Y 4) = (Q_1 / Q_3)(Y 2)`!
    have hDf_c4 : aeval (Y 4) (pderiv 0 Q) * Df (Y 4 0) + aeval (Y 4) (pderiv 2 Q) * Df (Y 4 2) = 0 := by
      have h0 : Df (aeval (Y 4) Q) = 0 := by rw [hQY 4]; simp [Df, pderivFrac_zero]
      rw [hDf_aeval 4 Q, Fin.sum_univ_four, hDf_Y41, hDf_Y43] at h0; linear_combination h0
    have hDf_c2 : aeval (Y 2) (pderiv 1 Q) * Df (Y 4 0) + aeval (Y 2) (pderiv 3 Q) * Df (Y 4 2) = 0 := by
      have hc := hchain 6 2; rw [Fin.sum_univ_four, hd6_Y20, hd6_Y22, ← hY42_0, ← hY42_2] at hc
      have hDf_Y42_eq : Df (Y 4 2) = pderivFrac 6 (Y 4 2) := by simp [Df, hd5_Y42]
      rw [hDf_Y40_eq, hDf_Y42_eq]; linear_combination hc
    have hrat42 : aeval (Y 4) (pderiv 0 Q) / aeval (Y 4) (pderiv 2 Q) =
        aeval (Y 2) (pderiv 1 Q) / aeval (Y 2) (pderiv 3 Q) := by
      rw [div_eq_div_iff (hQk_ne 4 2) (hQk_ne 2 3)]
      have hmul : Df (Y 4 0) *
          (aeval (Y 4) (pderiv 0 Q) * aeval (Y 2) (pderiv 3 Q) -
           aeval (Y 2) (pderiv 1 Q) * aeval (Y 4) (pderiv 2 Q)) = 0 := by
        linear_combination aeval (Y 2) (pderiv 3 Q) * hDf_c4 - aeval (Y 4) (pderiv 2 Q) * hDf_c2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hDf_Y40_ne)
    -- Apply `Df` to `hrat45`: RHS has `Df = 0`!
    have hDf_div : ∀ a b : RatF (Fin 11) K, Df (a / b) = (Df a * b - a * Df b) / b ^ 2 := fun a b ↦ by
      simp only [Df, pderivFrac_div]; ring
    have hDf_rhs : Df (aeval (Y 5) (pderiv 1 Q) / aeval (Y 5) (pderiv 3 Q)) = 0 := by
      rw [hDf_div, hDf_aeval 5 (pderiv 1 Q), hDf_aeval 5 (pderiv 3 Q),
        Fin.sum_univ_four, Fin.sum_univ_four, hDf_Y50, hDf_Y51, hDf_Y52, hDf_Y53]
      simp
    have hDf_lhs : Df (aeval (Y 4) (pderiv 1 Q) / aeval (Y 4) (pderiv 3 Q)) = 0 := by
      rw [hrat45, hDf_rhs]
    rw [hDf_div, div_eq_zero_iff] at hDf_lhs
    have hDf_num := hDf_lhs.resolve_right (pow_ne_zero 2 (hQk_ne 4 3))
    rw [hDf_aeval 4 (pderiv 1 Q), hDf_aeval 4 (pderiv 3 Q), Fin.sum_univ_four, Fin.sum_univ_four,
      hDf_Y41, hDf_Y43] at hDf_num
    -- Eliminate `Df (Y 4 2)` via `hDf_c4` and divide by `Df (Y 4 0) ≠ 0`!
    let PDE : MvPolynomial (Fin 4) K :=
      pderiv 2 Q * (pderiv 0 (pderiv 1 Q) * pderiv 3 Q - pderiv 1 Q * pderiv 0 (pderiv 3 Q)) -
      pderiv 0 Q * (pderiv 2 (pderiv 1 Q) * pderiv 3 Q - pderiv 1 Q * pderiv 2 (pderiv 3 Q))
    have hPDE_Y4 : aeval (Y 4) PDE = 0 := by
      have hmul : Df (Y 4 0) * aeval (Y 4) PDE = 0 := by
        simp only [PDE, map_sub, map_mul]
        linear_combination aeval (Y 4) (pderiv 2 Q) * hDf_num -
          (aeval (Y 4) (pderiv 2 (pderiv 1 Q)) * aeval (Y 4) (pderiv 3 Q) -
           aeval (Y 4) (pderiv 1 Q) * aeval (Y 4) (pderiv 2 (pderiv 3 Q))) * hDf_c4
      exact (mul_eq_zero.mp hmul).resolve_left hDf_Y40_ne
    have hdvd_PDE : Q ∣ PDE := hdvd_Q 4 PDE hPDE_Y4
    -- Pull `Q_1 / Q_3` to `RatF (Fin 3) K` (`X 0 = Y_0, X 1 = Y_1, X 2 = Y_3`, `Y_2 = -evalVarZero 2 Q / pderiv 2 Q`)!
    let proj3 (R : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 3) K :=
      aeval (![X 0, X 1, 0, X 2] : Fin 4 → MvPolynomial (Fin 3) K) R
    have hproj3_eq : ∀ R : MvPolynomial (Fin 4) K, (2 : Fin 4) ∉ R.vars →
        rename (![0, 1, 3] : Fin 3 → Fin 4) (proj3 R) = R := fun R hR ↦ by
      have hmem : R ∈ supported K (↑({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
        mem_supported.mpr fun v hv ↦ by
          fin_cases v <;> simp at hv ⊢
          exact (hR hv).elim
      rw [supported_eq_adjoin_X] at hmem
      refine Algebra.adjoin_induction
        (p := fun f _ ↦ rename (![0, 1, 3] : Fin 3 → Fin 4) (proj3 f) = f)
        ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨v, hv, rfl⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl <;> simp [proj3]
      · intro r; simp [proj3]
      · intro a b _ _ ha hb; simp only [proj3, map_add] at ha hb ⊢; rw [ha, hb]
      · intro a b _ _ ha hb; simp only [proj3, map_mul] at ha hb ⊢; rw [ha, hb]
    have hproj3_ne : ∀ R : MvPolynomial (Fin 4) K, (2 : Fin 4) ∉ R.vars → R ≠ 0 → proj3 R ≠ 0 :=
      fun R hR hne h0 ↦ hne (by rw [← hproj3_eq R hR, h0, map_zero])
    have hp2Q_ne : pderiv 2 Q ≠ 0 := fun h0 ↦ by
      have hsp := eq_pderiv_mul_X_add_of_deg_le_one (hQ 2)
      rw [h0, zero_mul, zero_add] at hsp
      exact notMem_vars_evalVarZero 2 Q (hsp ▸ (by rw [hQ_vars]; exact mem_univ 2))
    have hp2Q_3_ne : toRat (proj3 (pderiv 2 Q)) ≠ 0 :=
      toRat_ne_zero_iff.mpr (hproj3_ne _ (notMem_vars_pderiv_of_deg_le_one (hQ 2)) hp2Q_ne)
    let Y2_3 : RatF (Fin 3) K := -toRat (proj3 (evalVarZero 2 Q)) / toRat (proj3 (pderiv 2 Q))
    let pt3 : Fin 4 → RatF (Fin 3) K := ![toRat (X 0), toRat (X 1), Y2_3, toRat (X 2)]
    have hpt3_of_not2 : ∀ R : MvPolynomial (Fin 4) K, (2 : Fin 4) ∉ R.vars →
        aeval pt3 R = toRat (proj3 R) := fun R hR ↦ by
      have hmem : R ∈ supported K (↑({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
        mem_supported.mpr fun v hv ↦ by fin_cases v <;> simp at hv ⊢; exact (hR hv).elim
      rw [supported_eq_adjoin_X] at hmem
      refine Algebra.adjoin_induction (p := fun f _ ↦ aeval pt3 f = toRat (proj3 f)) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨v, hv, rfl⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl <;> simp [pt3, proj3]
      · intro r; simp [proj3]; rfl
      · intro a b _ _ ha hb; simp only [proj3, map_add, toRat_add] at ha hb ⊢; rw [ha, hb]
      · intro a b _ _ ha hb; simp only [proj3, map_mul, toRat_mul] at ha hb ⊢; rw [ha, hb]
    have hQ_pt3 : aeval pt3 Q = 0 := by
      conv_lhs => rw [eq_pderiv_mul_X_add_of_deg_le_one (hQ 2)]
      rw [map_add, map_mul, aeval_X, hpt3_of_not2 _ (notMem_vars_pderiv_of_deg_le_one (hQ 2)),
        hpt3_of_not2 _ (notMem_vars_evalVarZero 2 Q)]
      simp only [pt3, Matrix.cons_val, Y2_3]
      field_simp [hp2Q_3_ne]; ring
    -- `aeval pt3 R = 0 ↔ Q ∣ R` for any `R : MvPolynomial (Fin 4) K`!
    have hdvd_of_pt3 : ∀ R : MvPolynomial (Fin 4) K, aeval pt3 R = 0 → Q ∣ R := by
      intro R hR0
      let d := R.degreeOf 2
      -- Clear denominators `(pderiv 2 Q)^d * R` using `Q = pderiv 2 Q * X 2 + evalVarZero 2 Q`!
      -- In `MvPolynomial (Fin 4) K`, induction on `R.degreeOf 2` gives `∃ S, 2 ∉ S.vars ∧ Q ∣ (pderiv 2 Q)^d * R - S`!
      have hred : ∀ (n : ℕ) (F : MvPolynomial (Fin 4) K), F.degreeOf 2 ≤ n →
          ∃ S : MvPolynomial (Fin 4) K, (2 : Fin 4) ∉ S.vars ∧
            Q ∣ (pderiv 2 Q) ^ n * F - S := by
        intro n; induction n with
        | zero =>
          intro F hF
          have hnot2 : (2 : Fin 4) ∉ F.vars := fun h ↦ by
            have := mem_vars_iff_degreeOf_ne_zero.mp h; omega
          exact ⟨F, hnot2, by simp⟩
        | succ n ih =>
          intro F hF
          -- Write `F = F1 * X 2 + F0`? Wait: `F` has `degreeOf 2 ≤ n + 1`, split `F` into `X 2^k` terms!
          -- Simpler: `F = (∑ m ∈ F.support.filter (m 2 = n+1), monomial (m - single 2 1) (F.coeff m)) * X 2 + (∑ m ∈ F.support.filter (m 2 ≤ n), monomial m (F.coeff m))`!
          let F_hi : MvPolynomial (Fin 4) K :=
            ∑ m ∈ F.support.filter (fun m ↦ m 2 = n + 1),
              monomial (m - Finsupp.single 2 1) (F.coeff m)
          let F_lo : MvPolynomial (Fin 4) K :=
            ∑ m ∈ F.support.filter (fun m ↦ m 2 ≤ n), monomial m (F.coeff m)
          have hF_split : F = F_hi * X 2 + F_lo := by
            ext m
            simp only [F_hi, F_lo, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_mul,
              coeff_sum, X, monomial_mul_monomial, mul_one, coeff_monomial]
            by_cases hm : m ∈ F.support
            · have hle : m 2 ≤ n + 1 := (degreeOf_eq_sup 2 F ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e 2) hm).trans hF
              by_cases htop : m 2 = n + 1
              · have h1 : (∑ x ∈ F.support.filter (fun m ↦ m 2 = n + 1),
                    if x - Finsupp.single 2 1 + Finsupp.single 2 1 = m then F.coeff x else 0) = F.coeff m := by
                  rw [Finset.sum_eq_single m]
                  · have heq : m - Finsupp.single 2 1 + Finsupp.single 2 1 = m := by
                      ext j; by_cases hj : j = 2
                      · subst hj; simp [htop]
                      · simp [hj]
                    rw [if_pos heq]
                  · intro x hx hxm; rw [if_neg]; intro heq
                    have hx2 := (Finset.mem_filter.mp hx).2
                    apply hxm; ext j; have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
                    by_cases hj : j = 2
                    · subst hj; simp [hx2, htop]
                    · simpa [hj] using this
                  · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm, htop⟩) h
                have h2 : (∑ x ∈ F.support.filter (fun m ↦ m 2 ≤ n),
                    if x = m then F.coeff x else 0) = 0 :=
                  Finset.sum_eq_zero fun x hx ↦ if_neg fun h ↦ by
                    have := (Finset.mem_filter.mp hx).2; rw [h] at this; omega
                rw [h1, h2, add_zero]
              · have hle' : m 2 ≤ n := by omega
                have h1 : (∑ x ∈ F.support.filter (fun m ↦ m 2 = n + 1),
                    if x - Finsupp.single 2 1 + Finsupp.single 2 1 = m then F.coeff x else 0) = 0 :=
                  Finset.sum_eq_zero fun x hx ↦ if_neg fun heq ↦ by
                    have hx2 := (Finset.mem_filter.mp hx).2
                    have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) heq
                    simp [hx2] at this; omega
                have h2 : (∑ x ∈ F.support.filter (fun m ↦ m 2 ≤ n),
                    if x = m then F.coeff x else 0) = F.coeff m := by
                  rw [Finset.sum_eq_single m]
                  · simp
                  · intro x _ hxm; simp [hxm]
                  · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm, hle'⟩) h
                rw [h1, h2, zero_add]
            · rw [notMem_support_iff.mp hm]
              have h1 : (∑ x ∈ F.support.filter (fun m ↦ m 2 = n + 1),
                  if x - Finsupp.single 2 1 + Finsupp.single 2 1 = m then F.coeff x else 0) = 0 :=
                Finset.sum_eq_zero fun x hx ↦ by
                  split_ifs with heq
                  · have hx2 := (Finset.mem_filter.mp hx).2
                    have hxm : x = m := by
                      ext j; have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
                      by_cases hj : j = 2
                      · subst hj; simp [hx2] at this ⊢; omega
                      · simpa [hj] using this
                    exact absurd (hxm ▸ (Finset.mem_filter.mp hx).1) hm
                  · rfl
              have h2 : (∑ x ∈ F.support.filter (fun m ↦ m 2 ≤ n),
                  if x = m then F.coeff x else 0) = 0 :=
                Finset.sum_eq_zero fun x hx ↦ if_neg fun (h : x = m) ↦ hm (h ▸ (Finset.mem_filter.mp hx).1)
              rw [h1, h2, add_zero]
          -- Replace `pderiv 2 Q * X 2` by `-evalVarZero 2 Q` mod `Q`!
          let F' : MvPolynomial (Fin 4) K := -evalVarZero 2 Q * F_hi + pderiv 2 Q * F_lo
          have hdeg_mon : ∀ (e : Fin 4 →₀ ℕ) (c : K), (monomial e c : MvPolynomial (Fin 4) K).degreeOf 2 ≤ e 2 := by
            intro e c; rw [degreeOf_eq_sup]
            refine Finset.sup_le fun d hd ↦ ?_
            have := support_monomial_subset hd; simp only [mem_singleton] at this; rw [this]
          have hF'_deg : F'.degreeOf 2 ≤ n := by
            have hd_hi : F_hi.degreeOf 2 ≤ n := by
              refine (degreeOf_sum_le 2 _ _).trans (Finset.sup_le fun m hm ↦ ?_)
              have hm2 := (Finset.mem_filter.mp hm).2
              exact (hdeg_mon _ _).trans (by simp [hm2])
            have hd_lo : F_lo.degreeOf 2 ≤ n := by
              refine (degreeOf_sum_le 2 _ _).trans (Finset.sup_le fun m hm ↦ ?_)
              have hm2 := (Finset.mem_filter.mp hm).2
              exact (hdeg_mon _ _).trans hm2
            have hz0 : (evalVarZero 2 Q).degreeOf 2 = 0 :=
              not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_evalVarZero 2 Q))
            have hp0 : (pderiv 2 Q).degreeOf 2 = 0 :=
              not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hQ 2)))
            refine (degreeOf_add_le 2 _ _).trans (max_le ?_ ?_)
            · exact (degreeOf_mul_le 2 _ _).trans (by rw [degreeOf_neg, hz0, zero_add]; exact hd_hi)
            · exact (degreeOf_mul_le 2 _ _).trans (by rw [hp0, zero_add]; exact hd_lo)
          obtain ⟨S, hS2, hQdvd⟩ := ih F' hF'_deg
          refine ⟨S, hS2, ?_⟩
          have hQ2 := eq_pderiv_mul_X_add_of_deg_le_one (hQ 2)
          have hstep : (pderiv 2 Q) ^ (n + 1) * F - S =
              Q * ((pderiv 2 Q) ^ n * F_hi) + ((pderiv 2 Q) ^ n * F' - S) := by
            dsimp only [F']
            linear_combination (pderiv 2 Q ^ (n + 1)) * hF_split - (pderiv 2 Q ^ n * F_hi) * hQ2
          rw [hstep]
          exact dvd_add (dvd_mul_right Q _) hQdvd
      obtain ⟨S, hS2, W, hW⟩ := hred (R.degreeOf 2) R (le_refl _)
      -- Wait: use `R.degreeOf 2` directly:
      have hS0 : S = 0 := by
        have h := congrArg (aeval pt3) hW
        rw [map_sub, map_mul, map_pow, hR0, mul_zero, zero_sub, map_mul, hQ_pt3, zero_mul,
          neg_eq_zero, hpt3_of_not2 S hS2] at h
        exact hproj3_eq S hS2 ▸ (by rw [toRat_eq_zero_iff.mp h, map_zero])
      rw [hS0, sub_zero] at hW
      have hdvd_prod : Q ∣ (pderiv 2 Q) ^ (R.degreeOf 2) * R := ⟨W, hW⟩
      have hnot_p2 : ¬ Q ∣ pderiv 2 Q := fun ⟨U, hU⟩ ↦ by
        have hU0 : U ≠ 0 := fun h ↦ hp2Q_ne (by rw [hU, h, mul_zero])
        have hd := congrArg (degreeOf 2) hU
        rw [degreeOf_mul_eq_add hQ_irr.ne_zero hU0] at hd
        have hp0 : (pderiv 2 Q).degreeOf 2 = 0 :=
          not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hQ 2)))
        have hQ2 : Q.degreeOf 2 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ 2)
        omega
      exact (hQ_irr.prime.dvd_or_dvd hdvd_prod).resolve_left fun hpow ↦
        hnot_p2 (hQ_irr.prime.dvd_of_dvd_pow hpow)
    -- Now differentiate `h3 := aeval pt3 (pderiv 1 Q) / aeval pt3 (pderiv 3 Q)` w.r.t. `0` in `RatF (Fin 3) K`!
    have hpt3_Q3_ne : aeval pt3 (pderiv 3 Q) ≠ 0 := fun h0 ↦ by
      have hd := hdvd_of_pt3 (pderiv 3 Q) h0
      have hp3_ne : pderiv 3 Q ≠ 0 := fun hp0 ↦ by
        have hsp := eq_pderiv_mul_X_add_of_deg_le_one (hQ 3)
        rw [hp0, zero_mul, zero_add] at hsp
        exact notMem_vars_evalVarZero 3 Q (hsp ▸ (by rw [hQ_vars]; exact mem_univ 3))
      obtain ⟨U, hU⟩ := hd
      have hU0 : U ≠ 0 := fun h ↦ hp3_ne (by rw [hU, h, mul_zero])
      have hdeg := congrArg (degreeOf 3) hU
      rw [degreeOf_mul_eq_add hQ_irr.ne_zero hU0] at hdeg
      have hp0 : (pderiv 3 Q).degreeOf 3 = 0 :=
        not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hQ 3)))
      have hQ3 : Q.degreeOf 3 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ 3)
      omega
    have hpt3_Q2_ne : aeval pt3 (pderiv 2 Q) ≠ 0 := by
      rw [hpt3_of_not2 _ (notMem_vars_pderiv_of_deg_le_one (hQ 2))]; exact hp2Q_3_ne
    have hp0_Y2_3 : aeval pt3 (pderiv 0 Q) + aeval pt3 (pderiv 2 Q) * pderivFrac 0 Y2_3 = 0 := by
      have h := congrArg (pderivFrac 0) hQ_pt3
      rw [pderivFrac_aeval, pderivFrac_zero, Fin.sum_univ_four] at h
      simp only [pt3, Matrix.cons_val, pderivFrac_X, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
        add_zero] at h
      exact h
    let h3 : RatF (Fin 3) K := aeval pt3 (pderiv 1 Q) / aeval pt3 (pderiv 3 Q)
    have hp0_h3 : pderivFrac 0 h3 = 0 := by
      dsimp only [h3]
      rw [pderivFrac_div, div_eq_zero_iff]
      left
      rw [pderivFrac_aeval, pderivFrac_aeval, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [pt3, Matrix.cons_val, pderivFrac_X, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
        add_zero]
      have hPDE3 : aeval pt3 PDE = 0 := by
        obtain ⟨W, hW⟩ := hdvd_PDE
        rw [hW, map_mul, hQ_pt3, zero_mul]
      simp only [PDE, map_sub, map_mul] at hPDE3
      have hmul : aeval pt3 (pderiv 2 Q) *
          ((aeval pt3 (pderiv 0 (pderiv 1 Q)) + aeval pt3 (pderiv 2 (pderiv 1 Q)) * pderivFrac 0 Y2_3) *
            aeval pt3 (pderiv 3 Q) -
           aeval pt3 (pderiv 1 Q) *
            (aeval pt3 (pderiv 0 (pderiv 3 Q)) + aeval pt3 (pderiv 2 (pderiv 3 Q)) * pderivFrac 0 Y2_3)) = 0 := by
        linear_combination hPDE3 +
          (aeval pt3 (pderiv 2 (pderiv 1 Q)) * aeval pt3 (pderiv 3 Q) -
           aeval pt3 (pderiv 1 Q) * aeval pt3 (pderiv 2 (pderiv 3 Q))) * hp0_Y2_3
      exact (mul_eq_zero.mp hmul).resolve_left hpt3_Q2_ne
    -- By `exists_vars_subset_of_pderivFrac_eq_zero`, `h3 = toRat N3 / toRat D3` with `vars ⊆ {1, 2}`!
    obtain ⟨N3, D3, hD3_ne, -, hN3_v, hD3_v, hh3_eq⟩ :=
      exists_vars_subset_of_pderivFrac_eq_zero (S := ({1, 2} : Finset (Fin 3))) (f := h3)
        (fun w hw ↦ by
          fin_cases w
          · exact hp0_h3
          · simp at hw
          · simp at hw)
    -- Map `N3, D3 ∈ K[X_1, X_2]` to `N, D : MvPolynomial (Fin 2) K`:
    let to2 (F : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 2) K :=
      aeval (![0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) K) F
    have hto2_back : ∀ F : MvPolynomial (Fin 3) K, F.vars ⊆ {1, 2} →
        aeval pt3 (embed24 1 3 (to2 F)) = toRat F := fun F hF ↦ by
      have hmem : F ∈ supported K (↑({1, 2} : Finset (Fin 3)) : Set (Fin 3)) :=
        mem_supported.mpr (by exact_mod_cast hF)
      rw [supported_eq_adjoin_X] at hmem
      refine Algebra.adjoin_induction
        (p := fun f _ ↦ aeval pt3 (embed24 1 3 (to2 f)) = toRat f) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨v, hv, rfl⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl <;> simp [to2, embed24, pt3]
      · intro r; simp [to2, embed24]; rfl
      · intro a b _ _ ha hb; simp only [to2, embed24, map_add, toRat_add] at ha hb ⊢; rw [ha, hb]
      · intro a b _ _ ha hb; simp only [to2, embed24, map_mul, toRat_mul] at ha hb ⊢; rw [ha, hb]
    let D := to2 D3; let N := to2 N3
    have hD_ne : D ≠ 0 := fun h0 ↦ hD3_ne (toRat_injective (by
      rw [← hto2_back D3 hD3_v, show to2 D3 = 0 from h0]; simp [embed24]))
    have hN3_ne : N3 ≠ 0 := fun h0 ↦ by
      rw [h0, toRat_zero, zero_div] at hh3_eq
      have h10 : aeval pt3 (pderiv 1 Q) = 0 := (div_eq_zero_iff.mp hh3_eq).resolve_right hpt3_Q3_ne
      have hd := hdvd_of_pt3 (pderiv 1 Q) h10
      have hp1_ne : pderiv 1 Q ≠ 0 := fun hp0 ↦ by
        have hsp := eq_pderiv_mul_X_add_of_deg_le_one (hQ 1)
        rw [hp0, zero_mul, zero_add] at hsp
        exact notMem_vars_evalVarZero 1 Q (hsp ▸ (by rw [hQ_vars]; exact mem_univ 1))
      obtain ⟨U, hU⟩ := hd
      have hU0 : U ≠ 0 := fun h ↦ hp1_ne (by rw [hU, h, mul_zero])
      have hdeg := congrArg (degreeOf 1) hU
      rw [degreeOf_mul_eq_add hQ_irr.ne_zero hU0] at hdeg
      have hp0 : (pderiv 1 Q).degreeOf 1 = 0 :=
        not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hQ 1)))
      have hQ1 : Q.degreeOf 1 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ 1)
      omega
    have hN_ne : N ≠ 0 := fun h0 ↦ hN3_ne (toRat_injective (by
      rw [← hto2_back N3 hN3_v, show to2 N3 = 0 from h0]; simp [embed24]))
    have hdvd13 : Q ∣ embed24 1 3 D * pderiv 1 Q - embed24 1 3 N * pderiv 3 Q := by
      apply hdvd_of_pt3
      rw [map_sub, map_mul, map_mul, hto2_back D3 hD3_v, hto2_back N3 hN3_v]
      have hD3_rat : toRat D3 ≠ 0 := toRat_ne_zero_iff.mpr hD3_ne
      have hEq := (div_eq_div_iff hpt3_Q3_ne hD3_rat).mp hh3_eq
      linear_combination hEq
    -- Evaluate `hdvd13` at `Y 2` and combine with `hrat42` to get `hdvd02`!
    have hdvd02 : Q ∣ embed24 0 2 D * pderiv 0 Q - embed24 0 2 N * pderiv 2 Q := by
      apply hdvd_Q 4
      change aeval (Y 4) _ = 0
      have hD42 : aeval (Y 4) (embed24 0 2 D) = aeval (Y 2) (embed24 1 3 D) := by
        simp only [embed24, aeval_rename]
        refine aeval_congr_vars fun v _ ↦ by fin_cases v <;> simp [hY42_0, hY42_2]
      have hN42 : aeval (Y 4) (embed24 0 2 N) = aeval (Y 2) (embed24 1 3 N) := by
        simp only [embed24, aeval_rename]
        refine aeval_congr_vars fun v _ ↦ by fin_cases v <;> simp [hY42_0, hY42_2]
      have hrel2 : aeval (Y 2) (embed24 1 3 D) * aeval (Y 2) (pderiv 1 Q) =
          aeval (Y 2) (embed24 1 3 N) * aeval (Y 2) (pderiv 3 Q) := by
        obtain ⟨W, hW⟩ := hdvd13
        have h := congrArg (aeval (Y 2)) hW
        rw [map_sub, map_mul, map_mul, map_mul, hQY 2, zero_mul] at h
        exact sub_eq_zero.mp h
      have h42_mul : aeval (Y 4) (pderiv 0 Q) * aeval (Y 2) (pderiv 3 Q) =
          aeval (Y 2) (pderiv 1 Q) * aeval (Y 4) (pderiv 2 Q) :=
        (div_eq_div_iff (hQk_ne 4 2) (hQk_ne 2 3)).mp hrat42
      simp only [map_sub, map_mul, hD42, hN42]
      have hmul : aeval (Y 2) (pderiv 3 Q) *
          (aeval (Y 2) (embed24 1 3 D) * aeval (Y 4) (pderiv 0 Q) -
           aeval (Y 2) (embed24 1 3 N) * aeval (Y 4) (pderiv 2 Q)) = 0 := by
        linear_combination aeval (Y 2) (embed24 1 3 D) * h42_mul +
          aeval (Y 4) (pderiv 2 Q) * hrel2
      exact (mul_eq_zero.mp hmul).resolve_left (hQk_ne 2 3)
    exact equalSpan02_of_div_Q hQ_irr hQ hQ_vars hD_ne hN_ne hdvd13 hdvd02

/-- **Step 3b (`edge2_can_equalSpan01`)**: `EqualSpan01 Q` in 5 lines via `Symmetry.gen 2`. -/
theorem edge2_can_equalSpan01 [IsAlgClosed K] [CharZero K] (mode : Edge2CanMode K)
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (canA mode) (canB mode)) :
    EqualSpan01 Q := by
  have hQ' : ∀ j : Fin 4, (rename (Equiv.swap (1 : Fin 4) 2) Q).degreeOf j ≤ 1 := fun j ↦ by
    obtain ⟨w, rfl⟩ := (Equiv.swap (1 : Fin 4) 2).surjective j
    rw [degreeOf_rename_of_injective (Equiv.swap (1 : Fin 4) 2).injective]
    exact hQ w
  have hP' : rename (Symmetry.gen 2) P =
      eval4Hom (rename (Equiv.swap 1 2) Q) (canA mode) (canB mode) := by
    rw [hP, rename_gen_two_eval4Hom_can]
  exact edge2_can_equalSpan02 mode (irreducible_rename_gen_two hirr)
    (polyMA_rename_gen_two hMA) (vars_rename_gen_two hvars)
    ((genericAgree_rename_gen_two hMA).mpr hGA) hQ' hP'

/-- **Step 3 Complete (`edge2_can_Q_linear_or_binomial`)**: for any canonical edge-2 pair GA rule
`P = eval4Hom Q (canA mode) (canB mode)`, there exists `γ ∈ GL₂(K)` such that
`mobPull4 Q (fun _ ↦ γ)` is either Linear or Complementary Binomial. -/
theorem edge2_can_Q_linear_or_binomial [IsAlgClosed K] [CharZero K] (mode : Edge2CanMode K)
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (canA mode) (canB mode)) :
    ∃ γ : K × K × K × K, gdet γ ≠ 0 ∧
      ((∃ a0 a1 a2 a3 a4 : K, a0 ≠ 0 ∧ a1 ≠ 0 ∧ a2 ≠ 0 ∧ a3 ≠ 0 ∧
          mobPull4 Q (fun _ ↦ γ) =
            C a0 * X 0 + C a1 * X 1 + C a2 * X 2 + C a3 * X 3 + C a4) ∨
       (∃ (S : Finset (Fin 4)) (c1 c2 : K), c1 ≠ 0 ∧ c2 ≠ 0 ∧
          mobPull4 Q (fun _ ↦ γ) =
            C c1 * (∏ j ∈ S, X j) + C c2 * (∏ j ∈ Sᶜ, X j))) :=
  edge2_Q_linear_or_binomial
    (edge2_can_equalSpan02 mode hirr hMA hvars hGA hQ hP)
    (edge2_can_equalSpan01 mode hirr hMA hvars hGA hQ hP)

end

end IntegrableSystems.CubeType.O2DirectPhase2
