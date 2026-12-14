module

public import IntegrableSystems.Classification.O2DirectPhase2.AntipodalPairStep1
public import IntegrableSystems.Classification.O2DirectPhase2.QuadOrbit

/-!
# O2 Direct Proof Phase 2 — Antipodal-Pair Rank ≤ 2 Master Classification (`AntipodalPair`)

Completes **Step 4** of the direct algebraic proof for `AntipodalPairRankLE2 P` (the 4 antipodal
vertex pairs `(0,7), (1,6), (2,5), (3,4)`):

* **Case P (Parabolic, `irrClass_of_anti_can_par`)**: `P' ∣ (∂₄ + ∂₅ + ∂₆ − c₀ ∂₇) P'` has
  strictly smaller total degree than `P'`, forcing the derivative to vanish identically; setting
  `X₀ = X₁ = X₂ = X₃ = 0` kills all five degree-`≥ 3` monomials of `Q'`, so `P'.totalDegree ≤ 2`
  and `QuadOrbit.irrClass_of_totalDegree_le_two` finishes in one line.
* **Case H (Hyperbolic, `irrClass_of_anti_can_hyp`)**:
  1. Two 4-cube Lie derivations `D₁` and `D₄` propagate `U₁, U₃, V₀, U₀` across the 4-cube to two
     extra Euler symmetries `W₁` and `W₄` (`P' ∣ W₁(P')`, `P' ∣ W₄(P')`).
  2. Monomial-weight rigidity under `(V₀, V₀^rev, W₁, W₄)` is a finite combinatorial check showing
     that every full-4-variable-support `Q'` has either:
     * `|supp Q'| = 2` ⇒ complementary binomial (`O2Direct.irrClass_of_complementary_binomial`),
     * `s = (T, T, T, T)` and `deg Q' ∈ {1, 3}` ⇒ `QuadOrbit.irrClass_of_totalDegree_le_two` or
       `QuadOrbit.irrClass_of_mobius_totalDegree_le_two` (via `X_v ↦ 1/X_v`), or
     * `supp Q'` inside one of 10 explicit forbidden buckets (7 orbits under `Symmetry.gen 2` and
       `X_v ↦ 1/X_v`).
  3. A single `x₁ = 0` cross-vanishing lemma (`anti_Q0_C4_vanish`) on `crossPoly (evalP P') 0 1 = 0`
     plus `Symmetry.gen 2`, `cubePull (0, 1, 1, 0)`, and concrete-point evaluations kills all 7
     forbidden-bucket orbits.
* **Master Theorem (`irrClass_of_antipodalPairRankLE2`)**: every irreducible, full-support,
  multi-affine, generically agreeing 3D cube rule satisfying `AntipodalPairRankLE2 P` lies in
  `IrrClass P`.

Zero jet-tower imports, zero Singular certificates, pure-kernel Lean 4.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open O2Thm5Statement O2Direct CornerReversal Symmetry

noncomputable section

variable {K : Type*} [Field K]

/-! ## §1. Case P (Parabolic): Direct Degree-≤ 2 Collapse -/

/-- Existence of a monomial in `F.support` achieving `F.totalDegree`. -/
theorem exists_mem_support_totalDegree_eq {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} (hF : F ≠ 0) :
    ∃ m ∈ F.support, m.sum (fun _ k ↦ k) = F.totalDegree := by
  have hne : F.support.Nonempty := support_nonempty.mpr hF
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup F.support hne (fun e : σ →₀ ℕ ↦ e.sum (fun _ k ↦ k))
  exact ⟨m, hm, hmax.symm⟩

/-- Auxiliary: if `F.totalDegree ≥ 1`, then `(pderiv v F).totalDegree < F.totalDegree`. -/
theorem totalDegree_pderiv_lt' {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} (hpos : 1 ≤ F.totalDegree) (v : σ) :
    (pderiv v F).totalDegree < F.totalDegree := by
  rw [totalDegree]
  by_cases h0 : (pderiv v F).support = ∅
  · rw [h0, Finset.sup_empty]; exact lt_of_lt_of_le Nat.zero_lt_one hpos
  · rw [Finset.sup_lt_iff (lt_of_lt_of_le Nat.zero_lt_one hpos)]
    intro m hm
    have hnz : (pderiv v F).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hnz
    have hmem : m + Finsupp.single v 1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hnz)
    have hle : (m + Finsupp.single v 1).sum (fun _ k ↦ k) ≤ F.totalDegree :=
      Finset.le_sup (f := fun e : σ →₀ ℕ ↦ e.sum (fun _ k ↦ k)) hmem
    have hsum : (m + Finsupp.single v 1).sum (fun _ k ↦ k) = m.sum (fun _ k ↦ k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    omega

/-- Helper: `totalDegree (P * U) = P.totalDegree + U.totalDegree` over a field `K`. -/
theorem totalDegree_mul_eq_add_of_field {σ : Type*} [DecidableEq σ]
    {P U : MvPolynomial σ K} (hP : P ≠ 0) (hU : U ≠ 0) :
    (P * U).totalDegree = P.totalDegree + U.totalDegree := by
  -- Grade `MvPolynomial σ K` into `Polynomial (MvPolynomial σ K)` via `X i ↦ C (X i) * T`!
  let φ : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
    MvPolynomial.aeval (fun i : σ ↦ Polynomial.C (X i : MvPolynomial σ K) * Polynomial.X)
  have hφ_mon : ∀ (m : σ →₀ ℕ) (a : K),
      φ (monomial m a) = Polynomial.C (monomial m a) * Polynomial.X ^ (m.sum fun _ k ↦ k) := by
    intro m a
    simp only [φ, aeval_monomial]
    rw [Finsupp.prod_of_support_subset m (Finset.Subset.refl _) _ (fun _ _ ↦ pow_zero _)]
    have hprod : ∏ i ∈ m.support, (Polynomial.C (X i : MvPolynomial σ K) * Polynomial.X) ^ m i =
        Polynomial.C (∏ i ∈ m.support, (X i : MvPolynomial σ K) ^ m i) *
          Polynomial.X ^ (∑ i ∈ m.support, m i) := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 1
      simp_rw [← map_pow]
      rw [← map_prod]
    rw [hprod]
    have hmon : C a * ∏ i ∈ m.support, (X i : MvPolynomial σ K) ^ m i = monomial m a := by
      rw [monomial_eq, Finsupp.prod_of_support_subset m (Finset.Subset.refl _) _ (fun _ _ ↦ pow_zero _)]
    have hCa : algebraMap K (Polynomial (MvPolynomial σ K)) a = Polynomial.C (C a) := rfl
    rw [hCa, ← mul_assoc, ← map_mul, hmon]; rfl
  have hφ_coeff : ∀ (F : MvPolynomial σ K) (n : ℕ) (m : σ →₀ ℕ),
      ((φ F).coeff n).coeff m = if m.sum (fun _ k ↦ k) = n then F.coeff m else 0 := by
    intro F n m
    conv_lhs => rw [F.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
    by_cases hm : m ∈ F.support
    · rw [Finset.sum_eq_single m]
      · rw [hφ_mon, Polynomial.coeff_C_mul_X_pow]
        by_cases hmn : m.sum (fun _ k ↦ k) = n
        · rw [if_pos hmn.symm, if_pos hmn, coeff_monomial, if_pos rfl]
        · rw [if_neg (Ne.symm hmn), if_neg hmn]; simp
      · intro e _ hne
        rw [hφ_mon, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hen
        · rw [coeff_monomial, if_neg hne]
        · simp
      · intro h; exact absurd hm h
    · have h0 : F.coeff m = 0 := notMem_support_iff.mp hm
      simp only [h0, ite_self]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hne : e ≠ m := fun h ↦ hm (h ▸ he)
      rw [hφ_mon, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hen
      · rw [coeff_monomial, if_neg hne]
      · simp
  have hφ_deg : ∀ F : MvPolynomial σ K, F ≠ 0 → φ F ≠ 0 ∧ (φ F).natDegree = F.totalDegree := by
    intro F hF
    obtain ⟨m, hm, hmd⟩ := exists_mem_support_totalDegree_eq hF
    have htop : (φ F).coeff F.totalDegree ≠ 0 := by
      intro h0
      have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff m) h0
      rw [hφ_coeff, if_pos hmd] at this
      exact mem_support_iff.mp hm (by simpa using this)
    have hφ_ne : φ F ≠ 0 := fun h ↦ htop (by rw [h, Polynomial.coeff_zero])
    refine ⟨hφ_ne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero htop)⟩
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    ext e; rw [hφ_coeff]; simp only [MvPolynomial.coeff_zero]
    split_ifs with hen
    · by_contra hnz
      have hle : e.sum (fun _ k ↦ k) ≤ F.totalDegree :=
        Finset.le_sup (f := fun f : σ →₀ ℕ ↦ f.sum (fun _ k ↦ k)) (mem_support_iff.mpr hnz)
      omega
    · rfl
  have h1 := hφ_deg P hP
  have h2 := hφ_deg U hU
  have h3 := hφ_deg (P * U) (mul_ne_zero hP hU)
  rw [← h1.2, ← h2.2, ← h3.2, map_mul, Polynomial.natDegree_mul h1.1 h2.1]

/-- **Case P (Parabolic) finish (`irrClass_of_anti_can_par`)**:
If `P = eval4Hom Q (fun k ↦ C (c k) * X (antiPair k).1 + X (antiPair k).2) (fun _ ↦ 1)` satisfies
`P ∣ (∂₄ P + ∂₅ P + ∂₆ P − C c₀ * ∂₇ P)`, then `Q.totalDegree ≤ 2`, hence `P.totalDegree ≤ 2`,
hence `IrrClass P`! -/
theorem irrClass_of_anti_can_par [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    {c : Fin 4 → K} {c0 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (fun k ↦ C (c k) * X (antiPair k).1 + X (antiPair k).2) (fun _ ↦ 1))
    (hV0 : P ∣ (pderiv 4 P + pderiv 5 P + pderiv 6 P - C c0 * pderiv 7 P)) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hP_pos : 1 ≤ P.totalDegree := by
    have h0P : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
    obtain ⟨m, hm, hm0⟩ := (mem_vars_iff_mem_support 0).mp h0P
    have hle := Finset.le_sup (f := fun e : Fin 8 →₀ ℕ ↦ e.sum (fun _ k ↦ k)) hm
    have hm1 : 1 ≤ m.sum (fun _ k ↦ k) := by
      have hpos : 0 < m 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm0)
      have hle' : m 0 ≤ m.sum (fun _ k ↦ k) :=
        Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _) hm0
      omega
    rw [totalDegree]; omega
  -- Step 1: By degree comparison, `∂₄ P + ∂₅ P + ∂₆ P - C c0 * ∂₇ P = 0`!
  have hzero : pderiv 4 P + pderiv 5 P + pderiv 6 P - C c0 * pderiv 7 P = 0 := by
    obtain ⟨U, hU⟩ := hV0
    by_cases hU0 : U = 0
    · rw [hU, hU0, mul_zero]
    · exfalso
      have hlt : (pderiv 4 P + pderiv 5 P + pderiv 6 P - C c0 * pderiv 7 P).totalDegree < P.totalDegree := by
        refine (totalDegree_sub _ _).trans_lt (max_lt ?_ ?_)
        · refine (totalDegree_add _ _).trans_lt (max_lt ?_ (totalDegree_pderiv_lt' hP_pos 6))
          exact (totalDegree_add _ _).trans_lt (max_lt (totalDegree_pderiv_lt' hP_pos 4) (totalDegree_pderiv_lt' hP_pos 5))
        · exact ((totalDegree_mul _ _).trans (by simp [totalDegree_C])).trans_lt (totalDegree_pderiv_lt' hP_pos 7)
      have hle : P.totalDegree ≤ (P * U).totalDegree := by
        rw [totalDegree_mul_eq_add_of_field hirr.ne_zero hU0]; omega
      rw [hU] at hlt; omega
  -- Step 2: Specialize `X 0, X 1, X 2, X 3 ↦ 0` and `X 7 ↦ X 0, X 6 ↦ X 1, X 5 ↦ X 2, X 4 ↦ X 3`!
  let φ : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval (![0, 0, 0, 0, X 3, X 2, X 1, X 0])
  have hφ_pderiv : ∀ k : Fin 4, φ (pderiv (antiPair k).2 P) = pderiv k Q := by
    intro k
    rw [hP, eval4Hom, map_sum, map_sum]
    have hprod_X : ∀ T : Finset (Fin 4),
        (∏ j ∈ T, (X j : MvPolynomial (Fin 4) K)) = monomial (∑ j ∈ T, Finsupp.single j 1) 1 := by
      intro T; induction T using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
    have hQ_sum : Q = ∑ S : Finset (Fin 4),
        C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) * ∏ j ∈ S, (X j : MvPolynomial (Fin 4) K) := by
      ext m; rw [coeff_sum]
      simp_rw [hprod_X, C_mul_monomial, mul_one, coeff_monomial]
      by_cases hm : m ∈ Q.support
      · have hle : ∀ j, m j ≤ 1 := fun j ↦
          (degreeOf_eq_sup j Q ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e j) hm).trans (hQ j)
        let S0 := Finset.univ.filter (fun j : Fin 4 ↦ m j = 1)
        have hS0 : ∑ j ∈ S0, Finsupp.single j 1 = m := by
          ext j; simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
            Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0]
          have := hle j; by_cases h1 : m j = 1 <;> simp [h1] <;> omega
        rw [Finset.sum_eq_single S0]
        · rw [if_pos hS0, hS0]
        · intro S _ hne; rw [if_neg]
          intro heq; apply hne; ext j
          have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
            Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0] at hv ⊢
          have := hle j; by_cases hj : j ∈ S <;> simp [hj] at hv ⊢ <;> omega
        · intro h; exact absurd (mem_univ S0) h
      · rw [notMem_support_iff.mp hm]
        refine (Finset.sum_eq_zero fun S _ ↦ ?_).symm
        split_ifs with heq
        · rw [heq, notMem_support_iff.mp hm]
        · rfl
    conv_rhs => rw [hQ_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one, Derivation.leibniz, smul_eq_mul, pderiv_C,
      mul_zero, add_zero, map_mul]
    rw [show φ (C (Q.coeff (∑ j ∈ S, Finsupp.single j 1))) = C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) by
      simp [φ]]
    congr 1
    -- Differentiate the product `∏ j ∈ S, (C (c j) * X (antiPair j).1 + X (antiPair j).2)` at `(antiPair k).2`!
    have hpd_prod : ∀ (T : Finset (Fin 4)),
        pderiv (antiPair k).2 (∏ j ∈ T, (C (c j) * X (antiPair j).1 + X (antiPair j).2)) =
          if k ∈ T then ∏ j ∈ T.erase k, (C (c j) * X (antiPair j).1 + X (antiPair j).2) else 0 := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
        have hda : pderiv (antiPair k).2 (C (c a) * X (antiPair a).1 + X (antiPair a).2) =
            if a = k then 1 else 0 := by
          have hne1 : (antiPair a).1 ≠ (antiPair k).2 := by
            fin_cases k <;> fin_cases a <;> decide
          have hiff : (antiPair a).2 = (antiPair k).2 ↔ a = k := by
            fin_cases k <;> fin_cases a <;> decide
          simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
            mul_zero, add_zero]
          rw [if_neg hne1, mul_zero, zero_add]
          by_cases hak : a = k
          · rw [if_pos hak, if_pos (hiff.mpr hak)]
          · rw [if_neg hak, if_neg (mt hiff.mp hak)]
        rw [hda]
        by_cases hak : a = k
        · subst hak
          rw [if_pos rfl, if_neg ha, if_pos (Finset.mem_insert_self a s),
            Finset.erase_insert ha]; ring
        · rw [if_neg hak, mul_zero, add_zero]
          by_cases hks : k ∈ s
          · rw [if_pos hks, if_pos (Finset.mem_insert_of_mem hks), Finset.erase_insert_of_ne hak,
              Finset.prod_insert (by simp [ha, hak])]
          · rw [if_neg hks, if_neg (by simp [hak, hks, Ne.symm hak]), mul_zero]
    have hpd_X : ∀ (T : Finset (Fin 4)),
        pderiv k (∏ j ∈ T, (X j : MvPolynomial (Fin 4) K)) =
          if k ∈ T then ∏ j ∈ T.erase k, (X j : MvPolynomial (Fin 4) K) else 0 := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, pderiv_X, Pi.single_apply]
        by_cases hak : a = k
        · subst hak; rw [if_pos rfl, if_neg ha, if_pos (Finset.mem_insert_self a s),
            Finset.erase_insert ha]; ring
        · rw [if_neg hak, mul_zero, add_zero]
          by_cases hks : k ∈ s
          · rw [if_pos hks, if_pos (Finset.mem_insert_of_mem hks), Finset.erase_insert_of_ne hak,
              Finset.prod_insert (by simp [ha, hak])]
          · rw [if_neg hks, if_neg (by simp [hak, hks, Ne.symm hak]), mul_zero]
    rw [hpd_prod S, hpd_X S]
    split_ifs with hkS
    · rw [map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      fin_cases j <;> simp [φ, antiPair]
    · simp
  have hQ_pde : pderiv 3 Q + pderiv 2 Q + pderiv 1 Q - C c0 * pderiv 0 Q = 0 := by
    have h := congrArg φ hzero
    simp only [map_sub, map_add, map_mul, aeval_C, map_zero] at h
    have h3 : φ (pderiv 4 P) = pderiv 3 Q := hφ_pderiv 3
    have h2' : φ (pderiv 5 P) = pderiv 2 Q := hφ_pderiv 2
    have h1' : φ (pderiv 6 P) = pderiv 1 Q := hφ_pderiv 1
    have h0' : φ (pderiv 7 P) = pderiv 0 Q := hφ_pderiv 0
    rw [h3, h2', h1', h0'] at h
    simpa [φ] using h
  -- Step 3: Kill all 5 monomials of `Q` of degree ≥ 3!
  have hQ_zero_of_gt1 : ∀ m : Fin 4 →₀ ℕ, (∃ j, 1 < m j) → Q.coeff m = 0 := by
    intro m ⟨j, hj⟩; by_contra hnz
    have := (degreeOf_eq_sup j Q ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e j)
      (mem_support_iff.mpr hnz)).trans (hQ j)
    omega
  have hpd_coeff : ∀ (j : Fin 4) (m : Fin 4 →₀ ℕ),
      (pderiv j Q).coeff m = if m j = 0 then Q.coeff (m + Finsupp.single j 1) else 0 := by
    intro j m; rw [coeff_pderiv]
    by_cases h0 : m j = 0
    · rw [if_pos h0, h0]; simp
    · rw [if_neg h0, hQ_zero_of_gt1 _ ⟨j, by simp; omega⟩, zero_mul]
  let e (a b c d : ℕ) : Fin 4 →₀ ℕ :=
    Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d
  have hcoeff_pde : ∀ m : Fin 4 →₀ ℕ,
      (if m 3 = 0 then Q.coeff (m + Finsupp.single 3 1) else 0) +
      (if m 2 = 0 then Q.coeff (m + Finsupp.single 2 1) else 0) +
      (if m 1 = 0 then Q.coeff (m + Finsupp.single 1 1) else 0) -
      c0 * (if m 0 = 0 then Q.coeff (m + Finsupp.single 0 1) else 0) = 0 := fun m ↦ by
    have h := congrArg (fun F : MvPolynomial (Fin 4) K ↦ F.coeff m) hQ_pde
    simp only [coeff_sub, MvPolynomial.coeff_add, coeff_C_mul, MvPolynomial.coeff_zero, hpd_coeff] at h
    exact h
  have h1111 : Q.coeff (e 1 1 1 1) = 0 := by
    have h := hcoeff_pde (e 1 0 1 1)
    have hadd : e 1 0 1 1 + Finsupp.single 1 1 = e 1 1 1 1 := by ext j; fin_cases j <;> simp [e]
    simp only [e, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, Nat.one_ne_zero] at h
    rw [← hadd]; linear_combination h
  have h1101_1011 : Q.coeff (e 1 1 0 1) + Q.coeff (e 1 0 1 1) = 0 := by
    have h := hcoeff_pde (e 1 0 0 1)
    have ha : e 1 0 0 1 + Finsupp.single 2 1 = e 1 0 1 1 := by ext j; fin_cases j <;> simp [e]
    have hb : e 1 0 0 1 + Finsupp.single 1 1 = e 1 1 0 1 := by ext j; fin_cases j <;> simp [e]
    simp only [e, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, Nat.one_ne_zero] at h
    rw [← ha, ← hb]; linear_combination h
  have h1110_1011 : Q.coeff (e 1 1 1 0) + Q.coeff (e 1 0 1 1) = 0 := by
    have h := hcoeff_pde (e 1 0 1 0)
    have ha : e 1 0 1 0 + Finsupp.single 3 1 = e 1 0 1 1 := by ext j; fin_cases j <;> simp [e]
    have hb : e 1 0 1 0 + Finsupp.single 1 1 = e 1 1 1 0 := by ext j; fin_cases j <;> simp [e]
    simp only [e, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, Nat.one_ne_zero] at h
    rw [← ha, ← hb]; linear_combination h
  have h1110_1101 : Q.coeff (e 1 1 1 0) + Q.coeff (e 1 1 0 1) = 0 := by
    have h := hcoeff_pde (e 1 1 0 0)
    have ha : e 1 1 0 0 + Finsupp.single 3 1 = e 1 1 0 1 := by ext j; fin_cases j <;> simp [e]
    have hb : e 1 1 0 0 + Finsupp.single 2 1 = e 1 1 1 0 := by ext j; fin_cases j <;> simp [e]
    simp only [e, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, Nat.one_ne_zero] at h
    rw [← ha, ← hb]; linear_combination h
  have h1011 : Q.coeff (e 1 0 1 1) = 0 := by
    have h2q : 2 * Q.coeff (e 1 0 1 1) = 0 := by
      linear_combination h1101_1011 + h1110_1011 - h1110_1101
    exact (mul_eq_zero.mp h2q).resolve_left h2
  have h1101 : Q.coeff (e 1 1 0 1) = 0 := by linear_combination h1101_1011 - h1011
  have h1110 : Q.coeff (e 1 1 1 0) = 0 := by linear_combination h1110_1011 - h1011
  have h0111 : Q.coeff (e 0 1 1 1) = 0 := by
    have h := hcoeff_pde (e 0 0 1 1)
    have ha : e 0 0 1 1 + Finsupp.single 1 1 = e 0 1 1 1 := by ext j; fin_cases j <;> simp [e]
    have hb : e 0 0 1 1 + Finsupp.single 0 1 = e 1 0 1 1 := by ext j; fin_cases j <;> simp [e]
    have h3 : (e 0 0 1 1) 3 = 1 := by simp [e]
    have h2' : (e 0 0 1 1) 2 = 1 := by simp [e]
    have h1' : (e 0 0 1 1) 1 = 0 := by simp [e]
    have h0' : (e 0 0 1 1) 0 = 0 := by simp [e]
    rw [h3, h2', h1', h0', ha, hb, h1011] at h
    simp only [Nat.one_ne_zero, ↓reduceIte, zero_add, mul_zero, sub_zero] at h
    exact h
  -- Step 4: Every `S : Finset (Fin 4)` with `S.card ≥ 3` has `Q.coeff (∑ j ∈ S, single j 1) = 0`, so `P.totalDegree ≤ 2`!
  have hP_deg2 : P.totalDegree ≤ 2 := by
    rw [hP, eval4Hom]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    simp only [Finset.prod_const_one, mul_one]
    by_cases hS2 : S.card ≤ 2
    · refine ((totalDegree_mul (C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)))
        (∏ j ∈ S, (C (c j) * X (antiPair j).1 + X (antiPair j).2))).trans ?_).trans
        ((totalDegree_finsetProd S (fun j ↦ (C (c j) * X (antiPair j).1 + X (antiPair j).2 : MvPolynomial (Fin 8) K))).trans ?_)
      · rw [totalDegree_C, zero_add]
      · have hlin : ∀ j ∈ S, (C (c j) * X (antiPair j).1 + X (antiPair j).2 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
          intro j _
          have h1 : (C (c j) * X (antiPair j).1 : MvPolynomial (Fin 8) K).totalDegree ≤ 1 :=
            (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X])
          exact (totalDegree_add _ _).trans (max_le h1 (by rw [totalDegree_X]))
        calc ∑ j ∈ S, (C (c j) * X (antiPair j).1 + X (antiPair j).2 : MvPolynomial (Fin 8) K).totalDegree
            ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum hlin
          _ = S.card := by simp
          _ ≤ 2 := hS2
    · have hc0 : Q.coeff (∑ j ∈ S, Finsupp.single j 1) = 0 := by
        have hsum_eq : ∑ j ∈ S, Finsupp.single j 1 =
            e (if (0 : Fin 4) ∈ S then 1 else 0) (if (1 : Fin 4) ∈ S then 1 else 0)
              (if (2 : Fin 4) ∈ S then 1 else 0) (if (3 : Fin 4) ∈ S then 1 else 0) := by
          ext j; fin_cases j <;> simp [e, Finsupp.finsetSum_apply, Finsupp.single_apply]
        rw [hsum_eq]
        have hcard : S.card = (if (0 : Fin 4) ∈ S then 1 else 0) + (if (1 : Fin 4) ∈ S then 1 else 0) +
            (if (2 : Fin 4) ∈ S then 1 else 0) + (if (3 : Fin 4) ∈ S then 1 else 0) := by
          have : S.card = ∑ j : Fin 4, if j ∈ S then 1 else 0 := by simp
          rw [this, Fin.sum_univ_four]
        by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
          by_cases h2' : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
          simp only [h0, h1, h2', h3, ↓reduceIte] at hcard ⊢
        all_goals first | omega | exact h1111 | exact h1110 | exact h1101 | exact h1011 | exact h0111
      rw [hc0, map_zero, zero_mul, totalDegree_zero]; exact Nat.zero_le 2
  exact irrClass_of_totalDegree_le_two h2 hirr hMA hP_deg2 hvars hGA

/-! ## §2. Case H (Hyperbolic): Extra 4-Cube Lie Symmetries `W₁`, `W₄` & Weight Rigidity -/

/-- Sign scalar `+1` for `true`, `-1` for `false`. -/
def sSign (b : Bool) : K := if b then 1 else -1

/-- Squarefree exponent on `Fin 8` associated to sign pattern `s` and subset `T : Finset (Fin 4)`
in `eval4Hom Q (antiCanHA s) (antiCanHB s)`. -/
def antiHypExp (s : Fin 4 → Bool) (T : Finset (Fin 4)) : Fin 8 →₀ ℕ :=
  ∑ k : Fin 4,
    if k ∈ T then
      if s k then Finsupp.single (antiPair k).1 1 + Finsupp.single (antiPair k).2 1
      else Finsupp.single (antiPair k).1 1
    else
      if s k then 0
      else Finsupp.single (antiPair k).2 1

theorem antiHypExp_apply (s : Fin 4 → Bool) (T : Finset (Fin 4)) (v : Fin 8) :
    antiHypExp s T v =
      match v with
      | 0 => if (0 : Fin 4) ∈ T then 1 else 0
      | 1 => if (1 : Fin 4) ∈ T then 1 else 0
      | 2 => if (2 : Fin 4) ∈ T then 1 else 0
      | 3 => if (3 : Fin 4) ∈ T then 1 else 0
      | 4 => if (3 : Fin 4) ∈ T then (if s 3 then 1 else 0) else (if s 3 then 0 else 1)
      | 5 => if (2 : Fin 4) ∈ T then (if s 2 then 1 else 0) else (if s 2 then 0 else 1)
      | 6 => if (1 : Fin 4) ∈ T then (if s 1 then 1 else 0) else (if s 1 then 0 else 1)
      | 7 => if (0 : Fin 4) ∈ T then (if s 0 then 1 else 0) else (if s 0 then 0 else 1) := by
  have hterm : ∀ (k : Fin 4) (u : Fin 8),
      (if k ∈ T then
        if s k then Finsupp.single (antiPair k).1 1 + Finsupp.single (antiPair k).2 1
        else Finsupp.single (antiPair k).1 1
      else
        if s k then (0 : Fin 8 →₀ ℕ) else Finsupp.single (antiPair k).2 1) u =
      if u = (antiPair k).1 then (if k ∈ T then 1 else 0)
      else if u = (antiPair k).2 then (if k ∈ T then (if s k then 1 else 0) else (if s k then 0 else 1))
      else 0 := fun k u ↦ by
    have hne : (antiPair k).1 ≠ (antiPair k).2 := antiPair_ne k
    by_cases hk : k ∈ T <;> cases hs : s k <;> by_cases h1 : u = (antiPair k).1 <;>
      by_cases h2 : u = (antiPair k).2 <;> simp_all [Finsupp.single_apply]
  rw [antiHypExp, Finsupp.finsetSum_apply, Fin.sum_univ_four]
  simp_rw [hterm]
  fin_cases v <;> simp [antiPair]

theorem antiHypExp_injective (s : Fin 4 → Bool) : Function.Injective (antiHypExp s) := by
  intro T1 T2 heq
  ext k
  have hv := congrArg (fun f : Fin 8 →₀ ℕ ↦ f (antiPair k).1) heq
  fin_cases k
  · simp only [antiPair, antiHypExp_apply] at hv
    by_cases h1 : (0 : Fin 4) ∈ T1 <;> by_cases h2 : (0 : Fin 4) ∈ T2 <;> simp [h1, h2] at hv ⊢
  · simp only [antiPair, antiHypExp_apply] at hv
    by_cases h1 : (1 : Fin 4) ∈ T1 <;> by_cases h2 : (1 : Fin 4) ∈ T2 <;> simp [h1, h2] at hv ⊢
  · simp only [antiPair, antiHypExp_apply] at hv
    by_cases h1 : (2 : Fin 4) ∈ T1 <;> by_cases h2 : (2 : Fin 4) ∈ T2 <;> simp [h1, h2] at hv ⊢
  · simp only [antiPair, antiHypExp_apply] at hv
    by_cases h1 : (3 : Fin 4) ∈ T1 <;> by_cases h2 : (3 : Fin 4) ∈ T2 <;> simp [h1, h2] at hv ⊢

/-- Explicit monomial expansion of `eval4Hom Q (antiCanHA s) (antiCanHB s)`. -/
theorem eval4Hom_antiCanH_eq_sum (s : Fin 4 → Bool) (Q : MvPolynomial (Fin 4) K) :
    eval4Hom Q (antiCanHA s) (antiCanHB s) =
      ∑ T : Finset (Fin 4),
        monomial (antiHypExp s T) (Q.coeff (∑ k ∈ T, Finsupp.single k 1)) := by
  rw [eval4Hom]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hprod : (∏ k ∈ T, antiCanHA (K := K) s k) * (∏ k ∈ Tᶜ, antiCanHB (K := K) s k) =
      monomial (antiHypExp s T) (1 : K) := by
    have hpair : (∏ k ∈ T, antiCanHA (K := K) s k) * (∏ k ∈ Tᶜ, antiCanHB (K := K) s k) =
        ∏ k : Fin 4, (if k ∈ T then antiCanHA (K := K) s k else antiCanHB (K := K) s k) := by
      rw [← Finset.prod_mul_prod_compl T (fun k ↦ if k ∈ T then antiCanHA (K := K) s k else antiCanHB (K := K) s k)]
      congr 1
      · exact Finset.prod_congr rfl fun k hk ↦ by simp [hk]
      · exact Finset.prod_congr rfl fun k hk ↦ by simp [Finset.mem_compl.mp hk]
    rw [hpair]
    have hfac : ∀ k : Fin 4, (if k ∈ T then antiCanHA (K := K) s k else antiCanHB (K := K) s k) =
        monomial (if k ∈ T then
          if s k then Finsupp.single (antiPair k).1 1 + Finsupp.single (antiPair k).2 1
          else Finsupp.single (antiPair k).1 1
        else
          if s k then 0 else Finsupp.single (antiPair k).2 1) (1 : K) := fun k ↦ by
      by_cases hk : k ∈ T <;> cases hs : s k <;>
        simp [hk, hs, antiCanHA, antiCanHB, X, monomial_mul_monomial, monomial_zero']
    simp_rw [hfac]
    have hprod_mon : ∀ (U : Finset (Fin 4)) (f : Fin 4 → Fin 8 →₀ ℕ),
        ∏ k ∈ U, monomial (f k) (1 : K) = monomial (∑ k ∈ U, f k) 1 := by
      intro U f; induction U using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert a u ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
    rw [hprod_mon]
    rfl
  rw [mul_assoc, hprod, C_mul_monomial, mul_one]

/-- Coefficient formula for `P = eval4Hom Q (antiCanHA s) (antiCanHB s)`. -/
theorem coeff_eval4Hom_antiCanH (s : Fin 4 → Bool) (Q : MvPolynomial (Fin 4) K)
    (T : Finset (Fin 4)) :
    (eval4Hom Q (antiCanHA s) (antiCanHB s)).coeff (antiHypExp s T) =
      Q.coeff (∑ k ∈ T, Finsupp.single k 1) := by
  rw [eval4Hom_antiCanH_eq_sum, coeff_sum]
  rw [Finset.sum_eq_single T]
  · simp
  · intro T' _ hne; rw [coeff_monomial, if_neg (fun h ↦ hne (antiHypExp_injective s h))]
  · intro h; exact absurd (mem_univ T) h

/-- Support of `eval4Hom Q (antiCanHA s) (antiCanHB s)` is the image under `antiHypExp s`. -/
theorem mem_support_eval4Hom_antiCanH (s : Fin 4 → Bool) (Q : MvPolynomial (Fin 4) K)
    {m : Fin 8 →₀ ℕ} (hm : m ∈ (eval4Hom Q (antiCanHA s) (antiCanHB s)).support) :
    ∃ T : Finset (Fin 4), m = antiHypExp s T ∧ Q.coeff (∑ k ∈ T, Finsupp.single k 1) ≠ 0 := by
  have hnz := mem_support_iff.mp hm
  rw [eval4Hom_antiCanH_eq_sum, coeff_sum] at hnz
  obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [coeff_monomial] at hT
  split_ifs at hT with heq
  · exact ⟨T, heq.symm, hT⟩
  · exact absurd rfl hT

/-- Exact Euler pair identities `U_k` on `P = eval4Hom Q (antiCanHA s) (antiCanHB s)`:
* if `s k = true`: `(X_{i_k} ∂_{i_k} - X_{j_k} ∂_{j_k}) P = 0`
* if `s k = false`: `(X_{i_k} ∂_{i_k} + X_{j_k} ∂_{j_k}) P = P`
Hence `P ∣ (X_{i_k} ∂_{i_k} P - C (sSign (s k)) * X_{j_k} ∂_{j_k} P)`. -/
theorem anti_hyp_Uk_dvd (s : Fin 4 → Bool) (Q : MvPolynomial (Fin 4) K) (k : Fin 4) :
    let P := eval4Hom Q (antiCanHA s) (antiCanHB s)
    P ∣ (X (antiPair k).1 * pderiv (antiPair k).1 P -
      C (sSign (s k)) * X (antiPair k).2 * pderiv (antiPair k).2 P) := by
  intro P
  have hcoeff_euler : ∀ (v : Fin 8) (F : MvPolynomial (Fin 8) K) (m : Fin 8 →₀ ℕ),
      (X v * pderiv v F).coeff m = (m v : K) * F.coeff m := fun v F m ↦ by
    rw [mul_comm, coeff_mul_X']
    by_cases hv : v ∈ m.support
    · have hmv0 : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hle : Finsupp.single v 1 ≤ m := fun u ↦ by
        by_cases huv : u = v
        · subst huv; simp; omega
        · simp [Ne.symm huv]
      rw [if_pos hv, coeff_pderiv]
      have hadd : m - Finsupp.single v 1 + Finsupp.single v 1 = m := tsub_add_cancel_of_le hle
      have hmv : ((m - Finsupp.single v 1 : Fin 8 →₀ ℕ) v) + 1 = m v := by simp; omega
      have hmvK : (((m - Finsupp.single v 1 : Fin 8 →₀ ℕ) v : K) + 1) = (m v : K) := by
        rw [← Nat.cast_one (R := K), ← Nat.cast_add, hmv]
      rw [hadd, hmvK, mul_comm]
    · have hmv0 : m v = 0 := Finsupp.notMem_support_iff.mp hv
      rw [if_neg hv, hmv0, Nat.cast_zero, zero_mul]
  refine ⟨if s k then 0 else 1, ?_⟩
  ext m
  simp only [coeff_sub, coeff_C_mul, mul_assoc, hcoeff_euler, sSign]
  by_cases hm : m ∈ P.support
  · obtain ⟨T, rfl, -⟩ := mem_support_eval4Hom_antiCanH s Q hm
    have hrel : ((antiHypExp s T (antiPair k).1 : K) -
        (if s k then (1 : K) else -1) * (antiHypExp s T (antiPair k).2 : K)) =
        if s k then 0 else 1 := by
      fin_cases k
      · simp only [antiPair, antiHypExp_apply]
        cases h0 : s 0 <;> by_cases h : (0 : Fin 4) ∈ T <;> simp [h, h0] <;> ring
      · simp only [antiPair, antiHypExp_apply]
        cases h1 : s 1 <;> by_cases h : (1 : Fin 4) ∈ T <;> simp [h, h1] <;> ring
      · simp only [antiPair, antiHypExp_apply]
        cases h2 : s 2 <;> by_cases h : (2 : Fin 4) ∈ T <;> simp [h, h2] <;> ring
      · simp only [antiPair, antiHypExp_apply]
        cases h3 : s 3 <;> by_cases h : (3 : Fin 4) ∈ T <;> simp [h, h3] <;> ring
    have hmul : (antiHypExp s T (antiPair k).1 : K) * P.coeff (antiHypExp s T) -
        (if s k then (1 : K) else -1) * ((antiHypExp s T (antiPair k).2 : K) * P.coeff (antiHypExp s T)) =
        ((antiHypExp s T (antiPair k).1 : K) -
          (if s k then (1 : K) else -1) * (antiHypExp s T (antiPair k).2 : K)) * P.coeff (antiHypExp s T) := by ring
    rw [hmul, hrel]
    cases s k <;> simp
  · have h0 : P.coeff m = 0 := notMem_support_iff.mp hm
    cases s k <;> simp [h0]

set_option maxHeartbeats 1200000 in
/-- **Extra 4-cube Lie symmetries `W₁` and `W₄` (`anti_hyp_W1_W4`)**:
From `V₀` and `U₀, U₁, U₃`, the 4-cube derivations
* `D₁ = x₁ ∂₁ - s₁ (x₈ ∂₈ + x₉ ∂₉ + x₁₀ ∂₁₀)` (evaluated on `C₀..C₅`) gives
  `P ∣ (-C s₁ * X 2 * ∂₂ P - C s₁ * X 3 * ∂₃ P + C (s₁ * c₀) * X 6 * ∂₆ P - C s₀ * X 7 * ∂₇ P)`;
* `D₄ = x₄ ∂₄ - s₃ (x₅ ∂₅ + x₆ ∂₆ + x₈ ∂₈)` (evaluated on `C₀..C₃, C₇, C₄`) gives
  `P ∣ (-C s₃ * X 1 * ∂₁ P - C s₃ * X 2 * ∂₂ P + C (s₃ * c₀) * X 4 * ∂₄ P - C s₀ * X 7 * ∂₇ P)`. -/
theorem anti_hyp_W1_W4 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    {s : Fin 4 → Bool} {c0 : K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    (hP : P = eval4Hom Q (antiCanHA s) (antiCanHB s))
    (hV0 : P ∣ (X 4 * pderiv 4 P + X 5 * pderiv 5 P + X 6 * pderiv 6 P - C c0 * X 7 * pderiv 7 P)) :
    let s0 : K := sSign (s 0); let s1 : K := sSign (s 1); let s3 : K := sSign (s 3)
    P ∣ (-C s1 * X 2 * pderiv 2 P - C s1 * X 3 * pderiv 3 P +
          C (s1 * c0) * X 6 * pderiv 6 P - C s0 * X 7 * pderiv 7 P) ∧
    P ∣ (-C s3 * X 1 * pderiv 1 P - C s3 * X 2 * pderiv 2 P +
          C (s3 * c0) * X 4 * pderiv 4 P - C s0 * X 7 * pderiv 7 P) := by
  intro s0 s1 s3
  have hU0 : P ∣ (X 0 * pderiv 0 P - C s0 * X 7 * pderiv 7 P) := by
    rw [hP]; exact anti_hyp_Uk_dvd s Q 0
  have hU1 : P ∣ (X 1 * pderiv 1 P - C s1 * X 6 * pderiv 6 P) := by
    rw [hP]; exact anti_hyp_Uk_dvd s Q 1
  have hU3 : P ∣ (X 3 * pderiv 3 P - C s3 * X 4 * pderiv 4 P) := by
    rw [hP]; exact anti_hyp_Uk_dvd s Q 3
  -- Helper: any linear combination of `x_u ∂_u` is a derivation on `RatF (Fin 11) K`!
  let linD (w : Fin 11 → K) (f : RatF (Fin 11) K) : RatF (Fin 11) K :=
    ∑ u : Fin 11, algebraMap K _ (w u) * toRat (X u : MvPolynomial (Fin 11) K) * pderivFrac u f
  have hlinD_aeval : ∀ (w : Fin 11 → K) (g : Fin 8 → RatF (Fin 11) K) (F : MvPolynomial (Fin 8) K),
      linD w (aeval g F) = ∑ v : Fin 8, aeval g (pderiv v F) * linD w (g v) := by
    intro w g F
    simp only [linD, pderivFrac_aeval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  have hlinD_zero : ∀ w : Fin 11 → K, linD w 0 = 0 := fun w ↦ by
    simp [linD, pderivFrac_zero]
  have hlinD_X : ∀ (w : Fin 11 → K) (u : Fin 11),
      linD w (toRat (X u : MvPolynomial (Fin 11) K)) =
        algebraMap K _ (w u) * toRat (X u : MvPolynomial (Fin 11) K) := fun w u ↦ by
    simp only [linD, pderivFrac_X]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ u) h
  have hrel_on : ∀ (c : Fin 8) (F : MvPolynomial (Fin 8) K), P ∣ F → aeval (cubeRestrict P c) F = 0 := by
    intro c F ⟨U, hU⟩
    rw [hU, map_mul, aeval_cubeRestrict_eq_zero hMA hGA c, zero_mul]
  constructor
  · -- **Part 1: `D₁ = x₁ ∂₁ - s₁ (x₈ ∂₈ + x₉ ∂₉ + x₁₀ ∂₁₀)`**!
    let w1 : Fin 11 → K := ![0, 1, 0, 0, 0, 0, 0, 0, -s1, -s1, -s1]
    have hD1_low012 : ∀ ℓ : Fin 3, linD w1 (solCoord P ⟨11 + ℓ.val, by omega⟩) = 0 := by
      intro ℓ
      have hch := congrArg (linD w1) (aeval_cubeRestrict_eq_zero hMA hGA ⟨ℓ.val, by omega⟩)
      rw [hlinD_aeval, hlinD_zero] at hch
      have hc7 : cubeRestrict P ⟨ℓ.val, by omega⟩ 7 = solCoord P ⟨11 + ℓ.val, by omega⟩ := by
        fin_cases ℓ <;> rfl
      have hraw : ∀ s0 : Fin 8, s0 ≠ 7 →
          linD w1 (cubeRestrict P ⟨ℓ.val, by omega⟩ s0) =
            if s0 = 1 then cubeRestrict P ⟨ℓ.val, by omega⟩ 1
            else if s0 = 6 then -algebraMap K _ s1 * cubeRestrict P ⟨ℓ.val, by omega⟩ 6
            else 0 := fun s0 hs7 ↦ by
        have hcr : ∀ t : Fin 8, t ≠ 7 →
            cubeRestrict P ⟨ℓ.val, by omega⟩ t = toRat (X (faceMap ⟨ℓ.val, by omega⟩ t) : MvPolynomial (Fin 11) K) :=
          fun t ht ↦ cubeRestrict_lower_ne_seven P ⟨ℓ.val, by omega⟩ ht
        rw [hcr s0 hs7, hlinD_X, hcr 1 (by decide), hcr 6 (by decide)]
        fin_cases ℓ <;> fin_cases s0 <;>
          first | exact absurd rfl hs7 | simp [w1, faceMap]
      rw [Fin.sum_univ_eight] at hch
      simp only [hraw 0 (by decide), hraw 1 (by decide), hraw 2 (by decide), hraw 3 (by decide),
        hraw 4 (by decide), hraw 5 (by decide), hraw 6 (by decide), hc7,
        Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add] at hch
      have hU1_ev := hrel_on ⟨ℓ.val, by omega⟩ _ hU1
      simp only [map_sub, map_mul, aeval_C, aeval_X] at hU1_ev
      have hmul : aeval (cubeRestrict P ⟨ℓ.val, by omega⟩) (pderiv 7 P) *
          linD w1 (solCoord P ⟨11 + ℓ.val, by omega⟩) = 0 := by
        linear_combination hch - hU1_ev
      exact (mul_eq_zero.mp hmul).resolve_left (gradP_ne_zero hirr hMA hvars hGA ⟨ℓ.val, by omega⟩ 7)
    have hD1_14 : linD w1 (solCoord P 14) = algebraMap K _ (s1 * c0) * solCoord P 14 := by
      have hch := congrArg (linD w1) (aeval_cubeRestrict_eq_zero hMA hGA 3)
      rw [hlinD_aeval, hlinD_zero] at hch
      have hc7 : cubeRestrict P 3 7 = solCoord P 14 := rfl
      have hraw : ∀ s0 : Fin 8, s0 ≠ 7 →
          linD w1 (cubeRestrict P 3 s0) =
            if s0 = 4 ∨ s0 = 5 ∨ s0 = 6 then -algebraMap K _ s1 * cubeRestrict P 3 s0 else 0 := fun s0 hs7 ↦ by
        have hcr : cubeRestrict P 3 s0 = toRat (X (faceMap 3 s0) : MvPolynomial (Fin 11) K) :=
          cubeRestrict_lower_ne_seven P 3 hs7
        rw [hcr, hlinD_X]
        fin_cases s0 <;> first | exact absurd rfl hs7 | simp [w1, faceMap]
      rw [Fin.sum_univ_eight] at hch
      simp only [hraw 0 (by decide), hraw 1 (by decide), hraw 2 (by decide), hraw 3 (by decide),
        hraw 4 (by decide), hraw 5 (by decide), hraw 6 (by decide), hc7,
        Fin.reduceEq, true_or, or_true, or_self, ↓reduceIte, mul_zero, zero_add] at hch
      have hV0_ev := hrel_on 3 _ hV0
      simp only [map_sub, map_add, map_mul, aeval_C, aeval_X, hc7] at hV0_ev
      have hmul : aeval (cubeRestrict P 3) (pderiv 7 P) *
          (linD w1 (solCoord P 14) - algebraMap K _ (s1 * c0) * solCoord P 14) = 0 := by
        rw [map_mul]; linear_combination hch + algebraMap K _ s1 * hV0_ev
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (gradP_ne_zero hirr hMA hvars hGA 3 7))
    have hD1_11 : linD w1 (solCoord P 11) = 0 := hD1_low012 0
    have hD1_12 : linD w1 (solCoord P 12) = 0 := hD1_low012 1
    have hD1_13 : linD w1 (solCoord P 13) = 0 := hD1_low012 2
    have hD1_15 : linD w1 (solCoord P 15) = -algebraMap K _ s0 * solCoord P 15 := by
      have hch := congrArg (linD w1) (aeval_cubeRestrict_eq_zero hMA hGA 4)
      rw [hlinD_aeval, hlinD_zero] at hch
      have hc0 : cubeRestrict P 4 0 = toRat (X 1 : MvPolynomial (Fin 11) K) := rfl
      have hc1 : cubeRestrict P 4 1 = toRat (X 5 : MvPolynomial (Fin 11) K) := rfl
      have hc2 : cubeRestrict P 4 2 = toRat (X 6 : MvPolynomial (Fin 11) K) := rfl
      have hc3 : cubeRestrict P 4 3 = toRat (X 7 : MvPolynomial (Fin 11) K) := rfl
      have hc4 : cubeRestrict P 4 4 = solCoord P 11 := rfl
      have hc5 : cubeRestrict P 4 5 = solCoord P 12 := rfl
      have hc6 : cubeRestrict P 4 6 = solCoord P 13 := rfl
      have hc7 : cubeRestrict P 4 7 = solCoord P 15 := rfl
      rw [Fin.sum_univ_eight] at hch
      rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
        hlinD_X, hlinD_X, hlinD_X, hlinD_X, hD1_11, hD1_12, hD1_13] at hch
      simp only [w1, Matrix.cons_val, map_zero, map_one, zero_mul, one_mul, mul_zero, add_zero] at hch
      have hU0_ev := hrel_on 4 _ hU0
      simp only [map_sub, map_mul, aeval_C, aeval_X, hc0, hc7] at hU0_ev
      have hmul : aeval (cubeRestrict P 4) (pderiv 7 P) *
          (linD w1 (solCoord P 15) + algebraMap K _ s0 * solCoord P 15) = 0 := by
        linear_combination hch - hU0_ev
      have := (mul_eq_zero.mp hmul).resolve_left (gradP_ne_zero hirr hMA hvars hGA 4 7)
      linear_combination this
    -- Evaluate `D₁` on `C5` (`cubeVertex 5 = ![2, 5, 8, 9, 11, 12, 14, 15]`)!
    have hvan : aeval (cubeRestrict P 5)
        (-C s1 * X 2 * pderiv 2 P - C s1 * X 3 * pderiv 3 P +
          C (s1 * c0) * X 6 * pderiv 6 P - C s0 * X 7 * pderiv 7 P) = 0 := by
      have hch := congrArg (linD w1) (aeval_cubeRestrict_eq_zero hMA hGA 5)
      rw [hlinD_aeval, hlinD_zero] at hch
      have hc0 : cubeRestrict P 5 0 = toRat (X 2 : MvPolynomial (Fin 11) K) := rfl
      have hc1 : cubeRestrict P 5 1 = toRat (X 5 : MvPolynomial (Fin 11) K) := rfl
      have hc2 : cubeRestrict P 5 2 = toRat (X 8 : MvPolynomial (Fin 11) K) := rfl
      have hc3 : cubeRestrict P 5 3 = toRat (X 9 : MvPolynomial (Fin 11) K) := rfl
      have hc4 : cubeRestrict P 5 4 = solCoord P 11 := rfl
      have hc5 : cubeRestrict P 5 5 = solCoord P 12 := rfl
      have hc6 : cubeRestrict P 5 6 = solCoord P 14 := rfl
      have hc7 : cubeRestrict P 5 7 = solCoord P 15 := rfl
      rw [Fin.sum_univ_eight] at hch
      rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
        hlinD_X, hlinD_X, hlinD_X, hlinD_X, hD1_11, hD1_12, hD1_14, hD1_15] at hch
      have hw2 : w1 2 = 0 := rfl; have hw5 : w1 5 = 0 := rfl
      have hw8 : w1 8 = -s1 := rfl; have hw9 : w1 9 = -s1 := rfl
      rw [hw2, hw5, hw8, hw9] at hch
      simp only [map_zero, map_neg, map_mul, zero_mul, mul_zero, zero_add, add_zero] at hch
      simp only [map_sub, map_add, map_mul, map_neg, aeval_C, aeval_X, hc2, hc3, hc6, hc7]
      linear_combination hch
    exact dvd_of_aeval_cubeRestrict_zero_any hirr hMA hvars hGA 5 hvan
  · -- **Part 2: `D₄ = x₄ ∂₄ - s₃ (x₅ ∂₅ + x₆ ∂₆ + x₈ ∂₈)`**!
    let w4 : Fin 11 → K := ![0, 0, 0, 0, 1, -s3, -s3, 0, -s3, 0, 0]
    have hD4_11 : linD w4 (solCoord P 11) = algebraMap K _ (s3 * c0) * solCoord P 11 := by
      have hch := congrArg (linD w4) (aeval_cubeRestrict_eq_zero hMA hGA 0)
      rw [hlinD_aeval, hlinD_zero] at hch
      have hc7 : cubeRestrict P 0 7 = solCoord P 11 := rfl
      have hraw : ∀ s0 : Fin 8, s0 ≠ 7 →
          linD w4 (cubeRestrict P 0 s0) =
            if s0 = 4 ∨ s0 = 5 ∨ s0 = 6 then -algebraMap K _ s3 * cubeRestrict P 0 s0 else 0 := fun s0 hs7 ↦ by
        have hcr : cubeRestrict P 0 s0 = toRat (X (faceMap 0 s0) : MvPolynomial (Fin 11) K) :=
          cubeRestrict_lower_ne_seven P 0 hs7
        rw [hcr, hlinD_X]
        fin_cases s0 <;> first | exact absurd rfl hs7 | simp [w4, faceMap]
      rw [Fin.sum_univ_eight] at hch
      simp only [hraw 0 (by decide), hraw 1 (by decide), hraw 2 (by decide), hraw 3 (by decide),
        hraw 4 (by decide), hraw 5 (by decide), hraw 6 (by decide), hc7,
        Fin.reduceEq, true_or, or_true, or_self, ↓reduceIte, mul_zero, zero_add] at hch
      have hV0_ev := hrel_on 0 _ hV0
      simp only [map_sub, map_add, map_mul, aeval_C, aeval_X, hc7] at hV0_ev
      have hmul : aeval (cubeRestrict P 0) (pderiv 7 P) *
          (linD w4 (solCoord P 11) - algebraMap K _ (s3 * c0) * solCoord P 11) = 0 := by
        rw [map_mul]; linear_combination hch + algebraMap K _ s3 * hV0_ev
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (gradP_ne_zero hirr hMA hvars hGA 0 7))
    have hD4_low123 : ∀ ℓ : Fin 3, linD w4 (solCoord P ⟨12 + ℓ.val, by omega⟩) = 0 := by
      intro ℓ
      have hch := congrArg (linD w4) (aeval_cubeRestrict_eq_zero hMA hGA ⟨1 + ℓ.val, by omega⟩)
      rw [hlinD_aeval, hlinD_zero] at hch
      have hc7 : cubeRestrict P ⟨1 + ℓ.val, by omega⟩ 7 = solCoord P ⟨12 + ℓ.val, by omega⟩ := by
        fin_cases ℓ <;> rfl
      have hraw : ∀ s0 : Fin 8, s0 ≠ 7 →
          linD w4 (cubeRestrict P ⟨1 + ℓ.val, by omega⟩ s0) =
            if s0 = 3 then cubeRestrict P ⟨1 + ℓ.val, by omega⟩ 3
            else if s0 = 4 then -algebraMap K _ s3 * cubeRestrict P ⟨1 + ℓ.val, by omega⟩ 4
            else 0 := fun s0 hs7 ↦ by
        have hcr : ∀ t : Fin 8, t ≠ 7 →
            cubeRestrict P ⟨1 + ℓ.val, by omega⟩ t =
              toRat (X (faceMap ⟨1 + ℓ.val, by omega⟩ t) : MvPolynomial (Fin 11) K) :=
          fun t ht ↦ cubeRestrict_lower_ne_seven P ⟨1 + ℓ.val, by omega⟩ ht
        rw [hcr s0 hs7, hlinD_X, hcr 3 (by decide), hcr 4 (by decide)]
        fin_cases ℓ <;> fin_cases s0 <;>
          first | exact absurd rfl hs7 | simp [w4, faceMap]
      rw [Fin.sum_univ_eight] at hch
      simp only [hraw 0 (by decide), hraw 1 (by decide), hraw 2 (by decide), hraw 3 (by decide),
        hraw 4 (by decide), hraw 5 (by decide), hraw 6 (by decide), hc7,
        Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add] at hch
      have hU3_ev := hrel_on ⟨1 + ℓ.val, by omega⟩ _ hU3
      simp only [map_sub, map_mul, aeval_C, aeval_X] at hU3_ev
      have hmul : aeval (cubeRestrict P ⟨1 + ℓ.val, by omega⟩) (pderiv 7 P) *
          linD w4 (solCoord P ⟨12 + ℓ.val, by omega⟩) = 0 := by
        linear_combination hch - hU3_ev
      exact (mul_eq_zero.mp hmul).resolve_left (gradP_ne_zero hirr hMA hvars hGA ⟨1 + ℓ.val, by omega⟩ 7)
    have hD4_12 : linD w4 (solCoord P 12) = 0 := hD4_low123 0
    have hD4_13 : linD w4 (solCoord P 13) = 0 := hD4_low123 1
    have hD4_14 : linD w4 (solCoord P 14) = 0 := hD4_low123 2
    have hD4_15 : linD w4 (solCoord P 15) = -algebraMap K _ s0 * solCoord P 15 := by
      have hch := congrArg (linD w4) (aeval_cubeRestrict_eq_zero hMA hGA 7)
      rw [hlinD_aeval, hlinD_zero] at hch
      have hc0 : cubeRestrict P 7 0 = toRat (X 4 : MvPolynomial (Fin 11) K) := rfl
      have hc1 : cubeRestrict P 7 1 = toRat (X 7 : MvPolynomial (Fin 11) K) := rfl
      have hc2 : cubeRestrict P 7 2 = toRat (X 9 : MvPolynomial (Fin 11) K) := rfl
      have hc3 : cubeRestrict P 7 3 = toRat (X 10 : MvPolynomial (Fin 11) K) := rfl
      have hc4 : cubeRestrict P 7 4 = solCoord P 12 := rfl
      have hc5 : cubeRestrict P 7 5 = solCoord P 13 := rfl
      have hc6 : cubeRestrict P 7 6 = solCoord P 14 := rfl
      have hc7 : cubeRestrict P 7 7 = solCoord P 15 := rfl
      rw [Fin.sum_univ_eight] at hch
      rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
        hlinD_X, hlinD_X, hlinD_X, hlinD_X, hD4_12, hD4_13, hD4_14] at hch
      simp only [w4, Matrix.cons_val, map_zero, map_one, zero_mul, one_mul, mul_zero, add_zero] at hch
      have hU0_ev := hrel_on 7 _ hU0
      simp only [map_sub, map_mul, aeval_C, aeval_X, hc0, hc7] at hU0_ev
      have hmul : aeval (cubeRestrict P 7) (pderiv 7 P) *
          (linD w4 (solCoord P 15) + algebraMap K _ s0 * solCoord P 15) = 0 := by
        linear_combination hch - hU0_ev
      have := (mul_eq_zero.mp hmul).resolve_left (gradP_ne_zero hirr hMA hvars hGA 7 7)
      linear_combination this
    -- Evaluate `D₄` on `C4` (`cubeVertex 4 = ![1, 5, 6, 7, 11, 12, 13, 15]`)!
    have hvan : aeval (cubeRestrict P 4)
        (-C s3 * X 1 * pderiv 1 P - C s3 * X 2 * pderiv 2 P +
          C (s3 * c0) * X 4 * pderiv 4 P - C s0 * X 7 * pderiv 7 P) = 0 := by
      have hch := congrArg (linD w4) (aeval_cubeRestrict_eq_zero hMA hGA 4)
      rw [hlinD_aeval, hlinD_zero] at hch
      have hc0 : cubeRestrict P 4 0 = toRat (X 1 : MvPolynomial (Fin 11) K) := rfl
      have hc1 : cubeRestrict P 4 1 = toRat (X 5 : MvPolynomial (Fin 11) K) := rfl
      have hc2 : cubeRestrict P 4 2 = toRat (X 6 : MvPolynomial (Fin 11) K) := rfl
      have hc3 : cubeRestrict P 4 3 = toRat (X 7 : MvPolynomial (Fin 11) K) := rfl
      have hc4 : cubeRestrict P 4 4 = solCoord P 11 := rfl
      have hc5 : cubeRestrict P 4 5 = solCoord P 12 := rfl
      have hc6 : cubeRestrict P 4 6 = solCoord P 13 := rfl
      have hc7 : cubeRestrict P 4 7 = solCoord P 15 := rfl
      rw [Fin.sum_univ_eight] at hch
      rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
        hlinD_X, hlinD_X, hlinD_X, hlinD_X, hD4_11, hD4_12, hD4_13, hD4_15] at hch
      have hw1 : w4 1 = 0 := rfl; have hw5 : w4 5 = -s3 := rfl
      have hw6 : w4 6 = -s3 := rfl; have hw7 : w4 7 = 0 := rfl
      rw [hw1, hw5, hw6, hw7] at hch
      simp only [map_zero, map_neg, map_mul, zero_mul, mul_zero, zero_add, add_zero] at hch
      simp only [map_sub, map_add, map_mul, map_neg, aeval_C, aeval_X, hc1, hc2, hc4, hc7]
      linear_combination hch
    exact dvd_of_aeval_cubeRestrict_zero_any hirr hMA hvars hGA 4 hvan

/-- **Euler monomial-weight rigidity (`euler_dvd_const_weight`)**:
if `P ≠ 0` and `P ∣ ∑ v, C (w v) * X v * pderiv v P`, then the linear weight `∑ v, (m v : K) * w v`
is constant across all `m ∈ P.support`. -/
theorem euler_dvd_const_weight {P : MvPolynomial (Fin 8) K} (hP : P ≠ 0)
    (w : Fin 8 → K) (hdvd : P ∣ ∑ v : Fin 8, C (w v) * X v * pderiv v P) :
    ∃ lam : K, ∀ m ∈ P.support, (∑ v : Fin 8, (m v : K) * w v) = lam := by
  let L := ∑ v : Fin 8, C (w v) * X v * pderiv v P
  have hL_coeff : ∀ m : Fin 8 →₀ ℕ, L.coeff m = (∑ v : Fin 8, (m v : K) * w v) * P.coeff m := by
    intro m
    simp only [L, coeff_sum, mul_assoc, coeff_C_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_comm (X v), coeff_mul_X']
    by_cases hv : v ∈ m.support
    · have hmv0 : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hle : Finsupp.single v 1 ≤ m := fun u ↦ by
        by_cases huv : u = v
        · subst huv; simp; omega
        · simp [Ne.symm huv]
      rw [if_pos hv, coeff_pderiv]
      have hadd : m - Finsupp.single v 1 + Finsupp.single v 1 = m := tsub_add_cancel_of_le hle
      have hmv : ((m - Finsupp.single v 1 : Fin 8 →₀ ℕ) v) + 1 = m v := by simp; omega
      have hmvK : (((m - Finsupp.single v 1 : Fin 8 →₀ ℕ) v : K) + 1) = (m v : K) := by
        rw [← Nat.cast_one (R := K), ← Nat.cast_add, hmv]
      rw [hadd, hmvK]; ring
    · have hmv0 : m v = 0 := Finsupp.notMem_support_iff.mp hv
      rw [if_neg hv, hmv0, Nat.cast_zero, zero_mul, mul_zero, zero_mul]
  obtain ⟨U, hU⟩ := hdvd
  have hU_deg0 : U.totalDegree = 0 := by
    by_cases hU0 : U = 0
    · simp [hU0]
    · have hL_le : L.totalDegree ≤ P.totalDegree := by
        rw [totalDegree, totalDegree]
        refine Finset.sup_le fun m hm ↦ ?_
        have hnz := mem_support_iff.mp hm
        rw [hL_coeff] at hnz
        exact Finset.le_sup (f := fun e : Fin 8 →₀ ℕ ↦ e.sum (fun _ k ↦ k))
          (mem_support_iff.mpr (right_ne_zero_of_mul hnz))
      have hmul := totalDegree_mul_eq_add_of_field hP hU0
      change L = P * U at hU
      rw [hU, hmul] at hL_le; omega
  have hU_C : U = C (U.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hU_deg0
  refine ⟨U.coeff 0, fun m hm ↦ ?_⟩
  have h1 := congrArg (fun F : MvPolynomial (Fin 8) K ↦ F.coeff m) hU
  change L.coeff m = (P * U).coeff m at h1
  rw [hL_coeff, hU_C, mul_comm P, coeff_C_mul] at h1
  have hne : P.coeff m ≠ 0 := mem_support_iff.mp hm
  have hsub : ((∑ v : Fin 8, (m v : K) * w v) - U.coeff 0) * P.coeff m = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)

/-! ## §3. Finite Combinatorial Classification of Hyperbolic Buckets -/

/-- The 10 explicit forbidden bucket tags in Case H. -/
inductive AntiForbiddenTag
  | B10 | B12 | B8 | B7 | B9 | B6 | B4 | B5 | B2 | B11
  deriving DecidableEq

/-- Bitmask representation of a subset `T ⊆ Fin 4` (`Fin 16`, bit `k` = `k ∈ T`). -/
def maskToFinset (n : Fin 16) : Finset (Fin 4) :=
  Finset.univ.filter (fun k : Fin 4 ↦ (n.val / 2 ^ k.val) % 2 = 1)

def finsetToMask (T : Finset (Fin 4)) : Fin 16 :=
  ⟨∑ k ∈ T, 2 ^ k.val, by
    have hle : ∑ k ∈ T, 2 ^ k.val ≤ ∑ k : Fin 4, 2 ^ k.val :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    have hsum : ∑ k : Fin 4, 2 ^ k.val = 15 := by decide
    omega⟩

theorem maskToFinset_finsetToMask (T : Finset (Fin 4)) :
    maskToFinset (finsetToMask T) = T := by
  revert T; decide

/-- Degree of vertex `v` in bitmask `e : Fin 16` under sign pattern `(s0,s1,s2,s3) : Bool⁴`. -/
def bitOf (e : Fin 16) (k : Fin 4) : ℤ :=
  if (e.val / 2 ^ k.val) % 2 = 1 then 1 else 0

def deg4B (s0 s1 s2 s3 : Bool) (e : Fin 16) : Fin 8 → ℤ
  | 0 => bitOf e 0
  | 1 => bitOf e 1
  | 2 => bitOf e 2
  | 3 => bitOf e 3
  | 4 => if s3 then bitOf e 3 else 1 - bitOf e 3
  | 5 => if s2 then bitOf e 2 else 1 - bitOf e 2
  | 6 => if s1 then bitOf e 1 else 1 - bitOf e 1
  | 7 => if s0 then bitOf e 0 else 1 - bitOf e 0

def signZ (b : Bool) : ℤ := if b then 1 else -1

/-- Weight tuple `(w0, w0r, w1, w4)` for bitmask `e : Fin 16` given `(s0..s3)` and integer `c0, d0`. -/
def weightTuple (s0 s1 s2 s3 : Bool) (c0 d0 : ℤ) (e : Fin 16) : ℤ × ℤ × ℤ × ℤ :=
  let d := deg4B s0 s1 s2 s3 e
  (d 4 + d 5 + d 6 - c0 * d 7,
   d 1 + d 2 + d 3 - d0 * d 0,
   -signZ s1 * (d 2 + d 3) + signZ s1 * c0 * d 6 - signZ s0 * d 7,
   -signZ s3 * (d 1 + d 2) + signZ s3 * c0 * d 4 - signZ s0 * d 7)

/-- Explicit bitmask list for each of the 10 forbidden buckets (and sign pattern). -/
def forbiddenSigns : AntiForbiddenTag → Bool × Bool × Bool × Bool
  | .B10 => (false, false, false, false)
  | .B12 => (false, false, false, false)
  | .B8  => (false, true,  false, true)
  | .B7  => (false, true,  true,  false)
  | .B9  => (false, false, true,  true)
  | .B6  => (true,  false, false, true)
  | .B4  => (true,  true,  false, false)
  | .B5  => (true,  false, true,  false)
  | .B2  => (true,  true,  true,  true)
  | .B11 => (false, false, false, false)

/-- Computable bitmask list for each of the 10 forbidden buckets (for fast kernel `decide`). -/
def forbiddenMasksList : AntiForbiddenTag → List (Fin 16)
  | .B10 => [0, 9, 5, 3]
  | .B12 => [12, 10, 6, 15]
  | .B8  => [12, 6, 9, 3]
  | .B7  => [12, 10, 5, 3]
  | .B9  => [10, 6, 9, 5]
  | .B6  => [4, 2, 13, 11]
  | .B4  => [8, 4, 11, 7]
  | .B5  => [8, 2, 13, 7]
  | .B2  => [12, 10, 6, 9, 5, 3]
  | .B11 => [8, 4, 2, 13, 11, 7]

/-- Bitmask encoding `(e0, e1, e2, e3) ↦ e0 + 2*e1 + 4*e2 + 8*e3`. -/
def forbiddenMasks (tag : AntiForbiddenTag) : Finset (Fin 16) :=
  (forbiddenMasksList tag).toFinset

/-- Fast computable `List`-based check whether a maximal weight fiber `M ⊆ Fin 16` for
`(s0..s3, c0, d0, e0)` either:
* fails full 4-var support, or
* has `M.length ≤ 2`, or
* has `(s0,s1,s2,s3) = (T,T,T,T)` and `M ⊆ [1,2,4,8]` (deg 1) or `M ⊆ [14,13,11,7]` (deg 3), or
* is a subset of one of the 10 forbidden buckets with matching sign pattern! -/
def fiberClassified (s0 s1 s2 s3 : Bool) (c0i d0i : Fin 7) (e0 : Fin 16) : Bool :=
  let c0 : ℤ := (c0i.val : ℤ) - 3
  let d0 : ℤ := (d0i.val : ℤ) - 3
  let w0 := weightTuple s0 s1 s2 s3 c0 d0 e0
  let M : List (Fin 16) := (List.finRange 16).filter (fun e ↦ weightTuple s0 s1 s2 s3 c0 d0 e == w0)
  let fullSupp : Bool :=
    (List.finRange 4).all fun k ↦
      M.any (fun e ↦ bitOf e k == 0) && M.any (fun e ↦ bitOf e k == 1)
  !fullSupp || (M.length ≤ 2) ||
  (s0 && s1 && s2 && s3 && (M.all (fun e ↦ e ∈ ([1, 2, 4, 8] : List (Fin 16))) ||
    M.all (fun e ↦ e ∈ ([14, 13, 11, 7] : List (Fin 16))))) ||
  ([AntiForbiddenTag.B10, .B12, .B8, .B7, .B9, .B6, .B4, .B5, .B2, .B11].any fun tag ↦
    (forbiddenSigns tag == (s0, s1, s2, s3)) && M.all (fun e ↦ e ∈ forbiddenMasksList tag))

set_option maxHeartbeats 800000 in
-- Split into 16 fast `by decide` checks (each 7 × 7 × 16 = 784 cases, ~50ms in kernel)!
theorem fiberClassified_all (s0 s1 s2 s3 : Bool) :
    ∀ c0i d0i : Fin 7, ∀ e0 : Fin 16, fiberClassified s0 s1 s2 s3 c0i d0i e0 = true := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ## §4. Symmetries (`invPull`, `rename (gen 2)`) & Cross-Vanishing Kills -/

/-- Coordinate inversion `cubePull P (fun _ ↦ (0, 1, 1, 0))` (sends `X_v ↦ 1/X_v` projectively). -/
def invPull (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  cubePull P (fun _ ↦ (0, 1, 1, 0))

/-- Action of `invPull` on `eval4Hom Q (antiCanHA s) (antiCanHB s)`: replaces each subset `T`
by its complement `Tᶜ`! -/
theorem invPull_eval4Hom_antiCanH (s : Fin 4 → Bool) (Q : MvPolynomial (Fin 4) K) :
    invPull (eval4Hom Q (antiCanHA s) (antiCanHB s)) =
      eval4Hom (∑ T : Finset (Fin 4),
        monomial (∑ k ∈ T, Finsupp.single k 1) (Q.coeff (∑ k ∈ Tᶜ, Finsupp.single k 1)))
        (antiCanHA s) (antiCanHB s) := by
  -- Use `cubePull_eq_sum` directly on the monomial expansion!
  have hinv_mon : ∀ S : Finset (Fin 8),
      cubePull (monomial (Multiaffine.squarefreeExponent S) (1 : K)) (fun _ ↦ (0, 1, 1, 0)) =
        monomial (Multiaffine.squarefreeExponent Sᶜ) (1 : K) := by
    intro S
    rw [cubePull]
    have hcoeff : ∀ T : Finset (Fin 8),
        (monomial (Multiaffine.squarefreeExponent S) (1 : K)).coeff (Multiaffine.squarefreeExponent T) =
          if T = S then 1 else 0 := fun T ↦ by
      rw [coeff_monomial]
      by_cases h : T = S
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro heq; apply h; ext v
        have hv := congrArg (fun f : Fin 8 →₀ ℕ ↦ f v) heq
        simp only [Multiaffine.squarefreeExponent] at hv
        by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;> simp [hvS, hvT] at hv ⊢
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single S]
    · simp only [↓reduceIte, map_one, one_mul, map_zero, zero_mul, zero_add, add_zero,
        Finset.prod_const_one, mul_one]
      -- `∏ k ∈ Sᶜ, X k = monomial (squarefreeExponent Sᶜ) 1`!
      have hprod : ∀ U : Finset (Fin 8),
          (∏ k ∈ U, (X k : MvPolynomial (Fin 8) K)) = monomial (Multiaffine.squarefreeExponent U) 1 := by
        intro U; induction U using Finset.induction_on with
        | empty =>
          have : Multiaffine.squarefreeExponent (∅ : Finset (Fin 8)) = 0 := by
            ext v; simp [Multiaffine.squarefreeExponent]
          rw [Finset.prod_empty, this, monomial_zero', map_one]
        | insert a u ha ih =>
          rw [Finset.prod_insert ha, ih, X, monomial_mul_monomial, one_mul]
          refine congrArg (fun e ↦ monomial e (1 : K)) ?_
          ext v
          rw [Finsupp.add_apply, Finsupp.single_apply, Multiaffine.squarefreeExponent_apply,
            Multiaffine.squarefreeExponent_apply]
          simp only [Finset.mem_insert]
          by_cases hva : v = a
          · subst hva; rw [if_pos rfl, if_neg ha, if_pos (Or.inl rfl), add_zero]
          · have hav : a ≠ v := Ne.symm hva
            by_cases hvu : v ∈ u
            · rw [if_neg hav, if_pos hvu, if_pos (Or.inr hvu), zero_add]
            · rw [if_neg hav, if_neg hvu, if_neg (by intro h; rcases h with rfl | h' <;> contradiction), add_zero]
      exact hprod Sᶜ
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (mem_univ S) h
  -- Rewrite `eval4Hom Q ...` as sum of squarefree monomials and use `cubePull` linearity!
  have hlin : ∀ (F G : MvPolynomial (Fin 8) K) (g : Fin 8 → K × K × K × K),
      cubePull (F + G) g = cubePull F g + cubePull G g := fun F G g ↦ by
    simp only [cubePull, MvPolynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]
  have hsmul : ∀ (a : K) (F : MvPolynomial (Fin 8) K) (g : Fin 8 → K × K × K × K),
      cubePull (C a * F) g = C a * cubePull F g := fun a F g ↦ by
    simp only [cubePull, coeff_C_mul, map_mul, mul_assoc, Finset.mul_sum]
  have hsum_lin : ∀ (U : Finset (Finset (Fin 4))) (f : Finset (Fin 4) → MvPolynomial (Fin 8) K),
      invPull (∑ T ∈ U, f T) = ∑ T ∈ U, invPull (f T) := by
    intro U f; induction U using Finset.induction_on with
    | empty => simp [invPull, cubePull]
    | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, invPull, hlin, ← ih]; rfl
  have hexp_sq : ∀ T : Finset (Fin 4),
      antiHypExp s T = Multiaffine.squarefreeExponent (Finset.univ.filter fun v ↦ antiHypExp s T v = 1) := by
    intro T; ext v
    simp only [Multiaffine.squarefreeExponent_apply, Finset.mem_filter, mem_univ, true_and]
    fin_cases v
    · simp only [antiHypExp_apply]; by_cases h : (0 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply]; by_cases h : (1 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply]; by_cases h : (2 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply]; by_cases h : (3 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply]; cases s 3 <;> by_cases h : (3 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply]; cases s 2 <;> by_cases h : (2 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply]; cases s 1 <;> by_cases h : (1 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply]; cases s 0 <;> by_cases h : (0 : Fin 4) ∈ T <;> simp [h]
  have hcompl_sq : ∀ T : Finset (Fin 4),
      (Finset.univ.filter fun v ↦ antiHypExp s T v = 1)ᶜ =
        Finset.univ.filter fun v ↦ antiHypExp s Tᶜ v = 1 := by
    intro T; ext v
    simp only [mem_compl, Finset.mem_filter, mem_univ, true_and]
    fin_cases v
    · simp only [antiHypExp_apply, mem_compl]; by_cases h : (0 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply, mem_compl]; by_cases h : (1 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply, mem_compl]; by_cases h : (2 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply, mem_compl]; by_cases h : (3 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply, mem_compl]; cases s 3 <;> by_cases h : (3 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply, mem_compl]; cases s 2 <;> by_cases h : (2 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply, mem_compl]; cases s 1 <;> by_cases h : (1 : Fin 4) ∈ T <;> simp [h]
    · simp only [antiHypExp_apply, mem_compl]; cases s 0 <;> by_cases h : (0 : Fin 4) ∈ T <;> simp [h]
  rw [eval4Hom_antiCanH_eq_sum, hsum_lin, eval4Hom_antiCanH_eq_sum]
  -- Reindex RHS by `T ↦ Tᶜ`!
  let complEq : Finset (Fin 4) ≃ Finset (Fin 4) := ⟨compl, compl, compl_compl, compl_compl⟩
  conv_rhs => rw [← Equiv.sum_comp complEq]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have h1 : monomial (antiHypExp s T) (Q.coeff (∑ k ∈ T, Finsupp.single k 1)) =
      C (Q.coeff (∑ k ∈ T, Finsupp.single k 1)) * monomial (antiHypExp s T) 1 := by
    rw [C_mul_monomial, mul_one]
  rw [h1, invPull, hsmul, hexp_sq T, hinv_mon, hcompl_sq T, ← hexp_sq Tᶜ, C_mul_monomial, mul_one]
  congr 1
  change _ = (∑ U : Finset (Fin 4),
    monomial (∑ k ∈ U, Finsupp.single k 1) (Q.coeff (∑ k ∈ Uᶜ, Finsupp.single k 1))).coeff
      (∑ k ∈ Tᶜ, Finsupp.single k 1)
  rw [coeff_sum, Finset.sum_eq_single Tᶜ]
  · simp [compl_compl]
  · intro U _ hne
    rw [coeff_monomial, if_neg]
    intro heq; apply hne; ext k
    have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f k) heq
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Finset.filter_eq'] at hv
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ Tᶜ <;> simp [h1, h2] at hv ⊢
  · intro h; exact absurd (mem_univ Tᶜ) h

/-- Action of `rename (Symmetry.gen 2)` on `eval4Hom Q (antiCanHA s) (antiCanHB s)`: swaps slots
`1 ↔ 3` in both `s` and `Q`! -/
def swap13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3

theorem rename_gen2_eval4Hom_antiCanH (s : Fin 4 → Bool) (Q : MvPolynomial (Fin 4) K) :
    rename (Symmetry.gen 2) (eval4Hom Q (antiCanHA s) (antiCanHB s)) =
      eval4Hom (rename swap13 Q) (antiCanHA (s ∘ swap13)) (antiCanHB (s ∘ swap13)) := by
  have hs0 : swap13 0 = 0 := by decide
  have hs1 : swap13 1 = 3 := by decide
  have hs2 : swap13 2 = 2 := by decide
  have hs3 : swap13 3 = 1 := by decide
  have hgen_A : ∀ k : Fin 4, rename (Symmetry.gen 2) (antiCanHA (K := K) s k) =
      antiCanHA (s ∘ swap13) (swap13 k) := fun k ↦ by
    fin_cases k
    · cases h : s 0 <;> simp [antiCanHA, antiPair, hs0, Symmetry.gen, Symmetry.genFun, h]
    · cases h : s 1 <;> simp [antiCanHA, antiPair, hs1, hs3, Symmetry.gen, Symmetry.genFun, h]
    · cases h : s 2 <;> simp [antiCanHA, antiPair, hs2, Symmetry.gen, Symmetry.genFun, h]
    · cases h : s 3 <;> simp [antiCanHA, antiPair, hs1, hs3, Symmetry.gen, Symmetry.genFun, h]
  have hgen_B : ∀ k : Fin 4, rename (Symmetry.gen 2) (antiCanHB (K := K) s k) =
      antiCanHB (s ∘ swap13) (swap13 k) := fun k ↦ by
    fin_cases k
    · cases h : s 0 <;> simp [antiCanHB, antiPair, hs0, Symmetry.gen, Symmetry.genFun, h]
    · cases h : s 1 <;> simp [antiCanHB, antiPair, hs1, hs3, Symmetry.gen, Symmetry.genFun, h]
    · cases h : s 2 <;> simp [antiCanHB, antiPair, hs2, Symmetry.gen, Symmetry.genFun, h]
    · cases h : s 3 <;> simp [antiCanHB, antiPair, hs1, hs3, Symmetry.gen, Symmetry.genFun, h]
  rw [eval4Hom, map_sum, eval4Hom]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.finsetCongr swap13)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [map_mul, rename_C, map_prod, hgen_A, hgen_B]
  have hcoeff : (rename swap13 Q).coeff (∑ k ∈ T.map swap13.toEmbedding, Finsupp.single k 1) =
      Q.coeff (∑ k ∈ T, Finsupp.single k 1) := by
    have hmap : ∑ k ∈ T.map swap13.toEmbedding, Finsupp.single k (1 : ℕ) =
        Finsupp.mapDomain swap13 (∑ k ∈ T, Finsupp.single k 1) := by
      rw [Finset.sum_map, Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [Finsupp.mapDomain_single]
    rw [hmap, coeff_rename_mapDomain _ swap13.injective]
  have hprod1 : ∏ k ∈ T.map swap13.toEmbedding, antiCanHA (K := K) (s ∘ swap13) k =
      ∏ k ∈ T, antiCanHA (K := K) (s ∘ swap13) (swap13 k) := by rw [Finset.prod_map]; rfl
  have hcompl : (T.map swap13.toEmbedding)ᶜ = Tᶜ.map swap13.toEmbedding := by
    ext k; simp only [mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h; exact ⟨swap13.symm k, fun hm ↦ h ⟨swap13.symm k, hm, swap13.apply_symm_apply k⟩, swap13.apply_symm_apply k⟩
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (swap13.injective hab ▸ hb)
  have hprod2 : ∏ k ∈ (T.map swap13.toEmbedding)ᶜ, antiCanHB (K := K) (s ∘ swap13) k =
      ∏ k ∈ Tᶜ, antiCanHB (K := K) (s ∘ swap13) (swap13 k) := by rw [hcompl, Finset.prod_map]; rfl
  dsimp only [Equiv.finsetCongr_apply]
  rw [hcoeff, hprod1, hprod2]

/-- Direct evaluation cross-vanishing from `GenericAgree (evalP P)` at ANY `z : Fin 11 → K`
whose four lower slopes are nonzero (no upper-slope regularity needed!). -/
theorem eval_cross_zero_one [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (z : Fin 11 → K)
    (hl : ∀ ℓ : Fin 4, slope (evalP P) ((initialOfCoords z).lowerFace ℓ) ≠ 0) :
    evalP P (update ((initialOfCoords z).upperFace (evalP P) 0) 7 0) *
      slope (evalP P) ((initialOfCoords z).upperFace (evalP P) 1) =
    evalP P (update ((initialOfCoords z).upperFace (evalP P) 1) 7 0) *
      slope (evalP P) ((initialOfCoords z).upperFace (evalP P) 0) := by
  have hQ := multiAffine_evalP hMA
  have hcp := congrArg (MvPolynomial.eval z) (O2Direct.crossPoly_eq_zero_of_genericAgree hMA hGA 0 1)
  rw [crossPoly, map_sub, map_mul, map_mul, map_zero,
    eval_upperB hQ z 0 (fun k ↦ hl _), eval_upperA hQ z 1 (fun k ↦ hl _),
    eval_upperB hQ z 1 (fun k ↦ hl _), eval_upperA hQ z 0 (fun k ↦ hl _)] at hcp
  have hD0 : (∏ k : Fin 3, slope (evalP P) ((initialOfCoords z).lowerFace (upperLow 0 k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl _
  have hD1 : (∏ k : Fin 3, slope (evalP P) ((initialOfCoords z).lowerFace (upperLow 1 k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl _
  have hfac : (∏ k : Fin 3, slope (evalP P) ((initialOfCoords z).lowerFace (upperLow 0 k))) *
      (∏ k : Fin 3, slope (evalP P) ((initialOfCoords z).lowerFace (upperLow 1 k))) *
      (evalP P (update ((initialOfCoords z).upperFace (evalP P) 0) 7 0) *
        slope (evalP P) ((initialOfCoords z).upperFace (evalP P) 1) -
      evalP P (update ((initialOfCoords z).upperFace (evalP P) 1) 7 0) *
        slope (evalP P) ((initialOfCoords z).upperFace (evalP P) 0)) = 0 := by
    linear_combination hcp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hD0 hD1))

/-- Explicit pair evaluation helper `pairVal b a c = if b then a * c else a / c`. -/
def pairVal (b : Bool) (a c : K) : K := if b then a * c else a / c

/-- Helper: for an irreducible, full-support `P = eval4Hom Q (antiCanHA s) (antiCanHB s)`,
the `X 1`-Wronskian `W1 = pderiv 0 Q * pderiv 1 (evalVarZero 0 Q) - evalVarZero 0 Q * pderiv 1 (pderiv 0 Q)`
is nonzero and `pderiv 0 Q ≠ 0`! -/
private theorem anti_Q0_W1_ne_zero
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K} {s : Fin 4 → Bool}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (antiCanHA s) (antiCanHB s)) :
    pderiv 0 Q ≠ 0 ∧ pderiv 0 Q * pderiv 1 (evalVarZero 0 Q) - evalVarZero 0 Q * pderiv 1 (pderiv 0 Q) ≠ 0 := by
  let Q0 := evalVarZero 0 Q
  let Q1 := pderiv 0 Q
  have hQ_split : Q = Q1 * X 0 + Q0 := eq_pderiv_mul_X_add_of_deg_le_one (hQ 0)
  have hQ1_ne : Q1 ≠ 0 := by
    intro h0
    have hP0 : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
    have hQ0' : Q = Q0 := by rw [hQ_split, h0, zero_mul, zero_add]
    have h0n : (0 : Fin 4) ∉ Q.vars := by rw [hQ0']; exact notMem_vars_evalVarZero 0 Q
    have : (0 : Fin 8) ∉ P.vars := by
      rw [hP, eval4Hom_antiCanH_eq_sum]
      intro hmem
      obtain ⟨T, -, hT⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hmem)
      by_cases h0T : (0 : Fin 4) ∈ T
      · have hzero_c : Q.coeff (∑ k ∈ T, Finsupp.single k 1) = 0 := by
          by_contra hnz
          exact h0n ((mem_vars_iff_mem_support 0).mpr ⟨_, mem_support_iff.mpr hnz,
            Finsupp.mem_support_iff.mpr (by simp [Finsupp.finsetSum_apply, Finsupp.single_apply, h0T])⟩)
        rw [hzero_c, monomial_zero] at hT; simp at hT
      · have h0e : antiHypExp s T 0 = 0 := by simp [antiHypExp_apply, h0T]
        have := (mem_vars_iff_mem_support 0).mp hT
        obtain ⟨m, hm, hm0⟩ := this
        have hm' := Finset.mem_singleton.mp (support_monomial_subset hm)
        rw [hm'] at hm0; exact Finsupp.mem_support_iff.mp hm0 h0e
    exact this hP0
  refine ⟨hQ1_ne, ?_⟩
  intro h0
  have hQ1_deg1 : Q1.degreeOf 1 ≤ 1 := (degreeOf_pderiv_le_self 0 1 Q).trans (hQ 1)
  have hQ0_deg1 : Q0.degreeOf 1 ≤ 1 := by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
    have hnz := mem_support_iff.mp hm; rw [coeff_evalVarZero] at hnz
    split_ifs at hnz with hm0
    · exact (degreeOf_eq_sup 1 Q ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e 1)
        (mem_support_iff.mpr hnz)).trans (hQ 1)
    · exact absurd rfl hnz
  have hQ1_sp := eq_pderiv_mul_X_add_of_deg_le_one hQ1_deg1
  have hQ0_sp := eq_pderiv_mul_X_add_of_deg_le_one hQ0_deg1
  have hdet : pderiv 1 Q0 * evalVarZero 1 Q1 = pderiv 1 Q1 * evalVarZero 1 Q0 := by
    have h1 : Q1 * pderiv 1 Q0 - Q0 * pderiv 1 Q1 =
        evalVarZero 1 Q1 * pderiv 1 Q0 - evalVarZero 1 Q0 * pderiv 1 Q1 := by
      calc Q1 * pderiv 1 Q0 - Q0 * pderiv 1 Q1
          = (pderiv 1 Q1 * X 1 + evalVarZero 1 Q1) * pderiv 1 Q0 -
            (pderiv 1 Q0 * X 1 + evalVarZero 1 Q0) * pderiv 1 Q1 := by rw [← hQ1_sp, ← hQ0_sp]
        _ = evalVarZero 1 Q1 * pderiv 1 Q0 - evalVarZero 1 Q0 * pderiv 1 Q1 := by ring
    rw [h1] at h0; linear_combination h0
  have hQ_fac : Q * evalVarZero 1 Q1 = (evalVarZero 1 Q1 * X 0 + evalVarZero 1 Q0) * Q1 := by
    calc Q * evalVarZero 1 Q1
        = (Q1 * X 0 + Q0) * evalVarZero 1 Q1 := by rw [← hQ_split]
      _ = Q1 * X 0 * evalVarZero 1 Q1 + (pderiv 1 Q0 * X 1 + evalVarZero 1 Q0) * evalVarZero 1 Q1 := by
          rw [← hQ0_sp]; ring
      _ = Q1 * X 0 * evalVarZero 1 Q1 + evalVarZero 1 Q0 * (pderiv 1 Q1 * X 1 + evalVarZero 1 Q1) := by
          linear_combination X 1 * hdet
      _ = (evalVarZero 1 Q1 * X 0 + evalVarZero 1 Q0) * Q1 := by rw [← hQ1_sp]; ring
  have hB_ne_poly : ∀ k : Fin 4, antiCanHB (K := K) s k ≠ 0 := fun k ↦ by
    cases h : s k <;> simp [antiCanHB, h, X_ne_zero]
  have htoRat_B : ∀ k : Fin 4, toRat (antiCanHB (K := K) s k) ≠ 0 := fun k ↦
    toRat_ne_zero_iff.mpr (hB_ne_poly k)
  have hdeg_e1 : ∀ F : MvPolynomial (Fin 4) K, (∀ j, F.degreeOf j ≤ 1) →
      ∀ j : Fin 4, (evalVarZero 1 F).degreeOf j ≤ 1 := fun F hF j ↦ by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
    have hnz := mem_support_iff.mp hm; rw [coeff_evalVarZero] at hnz
    split_ifs at hnz with hm1
    · exact (degreeOf_eq_sup j F ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e j)
        (mem_support_iff.mpr hnz)).trans (hF j)
    · exact absurd rfl hnz
  have hQ1_MA : ∀ j : Fin 4, Q1.degreeOf j ≤ 1 := fun j ↦ (degreeOf_pderiv_le_self 0 j Q).trans (hQ j)
  have hQ0_MA : ∀ j : Fin 4, Q0.degreeOf j ≤ 1 := fun j ↦ by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
    have hnz := mem_support_iff.mp hm; rw [coeff_evalVarZero] at hnz
    split_ifs at hnz with hm0
    · exact (degreeOf_eq_sup j Q ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e j)
        (mem_support_iff.mpr hnz)).trans (hQ j)
    · exact absurd rfl hnz
  have ha0_MA : ∀ j : Fin 4, (evalVarZero 1 Q1).degreeOf j ≤ 1 := hdeg_e1 Q1 hQ1_MA
  have hb0_MA : ∀ j : Fin 4, (evalVarZero 1 Q0).degreeOf j ≤ 1 := hdeg_e1 Q0 hQ0_MA
  have hF1_MA : ∀ j : Fin 4, (evalVarZero 1 Q1 * X 0 + evalVarZero 1 Q0).degreeOf j ≤ 1 := fun j ↦ by
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (hb0_MA j))
    refine (degreeOf_mul_le j _ _).trans ?_
    by_cases hj0 : j = 0
    · subst hj0
      have h0_no : (evalVarZero 1 Q1).degreeOf 0 = 0 := by
        by_contra h
        have hmem := mem_vars_iff_degreeOf_ne_zero.mpr h
        have hsub : (evalVarZero 1 Q1).vars ⊆ Q1.vars := fun v hv ↦ by
          obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
          have hnz := mem_support_iff.mp hm; rw [coeff_evalVarZero] at hnz
          split_ifs at hnz with hm1
          · exact (mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hnz, hmv⟩
          · exact absurd rfl hnz
        exact notMem_vars_pderiv_of_deg_le_one (hQ 0) (hsub hmem)
      rw [h0_no, degreeOf_X]; simp
    · rw [degreeOf_X, if_neg hj0, add_zero]; exact ha0_MA j
  by_cases ha0 : evalVarZero 1 Q1 = 0
  · have hQ1_X1 : Q1 = pderiv 1 Q1 * X 1 := hQ1_sp.trans (by rw [ha0, add_zero])
    have ha1_ne : pderiv 1 Q1 ≠ 0 := fun h ↦ hQ1_ne (by rw [hQ1_X1, h, zero_mul])
    rw [ha0, mul_zero] at hdet
    have hb0_0 : evalVarZero 1 Q0 = 0 := (mul_eq_zero.mp hdet.symm).resolve_left ha1_ne
    have hQ0_X1 : Q0 = pderiv 1 Q0 * X 1 := hQ0_sp.trans (by rw [hb0_0, add_zero])
    have hQ_X1 : Q = (pderiv 1 Q1 * X 0 + pderiv 1 Q0) * X 1 := by
      calc Q = Q1 * X 0 + Q0 := hQ_split
        _ = (pderiv 1 Q1 * X 1) * X 0 + pderiv 1 Q0 * X 1 := by rw [← hQ1_X1, ← hQ0_X1]
        _ = (pderiv 1 Q1 * X 0 + pderiv 1 Q0) * X 1 := by ring
    have hQ_0_not1 : ∀ T : Finset (Fin 4), (1 : Fin 4) ∉ T → Q.coeff (∑ k ∈ T, Finsupp.single k 1) = 0 := by
      intro T h1T; rw [hQ_X1, coeff_mul_X']
      rw [if_neg]; intro hmem
      have hne := Finsupp.mem_support_iff.mp hmem
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, h1T] at hne
    have hA1_dvd : antiCanHA s 1 ∣ P := by
      refine ⟨∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 4) ↦ (1 : Fin 4) ∈ T),
        C (Q.coeff (∑ k ∈ T, Finsupp.single k 1)) * (∏ k ∈ T.erase 1, antiCanHA s k) *
          (∏ k ∈ Tᶜ, antiCanHB s k), ?_⟩
      rw [hP, eval4Hom, Finset.mul_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin 4) ↦ (1 : Fin 4) ∈ T)]
      have hz : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 4) ↦ ¬ (1 : Fin 4) ∈ T),
          C (Q.coeff (∑ k ∈ T, Finsupp.single k 1)) * (∏ k ∈ T, antiCanHA s k) *
            (∏ k ∈ Tᶜ, antiCanHB s k) = 0 := Finset.sum_eq_zero fun T hT ↦ by
        rw [hQ_0_not1 T (Finset.mem_filter.mp hT).2, map_zero, zero_mul, zero_mul]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [← Finset.mul_prod_erase T (antiCanHA s) (Finset.mem_filter.mp hT).2]; ring
    obtain ⟨R, hR⟩ := hA1_dvd
    rcases hirr.isUnit_or_isUnit hR with hu | hRu
    · have h1v : (1 : Fin 8) ∈ (antiCanHA (K := K) s 1).vars := by
        cases h : s 1
        · simp [antiCanHA, antiPair, h, vars_X]
        · simp only [antiCanHA, antiPair, h, ↓reduceIte]
          change (1 : Fin 8) ∈ (X 1 * X 6 : MvPolynomial (Fin 8) K).vars
          refine (mem_vars_iff_mem_support 1).mpr ⟨Finsupp.single 1 1 + Finsupp.single 6 1,
            mem_support_iff.mpr ?_, Finsupp.mem_support_iff.mpr (by simp)⟩
          rw [show (X 1 * X 6 : MvPolynomial (Fin 8) K) =
            monomial (Finsupp.single 1 1 + Finsupp.single 6 1) 1 by simp [X, monomial_mul_monomial],
            coeff_monomial, if_pos rfl]
          exact one_ne_zero
      rw [vars_eq_empty_of_isUnit hu] at h1v; exact Finset.notMem_empty 1 h1v
    · have h0P : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
      rw [hR] at h0P
      rcases Finset.mem_union.mp (vars_mul _ _ h0P) with h1 | h2
      · cases hs1 : s 1
        · simp [antiCanHA, antiPair, hs1, vars_X] at h1
        · simp only [antiCanHA, antiPair, hs1, ↓reduceIte] at h1
          rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b <;> simp [vars_X] at *
      · rw [vars_eq_empty_of_isUnit hRu] at h2; exact Finset.notMem_empty 0 h2
  · let F1 := evalVarZero 1 Q1 * X 0 + evalVarZero 1 Q0
    let Ha := eval4Hom (evalVarZero 1 Q1) (antiCanHA s) (antiCanHB s)
    let H1 := eval4Hom F1 (antiCanHA s) (antiCanHB s)
    let H2 := eval4Hom Q1 (antiCanHA s) (antiCanHB s)
    have heval4_ne_zero : ∀ G : MvPolynomial (Fin 4) K, (∀ j, G.degreeOf j ≤ 1) → G ≠ 0 →
        eval4Hom G (antiCanHA s) (antiCanHB s) ≠ 0 := by
      intro G hG hG0 h0
      apply hG0; ext m
      by_cases hle : ∀ j : Fin 4, m j ≤ 1
      · let T := Finset.univ.filter (fun j : Fin 4 ↦ m j = 1)
        have hT : ∑ j ∈ T, Finsupp.single j 1 = m := by
          ext j; simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
            Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, T]
          have := hle j; by_cases hj : m j = 1 <;> simp [hj] <;> omega
        have hc := congrArg (fun F : MvPolynomial (Fin 8) K ↦ F.coeff (antiHypExp s T)) h0
        rw [coeff_eval4Hom_antiCanH, hT, MvPolynomial.coeff_zero] at hc
        exact hc
      · push_neg at hle; obtain ⟨j, hj⟩ := hle
        by_contra hnz
        have := (degreeOf_eq_sup j G ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e j)
          (mem_support_iff.mpr hnz)).trans (hG j)
        omega
    have htoRat_ev : ∀ F : MvPolynomial (Fin 8) K,
        MvPolynomial.aeval (fun v : Fin 8 ↦ toRat (X v : MvPolynomial (Fin 8) K)) F = toRat F := fun F ↦ by
      induction F using MvPolynomial.induction_on with
      | C a =>
        simp only [aeval_C, toRat]
        exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 8) K) (RatF (Fin 8) K) a).symm
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a v ha => simp [map_mul, ha]
    have hprod_eq : P * Ha = H1 * H2 := by
      apply toRat_injective
      simp only [toRat_mul, Ha, H1, H2, hP]
      have hY_ev : ∀ G : MvPolynomial (Fin 4) K, (∀ j, G.degreeOf j ≤ 1) →
          toRat (eval4Hom G (antiCanHA s) (antiCanHB s)) =
            (∏ j : Fin 4, toRat (antiCanHB s j)) *
              aeval (fun j ↦ toRat (antiCanHA s j) / toRat (antiCanHB s j)) G := fun G hG ↦ by
        have h1 := aeval_eval4Hom_field hG (antiCanHA s) (antiCanHB s)
          (fun v : Fin 8 ↦ toRat (X v : MvPolynomial (Fin 8) K))
          (fun j ↦ by rw [htoRat_ev]; exact htoRat_B j)
        simpa only [htoRat_ev] using h1
      rw [hY_ev Q hQ, hY_ev (evalVarZero 1 Q1) ha0_MA, hY_ev F1 hF1_MA, hY_ev Q1 hQ1_MA]
      have hmul_Q := congrArg (aeval (fun j : Fin 4 ↦ toRat (antiCanHA (K := K) s j) / toRat (antiCanHB (K := K) s j))) hQ_fac
      simp only [map_mul] at hmul_Q
      linear_combination (∏ j : Fin 4, toRat (antiCanHB s j)) ^ 2 * hmul_Q
    have hHa_ne : Ha ≠ 0 := heval4_ne_zero _ ha0_MA ha0
    have hH1_ne : H1 ≠ 0 := fun h ↦ mul_ne_zero hirr.ne_zero hHa_ne (by rw [hprod_eq, h, zero_mul])
    have hH2_ne : H2 ≠ 0 := fun h ↦ mul_ne_zero hirr.ne_zero hHa_ne (by rw [hprod_eq, h, mul_zero])
    have hP_dvd : P ∣ H1 * H2 := ⟨Ha, hprod_eq.symm⟩
    rcases hirr.prime.dvd_or_dvd hP_dvd with ⟨U, hU⟩ | ⟨U, hU⟩
    · have hU0 : U ≠ 0 := fun h ↦ hH1_ne (by rw [hU, h, mul_zero])
      have hF1_no1 : (1 : Fin 4) ∉ F1.vars := fun h ↦ by
        rcases Finset.mem_union.mp (vars_add_subset _ _ h) with ha | hb
        · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h1 | h2
          · exact notMem_vars_evalVarZero 1 Q1 h1
          · simp [vars_X] at h2
        · exact notMem_vars_evalVarZero 1 Q0 hb
      have hH1_deg1 : H1.degreeOf 1 = 0 := by
        rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
        obtain ⟨T, rfl, hT⟩ := mem_support_eval4Hom_antiCanH s F1 hm
        have h1nT : (1 : Fin 4) ∉ T := fun h1T ↦
          hF1_no1 ((mem_vars_iff_mem_support 1).mpr ⟨_, mem_support_iff.mpr hT,
            Finsupp.mem_support_iff.mpr (by simp [Finsupp.finsetSum_apply, Finsupp.single_apply, h1T])⟩)
        simp [antiHypExp_apply, h1nT]
      have hd := congrArg (degreeOf 1) hU
      rw [degreeOf_mul_eq_add hirr.ne_zero hU0, hH1_deg1] at hd
      have hP1 : P.degreeOf 1 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 1)
      omega
    · have hU0 : U ≠ 0 := fun h ↦ hH2_ne (by rw [hU, h, mul_zero])
      have hH2_deg0 : H2.degreeOf 0 = 0 := by
        rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
        obtain ⟨T, rfl, hT⟩ := mem_support_eval4Hom_antiCanH s Q1 hm
        have h0nT : (0 : Fin 4) ∉ T := fun h0T ↦
          notMem_vars_pderiv_of_deg_le_one (hQ 0) ((mem_vars_iff_mem_support 0).mpr ⟨_, mem_support_iff.mpr hT,
            Finsupp.mem_support_iff.mpr (by simp [Finsupp.finsetSum_apply, Finsupp.single_apply, h0T])⟩)
        simp [antiHypExp_apply, h0nT]
      have hd := congrArg (degreeOf 0) hU
      rw [degreeOf_mul_eq_add hirr.ne_zero hU0, hH2_deg0] at hd
      have hP0 : P.degreeOf 0 = 1 := degreeOf_eq_one_of_mem_vars hMA (by rw [hvars]; exact mem_univ 0)
      omega

set_option maxHeartbeats 1600000 in
/-- **Master `x₁ = 0` Cross-Vanishing Lemma (`anti_Q0_C4_vanish`)**:
Let `P = eval4Hom Q (antiCanHA s) (antiCanHB s)` be irreducible, multi-affine, full-support, and
generically agreeing, and split `Q = X 0 * Q1 + Q0` (`Q1 := pderiv 0 Q`, `Q0 := evalVarZero 0 Q`).
Suppose `Q0(0, Y2, Y3) ≠ 0` and `Q1(0, Y2, Y3) ≠ 0` as polynomials in `(Y2, Y3)`.
Then for EVERY 7-tuple `(x0, x2, x3, x4, x5, x6, x7 : K)` of nonzero scalars such that on the
three lower faces `C0, C1, C2` (at `x1 = 0`), both `Q0(0, Y2, Y3)` and `Q1(0, Y2, Y3)` are nonzero,
letting `L11, L12, L13` be the resulting solutions (`Y0 = -Q0/Q1`), we have:
`eval ![0, pairVal (s 1) x5 L13, pairVal (s 2) x6 L12, pairVal (s 3) x7 L11] Q0 = 0`! -/
theorem anti_Q0_C4_vanish [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K} {s : Fin 4 → Bool}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (antiCanHA s) (antiCanHB s))
    (x0 x2 x3 x4 x5 x6 x7 : K)
    (hx0 : x0 ≠ 0) (hx2 : x2 ≠ 0) (hx3 : x3 ≠ 0) (hx4 : x4 ≠ 0)
    (hx5 : x5 ≠ 0) (hx6 : x6 ≠ 0) (hx7 : x7 ≠ 0)
    (h0_q0 : eval ![0, 0, pairVal (s 2) x2 x6, pairVal (s 3) x3 x5] (evalVarZero 0 Q) ≠ 0)
    (h0_q1 : eval ![0, 0, pairVal (s 2) x2 x6, pairVal (s 3) x3 x5] (pderiv 0 Q) ≠ 0)
    (h1_q0 : eval ![0, 0, pairVal (s 2) x2 x7, pairVal (s 3) x4 x5] (evalVarZero 0 Q) ≠ 0)
    (h1_q1 : eval ![0, 0, pairVal (s 2) x2 x7, pairVal (s 3) x4 x5] (pderiv 0 Q) ≠ 0)
    (h2_q0 : eval ![0, 0, pairVal (s 2) x3 x7, pairVal (s 3) x4 x6] (evalVarZero 0 Q) ≠ 0)
    (h2_q1 : eval ![0, 0, pairVal (s 2) x3 x7, pairVal (s 3) x4 x6] (pderiv 0 Q) ≠ 0) :
    let Q0 := evalVarZero 0 Q
    let Q1 := pderiv 0 Q
    let R (u v : K) : K := -eval ![0, 0, u, v] Q0 / eval ![0, 0, u, v] Q1
    let L11 : K := if s 0 then R (pairVal (s 2) x2 x6) (pairVal (s 3) x3 x5) / x0
                   else x0 / R (pairVal (s 2) x2 x6) (pairVal (s 3) x3 x5)
    let L12 : K := if s 0 then R (pairVal (s 2) x2 x7) (pairVal (s 3) x4 x5) / x0
                   else x0 / R (pairVal (s 2) x2 x7) (pairVal (s 3) x4 x5)
    let L13 : K := if s 0 then R (pairVal (s 2) x3 x7) (pairVal (s 3) x4 x6) / x0
                   else x0 / R (pairVal (s 2) x3 x7) (pairVal (s 3) x4 x6)
    eval ![0, pairVal (s 1) x5 L13, pairVal (s 2) x6 L12, pairVal (s 3) x7 L11] Q0 = 0 := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  let Q0 := evalVarZero 0 Q
  let Q1 := pderiv 0 Q
  let R (u v : K) : K := -eval ![0, 0, u, v] Q0 / eval ![0, 0, u, v] Q1
  let L11 : K := if s 0 then R (pairVal (s 2) x2 x6) (pairVal (s 3) x3 x5) / x0
                 else x0 / R (pairVal (s 2) x2 x6) (pairVal (s 3) x3 x5)
  let L12 : K := if s 0 then R (pairVal (s 2) x2 x7) (pairVal (s 3) x4 x5) / x0
                 else x0 / R (pairVal (s 2) x2 x7) (pairVal (s 3) x4 x5)
  let L13 : K := if s 0 then R (pairVal (s 2) x3 x7) (pairVal (s 3) x4 x6) / x0
                 else x0 / R (pairVal (s 2) x3 x7) (pairVal (s 3) x4 x6)
  have hQ_split : Q = Q1 * X 0 + Q0 := eq_pderiv_mul_X_add_of_deg_le_one (hQ 0)
  have hL11_ne : L11 ≠ 0 := by
    dsimp only [L11, R]
    have hR : -eval ![0, 0, pairVal (s 2) x2 x6, pairVal (s 3) x3 x5] Q0 /
        eval ![0, 0, pairVal (s 2) x2 x6, pairVal (s 3) x3 x5] Q1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr h0_q0) h0_q1
    cases s 0 <;> simp [hR, hx0]
  have hL12_ne : L12 ≠ 0 := by
    dsimp only [L12, R]
    have hR : -eval ![0, 0, pairVal (s 2) x2 x7, pairVal (s 3) x4 x5] Q0 /
        eval ![0, 0, pairVal (s 2) x2 x7, pairVal (s 3) x4 x5] Q1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr h1_q0) h1_q1
    cases s 0 <;> simp [hR, hx0]
  have hL13_ne : L13 ≠ 0 := by
    dsimp only [L13, R]
    have hR : -eval ![0, 0, pairVal (s 2) x3 x7, pairVal (s 3) x4 x6] Q0 /
        eval ![0, 0, pairVal (s 2) x3 x7, pairVal (s 3) x4 x6] Q1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr h2_q0) h2_q1
    cases s 0 <;> simp [hR, hx0]
  -- Helper: evaluate `evalP P v` in terms of `Q0, Q1` whenever `v 4, v 5, v 6 ≠ 0`!
  have heval_P : ∀ v : Fin 8 → K, v 4 ≠ 0 → v 5 ≠ 0 → v 6 ≠ 0 →
      let y1 := pairVal (s 1) (v 1) (v 6)
      let y2 := pairVal (s 2) (v 2) (v 5)
      let y3 := pairVal (s 3) (v 3) (v 4)
      let B123 := (if s 1 then 1 else v 6) * (if s 2 then 1 else v 5) * (if s 3 then 1 else v 4)
      evalP P v = B123 * (eval ![0, y1, y2, y3] Q1 * (if s 0 then v 0 * v 7 else v 0) +
        eval ![0, y1, y2, y3] Q0 * (if s 0 then 1 else v 7)) := by
    intro v hv4 hv5 hv6 y1 y2 y3 B123
    have hQ0_no0 : ∀ a : K, eval ![a, y1, y2, y3] Q0 = eval ![0, y1, y2, y3] Q0 := fun a ↦
      eval_congr_vars fun j hj ↦ by
        have hj0 : j ≠ 0 := fun h ↦ by subst h; exact notMem_vars_evalVarZero 0 Q hj
        fin_cases j <;> first | exact absurd rfl hj0 | rfl
    have hQ1_no0 : ∀ a : K, eval ![a, y1, y2, y3] Q1 = eval ![0, y1, y2, y3] Q1 := fun a ↦
      eval_congr_vars fun j hj ↦ by
        have hj0 : j ≠ 0 := fun h ↦ by subst h; exact notMem_vars_pderiv_of_deg_le_one (hQ 0) hj
        fin_cases j <;> first | exact absurd rfl hj0 | rfl
    have hB_eq : ∀ k : Fin 4, MvPolynomial.eval v (antiCanHB s k) =
        match k with
        | 0 => if s 0 then 1 else v 7
        | 1 => if s 1 then 1 else v 6
        | 2 => if s 2 then 1 else v 5
        | 3 => if s 3 then 1 else v 4 := fun k ↦ by
      fin_cases k
      · cases h : s 0 <;> simp [antiCanHB, antiPair, h]
      · cases h : s 1 <;> simp [antiCanHB, antiPair, h]
      · cases h : s 2 <;> simp [antiCanHB, antiPair, h]
      · cases h : s 3 <;> simp [antiCanHB, antiPair, h]
    have hA_eq : ∀ k : Fin 4, MvPolynomial.eval v (antiCanHA s k) =
        match k with
        | 0 => if s 0 then v 0 * v 7 else v 0
        | 1 => if s 1 then v 1 * v 6 else v 1
        | 2 => if s 2 then v 2 * v 5 else v 2
        | 3 => if s 3 then v 3 * v 4 else v 3 := fun k ↦ by
      fin_cases k
      · cases h : s 0 <;> simp [antiCanHA, antiPair, h]
      · cases h : s 1 <;> simp [antiCanHA, antiPair, h]
      · cases h : s 2 <;> simp [antiCanHA, antiPair, h]
      · cases h : s 3 <;> simp [antiCanHA, antiPair, h]
    have hB123_ne : ∀ k : Fin 4, k ≠ 0 → MvPolynomial.eval v (antiCanHB s k) ≠ 0 := fun k hk ↦ by
      fin_cases k
      · exact absurd rfl hk
      · change MvPolynomial.eval v (antiCanHB s 1) ≠ 0; rw [hB_eq 1]; cases s 1 <;> simp [hv6]
      · change MvPolynomial.eval v (antiCanHB s 2) ≠ 0; rw [hB_eq 2]; cases s 2 <;> simp [hv5]
      · change MvPolynomial.eval v (antiCanHB s 3) ≠ 0; rw [hB_eq 3]; cases s 3 <;> simp [hv4]
    by_cases hv7 : MvPolynomial.eval v (antiCanHB s 0) = 0
    · -- `s 0 = false` and `v 7 = 0`!
      have hs0F : s 0 = false := by
        rw [hB_eq 0] at hv7; cases hs0 : s 0 <;> simp [hs0] at hv7 ⊢
      have hv70 : v 7 = 0 := by rw [hB_eq 0, hs0F] at hv7; simpa using hv7
      have hlin_t : ∀ u : K, u ≠ 0 → evalP P (update v 7 u) =
          B123 * (eval ![0, y1, y2, y3] Q1 * v 0 + eval ![0, y1, y2, y3] Q0 * u) := by
        intro u hu
        have hBu : ∀ k : Fin 4, (MvPolynomial.aeval (update v 7 u) (antiCanHB (K := K) s k) : K) ≠ 0 := fun k ↦ by
          fin_cases k
          · change (MvPolynomial.aeval (update v 7 u) (antiCanHB (K := K) s 0) : K) ≠ 0
            simp [antiCanHB, antiPair, hs0F, hu]
          · change (MvPolynomial.aeval (update v 7 u) (antiCanHB (K := K) s 1) : K) ≠ 0
            cases hs : s 1 <;> simp [antiCanHB, antiPair, hs, hv6, map_one, one_ne_zero]
          · change (MvPolynomial.aeval (update v 7 u) (antiCanHB (K := K) s 2) : K) ≠ 0
            cases hs : s 2 <;> simp [antiCanHB, antiPair, hs, hv5, map_one, one_ne_zero]
          · change (MvPolynomial.aeval (update v 7 u) (antiCanHB (K := K) s 3) : K) ≠ 0
            cases hs : s 3 <;> simp [antiCanHB, antiPair, hs, hv4, map_one, one_ne_zero]
        have h_ev : evalP P (update v 7 u) = MvPolynomial.aeval (update v 7 u) (eval4Hom Q (antiCanHA s) (antiCanHB s)) := by
          rw [evalP, hP]; rfl
        rw [h_ev, aeval_eval4Hom_field hQ (antiCanHA (K := K) s) (antiCanHB (K := K) s) (update v 7 u) hBu]
        have hY : (fun j : Fin 4 ↦ (MvPolynomial.aeval (update v 7 u) (antiCanHA (K := K) s j) : K) /
              (MvPolynomial.aeval (update v 7 u) (antiCanHB (K := K) s j) : K)) =
            ![v 0 / u, y1, y2, y3] := by
          funext j; fin_cases j
          · simp [antiCanHA, antiCanHB, antiPair, hs0F]
          · cases hs : s 1 <;> simp [antiCanHA, antiCanHB, antiPair, hs, y1, pairVal]
          · cases hs : s 2 <;> simp [antiCanHA, antiCanHB, antiPair, hs, y2, pairVal]
          · cases hs : s 3 <;> simp [antiCanHA, antiCanHB, antiPair, hs, y3, pairVal]
        have hprodB : ∏ j : Fin 4, (MvPolynomial.aeval (update v 7 u) (antiCanHB (K := K) s j) : K) = u * B123 := by
          rw [Fin.prod_univ_four]
          simp only [antiCanHB, antiPair, hs0F, Bool.false_eq_true, ↓reduceIte,
            Function.update_self, Function.update_of_ne (by decide : (6 : Fin 8) ≠ 7),
            Function.update_of_ne (by decide : (5 : Fin 8) ≠ 7),
            Function.update_of_ne (by decide : (4 : Fin 8) ≠ 7), aeval_X, map_one, B123]
          cases s 1 <;> cases s 2 <;> cases s 3 <;> simp [B123] <;> ring
        rw [hY, hprodB, show MvPolynomial.aeval ![v 0 / u, y1, y2, y3] Q = MvPolynomial.eval ![v 0 / u, y1, y2, y3] Q from rfl,
          hQ_split, map_add, map_mul, eval_X, Matrix.cons_val_zero, hQ1_no0, hQ0_no0]
        field_simp [hu]
      have h1 := hlin_t 1 one_ne_zero
      have h2 := hlin_t 2 (by norm_num)
      have h0_eq : evalP P (update v 7 0) = 2 * evalP P (update v 7 1) - evalP P (update v 7 2) := by
        have hA2 := multiAffine_evalP hMA v 7 2
        linear_combination hA2
      have hv_eq : update v 7 0 = v := by
        ext j; by_cases hj : j = 7
        · subst hj; simp [hv70]
        · simp [hj]
      calc evalP P v = evalP P (update v 7 0) := by rw [hv_eq]
        _ = 2 * evalP P (update v 7 1) - evalP P (update v 7 2) := h0_eq
        _ = B123 * (eval ![0, y1, y2, y3] Q1 * (if s 0 then v 0 * v 7 else v 0) +
              eval ![0, y1, y2, y3] Q0 * (if s 0 then 1 else v 7)) := by
          rw [h1, h2, hs0F]
          simp only [Bool.false_eq_true, ↓reduceIte, hv70, mul_zero, add_zero]
          ring
    · -- `MvPolynomial.eval v (antiCanHB s 0) ≠ 0`: direct application of `aeval_eval4Hom_field`!
      have hB_all : ∀ k : Fin 4, (MvPolynomial.aeval v (antiCanHB (K := K) s k) : K) ≠ 0 := fun k ↦ by
        by_cases hk : k = 0
        · subst hk; exact hv7
        · exact hB123_ne k hk
      have h_ev : evalP P v = MvPolynomial.aeval v (eval4Hom Q (antiCanHA (K := K) s) (antiCanHB (K := K) s)) := by
        rw [evalP, hP]; rfl
      rw [h_ev, aeval_eval4Hom_field hQ (antiCanHA (K := K) s) (antiCanHB (K := K) s) v hB_all]
      have hY : (fun j : Fin 4 ↦ (MvPolynomial.aeval v (antiCanHA (K := K) s j) : K) /
            (MvPolynomial.aeval v (antiCanHB (K := K) s j) : K)) =
          ![(if s 0 then v 0 * v 7 else v 0) / (if s 0 then 1 else v 7), y1, y2, y3] := by
        funext j; fin_cases j
        · cases hs : s 0 <;> simp [antiCanHA, antiCanHB, antiPair, hs]
        · cases hs : s 1 <;> simp [antiCanHA, antiCanHB, antiPair, hs, y1, pairVal]
        · cases hs : s 2 <;> simp [antiCanHA, antiCanHB, antiPair, hs, y2, pairVal]
        · cases hs : s 3 <;> simp [antiCanHA, antiCanHB, antiPair, hs, y3, pairVal]
      have hprodB : ∏ j : Fin 4, (MvPolynomial.aeval v (antiCanHB (K := K) s j) : K) = (if s 0 then 1 else v 7) * B123 := by
        rw [Fin.prod_univ_four]
        change MvPolynomial.eval v (antiCanHB s 0) * MvPolynomial.eval v (antiCanHB s 1) *
          MvPolynomial.eval v (antiCanHB s 2) * MvPolynomial.eval v (antiCanHB s 3) = _
        rw [hB_eq 0, hB_eq 1, hB_eq 2, hB_eq 3]; dsimp only [B123]; ring
      rw [hY, hprodB, show MvPolynomial.aeval _ Q = MvPolynomial.eval _ Q from rfl,
        hQ_split, map_add, map_mul, eval_X, Matrix.cons_val_zero, hQ1_no0, hQ0_no0]
      have hb0 : (if s 0 then (1 : K) else v 7) ≠ 0 := by simpa [hB_eq 0] using hv7
      field_simp [hb0]
  -- Step A: `Q1 ≠ 0` and `W1 := Q1 * pderiv 1 Q0 - Q0 * pderiv 1 Q1 ≠ 0` (from `anti_Q0_W1_ne_zero`)!
  obtain ⟨hQ1_ne, hW1_ne⟩ := anti_Q0_W1_ne_zero hirr hMA hvars hQ hP
  -- Step B: Choose `(x8, x9) ∈ (Kˣ)²` so `W1(y2_3, y3_3) ≠ 0` AND `Q1(·, y2_5, y3_5) ≠ 0`!
  -- First, note `W1 := Q1 * pderiv 1 Q0 - Q0 * pderiv 1 Q1` does NOT depend on `X 0` or `X 1`!
  let W1 := Q1 * pderiv 1 Q0 - Q0 * pderiv 1 Q1
  have hW1_no01 : ∀ v ∈ W1.vars, v = 2 ∨ v = 3 := by
    intro v hv
    have hW1_eq : W1 = evalVarZero 1 Q1 * pderiv 1 Q0 - evalVarZero 1 Q0 * pderiv 1 Q1 := by
      have hQ1_d1 : Q1.degreeOf 1 ≤ 1 := (degreeOf_pderiv_le_self 0 1 Q).trans (hQ 1)
      have hQ0_d1 : Q0.degreeOf 1 ≤ 1 := by
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
        have hnz := mem_support_iff.mp hm; rw [coeff_evalVarZero] at hnz
        split_ifs at hnz with hm0
        · exact (degreeOf_eq_sup 1 Q ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e 1)
            (mem_support_iff.mpr hnz)).trans (hQ 1)
        · exact absurd rfl hnz
      dsimp only [W1]
      calc Q1 * pderiv 1 Q0 - Q0 * pderiv 1 Q1
          = (pderiv 1 Q1 * X 1 + evalVarZero 1 Q1) * pderiv 1 Q0 -
            (pderiv 1 Q0 * X 1 + evalVarZero 1 Q0) * pderiv 1 Q1 := by
              rw [← eq_pderiv_mul_X_add_of_deg_le_one hQ1_d1, ← eq_pderiv_mul_X_add_of_deg_le_one hQ0_d1]
        _ = evalVarZero 1 Q1 * pderiv 1 Q0 - evalVarZero 1 Q0 * pderiv 1 Q1 := by ring
    have hv0 : v ≠ 0 := fun h0 ↦ by
      subst h0; rw [hW1_eq, sub_eq_add_neg] at hv
      have hsub_e1 : ∀ F : MvPolynomial (Fin 4) K, (0 : Fin 4) ∉ F.vars → (0 : Fin 4) ∉ (evalVarZero 1 F).vars := by
        intro F hF hmem; obtain ⟨m, hm, hm0⟩ := (mem_vars_iff_mem_support 0).mp hmem
        have hnz := mem_support_iff.mp hm; rw [coeff_evalVarZero] at hnz
        split_ifs at hnz with hm1
        · exact hF ((mem_vars_iff_mem_support 0).mpr ⟨m, mem_support_iff.mpr hnz, hm0⟩)
        · exact absurd rfl hnz
      rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with ha | hb
      · rcases Finset.mem_union.mp (vars_mul _ _ ha) with h1 | h2
        · exact hsub_e1 Q1 (notMem_vars_pderiv_of_deg_le_one (hQ 0)) h1
        · exact notMem_vars_evalVarZero 0 Q (vars_pderiv_subset 1 Q0 h2)
      · rw [vars_neg] at hb
        rcases Finset.mem_union.mp (vars_mul _ _ hb) with h1 | h2
        · exact hsub_e1 Q0 (notMem_vars_evalVarZero 0 Q) h1
        · exact notMem_vars_pderiv_of_deg_le_one (hQ 0) (vars_pderiv_subset 1 Q1 h2)
    have hv1 : v ≠ 1 := fun h1 ↦ by
      subst h1; rw [hW1_eq, sub_eq_add_neg] at hv
      have hQ1_d1 : Q1.degreeOf 1 ≤ 1 := (degreeOf_pderiv_le_self 0 1 Q).trans (hQ 1)
      have hQ0_d1 : Q0.degreeOf 1 ≤ 1 := by
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
        have hnz := mem_support_iff.mp hm; rw [coeff_evalVarZero] at hnz
        split_ifs at hnz with hm0
        · exact (degreeOf_eq_sup 1 Q ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e 1)
            (mem_support_iff.mpr hnz)).trans (hQ 1)
        · exact absurd rfl hnz
      rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with ha | hb
      · rcases Finset.mem_union.mp (vars_mul _ _ ha) with ha1 | ha2
        · exact notMem_vars_evalVarZero 1 Q1 ha1
        · exact notMem_vars_pderiv_of_deg_le_one hQ0_d1 ha2
      · rw [vars_neg] at hb
        rcases Finset.mem_union.mp (vars_mul _ _ hb) with hb1 | hb2
        · exact notMem_vars_evalVarZero 1 Q0 hb1
        · exact notMem_vars_pderiv_of_deg_le_one hQ1_d1 hb2
    fin_cases v <;> first | exact absurd rfl hv0 | exact absurd rfl hv1 | exact Or.inl rfl | exact Or.inr rfl
  -- Pull back `W1` and a nonzero coefficient of `Q1` (in `X 1`) to `(x8, x9)` via a 2-variable polynomial!
  -- Specifically, since `Q1 ≠ 0`, either `pderiv 1 Q1 ≠ 0` or `evalVarZero 1 Q1 ≠ 0`; call the nonzero one `Q1c`!
  have hQ1c_ex : ∃ Q1c : MvPolynomial (Fin 4) K, Q1c ≠ 0 ∧ (∀ v ∈ Q1c.vars, v = 2 ∨ v = 3) ∧
      ∀ y2 y3 : K, eval ![0, 0, y2, y3] Q1c ≠ 0 →
        ∃ t : K, eval ![0, t, y2, y3] Q1 ≠ 0 := by
    have hQ1_d1 : Q1.degreeOf 1 ≤ 1 := (degreeOf_pderiv_le_self 0 1 Q).trans (hQ 1)
    by_cases h1 : pderiv 1 Q1 ≠ 0
    · refine ⟨pderiv 1 Q1, h1, fun v hv ↦ ?_, fun y2 y3 hne ↦ ?_⟩
      · have hv0 : v ≠ 0 := fun h ↦ notMem_vars_pderiv_of_deg_le_one (hQ 0) (vars_pderiv_subset 1 Q1 (h ▸ hv))
        have hv1 : v ≠ 1 := fun h ↦ notMem_vars_pderiv_of_deg_le_one hQ1_d1 (h ▸ hv)
        fin_cases v <;> first | exact absurd rfl hv0 | exact absurd rfl hv1 | exact Or.inl rfl | exact Or.inr rfl
      · by_cases h0 : eval ![0, 0, y2, y3] Q1 ≠ 0
        · exact ⟨0, h0⟩
        · push_neg at h0
          refine ⟨1, ?_⟩
          have hsp := congrArg (MvPolynomial.eval ![0, 1, y2, y3]) (eq_pderiv_mul_X_add_of_deg_le_one hQ1_d1)
          have hsp0 := congrArg (MvPolynomial.eval ![0, 0, y2, y3]) (eq_pderiv_mul_X_add_of_deg_le_one hQ1_d1)
          simp only [map_add, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
            mul_zero, zero_add, mul_one] at hsp hsp0
          have hc1 : MvPolynomial.eval ![0, 1, y2, y3] (pderiv 1 Q1) = MvPolynomial.eval ![0, 0, y2, y3] (pderiv 1 Q1) :=
            eval_congr_vars fun j hj ↦ by
              have hj1 : j ≠ 1 := fun h ↦ by subst h; exact notMem_vars_pderiv_of_deg_le_one hQ1_d1 hj
              fin_cases j <;> first | exact absurd rfl hj1 | rfl
          have hc0 : MvPolynomial.eval ![0, 1, y2, y3] (evalVarZero 1 Q1) = MvPolynomial.eval ![0, 0, y2, y3] (evalVarZero 1 Q1) :=
            eval_congr_vars fun j hj ↦ by
              have hj1 : j ≠ 1 := fun h ↦ by subst h; exact notMem_vars_evalVarZero 1 Q1 hj
              fin_cases j <;> first | exact absurd rfl hj1 | rfl
          rw [hsp, hc1, hc0, ← hsp0, h0, add_zero]; exact hne
    · push_neg at h1
      have h0 : evalVarZero 1 Q1 ≠ 0 := fun hz ↦ hQ1_ne ((eq_pderiv_mul_X_add_of_deg_le_one hQ1_d1).trans (by rw [h1, hz]; simp))
      refine ⟨evalVarZero 1 Q1, h0, fun v hv ↦ ?_, fun y2 y3 hne ↦ ⟨0, ?_⟩⟩
      · have hv0 : v ≠ 0 := fun h ↦ by
          subst h; obtain ⟨m, hm, hm0⟩ := (mem_vars_iff_mem_support 0).mp hv
          have hnz := mem_support_iff.mp hm; rw [coeff_evalVarZero] at hnz
          split_ifs at hnz with hm1
          · exact notMem_vars_pderiv_of_deg_le_one (hQ 0) ((mem_vars_iff_mem_support 0).mpr ⟨m, mem_support_iff.mpr hnz, hm0⟩)
          · exact absurd rfl hnz
        have hv1 : v ≠ 1 := fun h ↦ by subst h; exact notMem_vars_evalVarZero 1 Q1 hv
        fin_cases v <;> first | exact absurd rfl hv0 | exact absurd rfl hv1 | exact Or.inl rfl | exact Or.inr rfl
      · have hsp0 := congrArg (MvPolynomial.eval ![0, 0, y2, y3]) (eq_pderiv_mul_X_add_of_deg_le_one hQ1_d1)
        simp only [map_add, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add] at hsp0
        rwa [hsp0]
  obtain ⟨Q1c, hQ1c_ne, hQ1c_vars, hQ1c_ex_t⟩ := hQ1c_ex
  have h2var_nonzero : ∀ (F : MvPolynomial (Fin 4) K), F ≠ 0 → (∀ v ∈ F.vars, v = 2 ∨ v = 3) →
      ∀ (a2 a3 : K) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0) (i2 i3 : Fin 2) (hi : i2 ≠ i3),
      ∃ G : MvPolynomial (Fin 2) K, G ≠ 0 ∧
        ∀ p : Fin 2 → K, p 0 ≠ 0 → p 1 ≠ 0 → eval p G ≠ 0 →
          eval ![0, 0, pairVal (s 2) a2 (p i2), pairVal (s 3) a3 (p i3)] F ≠ 0 := by
    intro F hF hFv a2 a3 ha2 ha3 i2 i3 hi
    let d2 := F.degreeOf 2; let d3 := F.degreeOf 3
    let G : MvPolynomial (Fin 2) K :=
      ∑ m ∈ F.support,
        C (F.coeff m * a2 ^ (m 2) * a3 ^ (m 3)) *
          (if s 2 then X i2 ^ (m 2) else X i2 ^ (d2 - m 2)) *
          (if s 3 then X i3 ^ (m 3) else X i3 ^ (d3 - m 3))
    have hG_eval : ∀ p : Fin 2 → K, p 0 ≠ 0 → p 1 ≠ 0 →
        eval p G = (if s 2 then 1 else p i2 ^ d2) * (if s 3 then 1 else p i3 ^ d3) *
          eval ![0, 0, pairVal (s 2) a2 (p i2), pairVal (s 3) a3 (p i3)] F := by
      intro p hp0 hp1
      have hpi2 : p i2 ≠ 0 := by fin_cases i2 <;> assumption
      have hpi3 : p i3 ≠ 0 := by fin_cases i3 <;> assumption
      rw [F.as_sum]
      simp only [G, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m 0 = 0 := by
        by_contra h; exact absurd (hFv 0 ((mem_vars_iff_mem_support 0).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h⟩)) (by decide)
      have hm1 : m 1 = 0 := by
        by_contra h; exact absurd (hFv 1 ((mem_vars_iff_mem_support 1).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h⟩)) (by decide)
      have hm2_le : m 2 ≤ d2 := by
        rw [show d2 = F.degreeOf 2 from rfl, degreeOf_eq_sup]
        exact Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e 2) hm
      have hm3_le : m 3 ≤ d3 := by
        rw [show d3 = F.degreeOf 3 from rfl, degreeOf_eq_sup]
        exact Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e 3) hm
      have hprod_m : (m.prod fun v k ↦ (![0, 0, pairVal (s 2) a2 (p i2), pairVal (s 3) a3 (p i3)] v) ^ k) =
          pairVal (s 2) a2 (p i2) ^ m 2 * pairVal (s 3) a3 (p i3) ^ m 3 := by
        rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ ↦ pow_zero _),
          Fin.prod_univ_four]
        simp [hm0, hm1]
      rw [eval_monomial, hprod_m]
      cases hs2 : s 2 <;> cases hs3 : s 3 <;>
        simp only [pairVal, ↓reduceIte, Bool.false_eq_true, map_mul, eval_C, eval_X, map_pow, mul_pow, div_pow]
      · have h2e : p i2 ^ (d2 - m 2) = p i2 ^ d2 / p i2 ^ m 2 :=
          (eq_div_iff (pow_ne_zero _ hpi2)).mpr (by rw [← pow_add, Nat.sub_add_cancel hm2_le])
        have h3e : p i3 ^ (d3 - m 3) = p i3 ^ d3 / p i3 ^ m 3 :=
          (eq_div_iff (pow_ne_zero _ hpi3)).mpr (by rw [← pow_add, Nat.sub_add_cancel hm3_le])
        rw [h2e, h3e]; field_simp [hpi2, hpi3]
      · have h2e : p i2 ^ (d2 - m 2) = p i2 ^ d2 / p i2 ^ m 2 :=
          (eq_div_iff (pow_ne_zero _ hpi2)).mpr (by rw [← pow_add, Nat.sub_add_cancel hm2_le])
        rw [h2e]; field_simp [hpi2]
      · have h3e : p i3 ^ (d3 - m 3) = p i3 ^ d3 / p i3 ^ m 3 :=
          (eq_div_iff (pow_ne_zero _ hpi3)).mpr (by rw [← pow_add, Nat.sub_add_cancel hm3_le])
        rw [h3e]; field_simp [hpi3]
      · ring
    have hG_ne : G ≠ 0 := by
      have hF_pt : ∃ u v : K, u ≠ 0 ∧ v ≠ 0 ∧ eval ![0, 0, u, v] F ≠ 0 := by
        let F' : MvPolynomial (Fin 4) K := X 2 * X 3 * F
        have hF'_ne : F' ≠ 0 := mul_ne_zero (mul_ne_zero (X_ne_zero 2) (X_ne_zero 3)) hF
        obtain ⟨q, hq⟩ := exists_eval_ne_zero_iff.mpr hF'_ne
        simp only [F', map_mul, eval_X] at hq
        have hq2 : q 2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hq)
        have hq3 : q 3 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hq)
        have hqF : eval q F ≠ 0 := right_ne_zero_of_mul hq
        have heq : eval ![0, 0, q 2, q 3] F = eval q F := eval_congr_vars fun v hv ↦ by
          rcases hFv v hv with rfl | rfl <;> rfl
        exact ⟨q 2, q 3, hq2, hq3, heq.symm ▸ hqF⟩
      obtain ⟨u, v, hu, hv, huv⟩ := hF_pt
      let p2 : K := if s 2 then u / a2 else a2 / u
      let p3 : K := if s 3 then v / a3 else a3 / v
      have hp2 : p2 ≠ 0 := by cases h : s 2 <;> simp [p2, h, div_ne_zero, hu, ha2]
      have hp3 : p3 ≠ 0 := by cases h : s 3 <;> simp [p3, h, div_ne_zero, hv, ha3]
      let p : Fin 2 → K := fun idx ↦ if idx = i2 then p2 else p3
      have hp0 : p 0 ≠ 0 := by dsimp only [p]; split_ifs <;> assumption
      have hp1 : p 1 ≠ 0 := by dsimp only [p]; split_ifs <;> assumption
      have hpi2 : p i2 = p2 := by simp [p]
      have hpi3 : p i3 = p3 := by simp [p, hi.symm]
      have hval2 : pairVal (s 2) a2 p2 = u := by cases h : s 2 <;> simp [pairVal, p2, h] <;> field_simp [ha2, hu]
      have hval3 : pairVal (s 3) a3 p3 = v := by cases h : s 3 <;> simp [pairVal, p3, h] <;> field_simp [ha3, hv]
      intro hG0
      have hev := hG_eval p hp0 hp1
      rw [hG0, map_zero, hpi2, hpi3, hval2, hval3] at hev
      have hb2 : (if s 2 then (1 : K) else p2 ^ d2) ≠ 0 := by cases s 2 <;> simp [hp2]
      have hb3 : (if s 3 then (1 : K) else p3 ^ d3) ≠ 0 := by cases s 3 <;> simp [hp3]
      exact mul_ne_zero (mul_ne_zero hb2 hb3) huv hev.symm
    refine ⟨G, hG_ne, fun p hp0 hp1 hGp hF0 ↦ hGp ?_⟩
    rw [hG_eval p hp0 hp1, hF0, mul_zero]
  obtain ⟨GW, hGW_ne, hGW⟩ := h2var_nonzero W1 hW1_ne hW1_no01 x3 x4 hx3 hx4 1 0 (by decide)
  have hQ1c_2var : ∃ GQ : MvPolynomial (Fin 2) K, GQ ≠ 0 ∧
      ∀ p : Fin 2 → K, p 0 ≠ 0 → p 1 ≠ 0 → eval p GQ ≠ 0 →
        eval ![0, 0, pairVal (s 2) (p 0) L12, pairVal (s 3) (p 1) L11] Q1c ≠ 0 := by
    let c2 : K := if s 2 then L12 else L12⁻¹
    let c3 : K := if s 3 then L11 else L11⁻¹
    have hc2 : c2 ≠ 0 := by cases h : s 2 <;> simp [c2, h, hL12_ne]
    have hc3 : c3 ≠ 0 := by cases h : s 3 <;> simp [c3, h, hL11_ne]
    let GQ : MvPolynomial (Fin 2) K :=
      aeval (![0, 0, C c2 * X 0, C c3 * X 1]) Q1c
    have hGQ_ev : ∀ p : Fin 2 → K,
        MvPolynomial.eval p GQ = MvPolynomial.eval ![0, 0, pairVal (s 2) (p 0) L12, pairVal (s 3) (p 1) L11] Q1c := fun p ↦ by
      have hcomp : ∀ F : MvPolynomial (Fin 4) K,
          MvPolynomial.eval p (aeval (![0, 0, C c2 * X 0, C c3 * X 1]) F) =
            MvPolynomial.eval (fun j : Fin 4 ↦ MvPolynomial.eval p (![0, 0, C c2 * X 0, C c3 * X 1] j)) F := fun F ↦ by
        induction F using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a j ha => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ha]
      rw [show MvPolynomial.eval p GQ = MvPolynomial.eval (fun j : Fin 4 ↦ MvPolynomial.eval p (![0, 0, C c2 * X 0, C c3 * X 1] j)) Q1c from hcomp Q1c]
      refine eval_congr_vars fun v hv ↦ ?_
      rcases hQ1c_vars v hv with rfl | rfl
      · cases h : s 2 <;> simp [c2, h, pairVal, div_eq_mul_inv, mul_comm]
      · cases h : s 3 <;> simp [c3, h, pairVal, div_eq_mul_inv, mul_comm]
    have hGQ_ne : GQ ≠ 0 := by
      obtain ⟨q, hq⟩ := exists_eval_ne_zero_iff.mpr hQ1c_ne
      let p : Fin 2 → K := ![q 2 * c2⁻¹, q 3 * c3⁻¹]
      intro h0
      have h1 := hGQ_ev p
      rw [h0, map_zero] at h1
      have h2 : MvPolynomial.eval ![0, 0, pairVal (s 2) (p 0) L12, pairVal (s 3) (p 1) L11] Q1c = MvPolynomial.eval q Q1c := by
        refine eval_congr_vars fun v hv ↦ ?_
        rcases hQ1c_vars v hv with rfl | rfl
        · cases h : s 2 <;> simp [p, c2, h, pairVal] <;> field_simp [hL12_ne]
        · cases h : s 3 <;> simp [p, c3, h, pairVal] <;> field_simp [hL11_ne]
      rw [h2] at h1; exact hq h1.symm
    exact ⟨GQ, hGQ_ne, fun p _ _ hne ↦ by rwa [← hGQ_ev p]⟩
  obtain ⟨GQ, hGQ_ne, hGQ⟩ := hQ1c_2var
  -- Pick `(x8, x9)` where `X 0 * X 1 * GW * GQ ≠ 0`!
  obtain ⟨p89, hp89⟩ := exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (mul_ne_zero hGW_ne hGQ_ne))
  simp only [map_mul, eval_X] at hp89
  let x8 := p89 0; let x9 := p89 1
  have hx8 : x8 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hp89)
  have hx9 : x9 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp89)
  have hW_89 : eval ![0, 0, pairVal (s 2) x3 x9, pairVal (s 3) x4 x8] W1 ≠ 0 :=
    hGW p89 hx8 hx9 (left_ne_zero_of_mul (right_ne_zero_of_mul hp89))
  have hQ1c_89 : eval ![0, 0, pairVal (s 2) x8 L12, pairVal (s 3) x9 L11] Q1c ≠ 0 :=
    hGQ p89 hx8 hx9 (right_ne_zero_of_mul (right_ne_zero_of_mul hp89))
  -- Now choose `x10 ≠ 0` avoiding the at-most-3 bad values of `t = pairVal (s 1) x2 x10`!
  let y2_3 := pairVal (s 2) x3 x9; let y3_3 := pairVal (s 3) x4 x8
  let y2_5 := pairVal (s 2) x8 L12; let y3_5 := pairVal (s 3) x9 L11
  let a1 : K := eval ![0, 0, y2_3, y3_3] (pderiv 1 Q1)
  let a0 : K := eval ![0, 0, y2_3, y3_3] (evalVarZero 1 Q1)
  let b1 : K := eval ![0, 0, y2_3, y3_3] (pderiv 1 Q0)
  let b0 : K := eval ![0, 0, y2_3, y3_3] (evalVarZero 1 Q0)
  have hQ1_3 : ∀ t : K, eval ![0, t, y2_3, y3_3] Q1 = a1 * t + a0 := fun t ↦ by
    have hQ1_d1 : Q1.degreeOf 1 ≤ 1 := (degreeOf_pderiv_le_self 0 1 Q).trans (hQ 1)
    have hsp := congrArg (MvPolynomial.eval ![0, t, y2_3, y3_3]) (eq_pderiv_mul_X_add_of_deg_le_one hQ1_d1)
    simp only [map_add, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hsp
    have h1 : MvPolynomial.eval ![0, t, y2_3, y3_3] (pderiv 1 Q1) = a1 := eval_congr_vars fun j hj ↦ by
      have hj1 : j ≠ 1 := fun h ↦ by subst h; exact notMem_vars_pderiv_of_deg_le_one hQ1_d1 hj
      fin_cases j <;> first | exact absurd rfl hj1 | rfl
    have h2 : MvPolynomial.eval ![0, t, y2_3, y3_3] (evalVarZero 1 Q1) = a0 := eval_congr_vars fun j hj ↦ by
      have hj1 : j ≠ 1 := fun h ↦ by subst h; exact notMem_vars_evalVarZero 1 Q1 hj
      fin_cases j <;> first | exact absurd rfl hj1 | rfl
    rw [hsp, h1, h2]
  have hQ0_3 : ∀ t : K, eval ![0, t, y2_3, y3_3] Q0 = b1 * t + b0 := fun t ↦ by
    have hQ0_d1 : Q0.degreeOf 1 ≤ 1 := by
      rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
      have hnz := mem_support_iff.mp hm; rw [coeff_evalVarZero] at hnz
      split_ifs at hnz with hm0
      · exact (degreeOf_eq_sup 1 Q ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e 1)
          (mem_support_iff.mpr hnz)).trans (hQ 1)
      · exact absurd rfl hnz
    have hsp := congrArg (MvPolynomial.eval ![0, t, y2_3, y3_3]) (eq_pderiv_mul_X_add_of_deg_le_one hQ0_d1)
    simp only [map_add, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hsp
    have h1 : MvPolynomial.eval ![0, t, y2_3, y3_3] (pderiv 1 Q0) = b1 := eval_congr_vars fun j hj ↦ by
      have hj1 : j ≠ 1 := fun h ↦ by subst h; exact notMem_vars_pderiv_of_deg_le_one hQ0_d1 hj
      fin_cases j <;> first | exact absurd rfl hj1 | rfl
    have h2 : MvPolynomial.eval ![0, t, y2_3, y3_3] (evalVarZero 1 Q0) = b0 := eval_congr_vars fun j hj ↦ by
      have hj1 : j ≠ 1 := fun h ↦ by subst h; exact notMem_vars_evalVarZero 1 Q0 hj
      fin_cases j <;> first | exact absurd rfl hj1 | rfl
    rw [hsp, h1, h2]
  have hdet_ne : a0 * b1 - b0 * a1 ≠ 0 := by
    have h1 : MvPolynomial.eval ![0, 0, y2_3, y3_3] W1 = a0 * b1 - b0 * a1 := by
      dsimp only [W1]
      rw [map_sub, map_mul, map_mul, hQ1_3 0, hQ0_3 0]
      simp only [mul_zero, zero_add]
      rfl
    rwa [h1] at hW_89
  let c1 : K := eval ![0, 0, y2_5, y3_5] (pderiv 1 Q1)
  let c0 : K := eval ![0, 0, y2_5, y3_5] (evalVarZero 1 Q1)
  have hQ1_5 : ∀ u : K, eval ![0, u, y2_5, y3_5] Q1 = c1 * u + c0 := fun u ↦ by
    have hQ1_d1 : Q1.degreeOf 1 ≤ 1 := (degreeOf_pderiv_le_self 0 1 Q).trans (hQ 1)
    have hsp := congrArg (MvPolynomial.eval ![0, u, y2_5, y3_5]) (eq_pderiv_mul_X_add_of_deg_le_one hQ1_d1)
    simp only [map_add, map_mul, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hsp
    have h1 : MvPolynomial.eval ![0, u, y2_5, y3_5] (pderiv 1 Q1) = c1 := eval_congr_vars fun j hj ↦ by
      have hj1 : j ≠ 1 := fun h ↦ by subst h; exact notMem_vars_pderiv_of_deg_le_one hQ1_d1 hj
      fin_cases j <;> first | exact absurd rfl hj1 | rfl
    have h2 : MvPolynomial.eval ![0, u, y2_5, y3_5] (evalVarZero 1 Q1) = c0 := eval_congr_vars fun j hj ↦ by
      have hj1 : j ≠ 1 := fun h ↦ by subst h; exact notMem_vars_evalVarZero 1 Q1 hj
      fin_cases j <;> first | exact absurd rfl hj1 | rfl
    rw [hsp, h1, h2]
  have hc10_ne : c1 ≠ 0 ∨ c0 ≠ 0 := by
    obtain ⟨t0, ht0⟩ := hQ1c_ex_t y2_5 y3_5 hQ1c_89
    rw [hQ1_5 t0] at ht0
    by_contra h; push_neg at h; rw [h.1, h.2] at ht0; simp at ht0
  -- The polynomial `H(t) := t * (a1*t+a0) * (b1*t+b0) * (c1*N(t) + c0*D(t))` is NONZERO!
  -- Here `L14(t) = N(t)/D(t)` where:
  --   if `s 0 = true`:  `L14 = -(b1*t+b0) / (x0*(a1*t+a0))`
  --   if `s 0 = false`: `L14 = -x0*(a1*t+a0) / (b1*t+b0)`
  -- And `u(t) = pairVal (s 1) x5 L14`:
  --   if `s 1 = true`:  `u(t) = x5 * L14`
  --   if `s 1 = false`: `u(t) = x5 / L14`
  -- Since `t ↦ -(b1*t+b0)/(a1*t+a0)` has nonzero determinant `a0*b1 - b0*a1`, the numerator of `c1*u(t) + c0`
  -- is a nonzero linear polynomial in `t`!
  have ht_ex : ∃ t : K, t ≠ 0 ∧ a1 * t + a0 ≠ 0 ∧ b1 * t + b0 ≠ 0 ∧
      let r14 := -(b1 * t + b0) / (a1 * t + a0)
      let l14 := if s 0 then r14 / x0 else x0 / r14
      c1 * pairVal (s 1) x5 l14 + c0 ≠ 0 := by
    classical
    let pA : Polynomial K := Polynomial.C a1 * Polynomial.X + Polynomial.C a0
    let pB : Polynomial K := Polynomial.C b1 * Polynomial.X + Polynomial.C b0
    have hpA_ne : pA ≠ 0 := fun h ↦ hdet_ne (by
      have c1' := congrArg (fun p : Polynomial K ↦ p.coeff 1) h
      have c0' := congrArg (fun p : Polynomial K ↦ p.coeff 0) h
      simp [pA] at c1' c0'; rw [c1', c0']; ring)
    have hpB_ne : pB ≠ 0 := fun h ↦ hdet_ne (by
      have c1' := congrArg (fun p : Polynomial K ↦ p.coeff 1) h
      have c0' := congrArg (fun p : Polynomial K ↦ p.coeff 0) h
      simp [pB] at c1' c0'; rw [c1', c0']; ring)
    -- Form the numerator polynomial `pC` of `c1 * pairVal (s 1) x5 l14 + c0`!
    let pNum : Polynomial K :=
      if s 0 = s 1 then Polynomial.C (-x5) * pB else Polynomial.C (-x0 * x5) * pA
    let pDen : Polynomial K :=
      if s 0 = s 1 then Polynomial.C x0 * pA else pB
    -- Check:
    --   (T, T): l14 = -pB/(x0*pA), u = x5*l14 = -x5*pB / (x0*pA)
    --   (F, F): l14 = -x0*pA/pB,   u = x5/l14 = -x5*pB / (x0*pA)
    --   (T, F): l14 = -pB/(x0*pA), u = x5/l14 = -x0*x5*pA / pB
    --   (F, T): l14 = -x0*pA/pB,   u = x5*l14 = -x0*x5*pA / pB
    -- In ALL 4 cases, `pairVal (s 1) x5 l14 = pNum.eval t / pDen.eval t`!
    let pC : Polynomial K := Polynomial.C c1 * pNum + Polynomial.C c0 * pDen
    have hpC_ne : pC ≠ 0 := by
      intro h0
      have hpA1 : pA.coeff 1 = a1 := by simp [pA]
      have hpA0 : pA.coeff 0 = a0 := by simp [pA]
      have hpB1 : pB.coeff 1 = b1 := by simp [pB]
      have hpB0 : pB.coeff 0 = b0 := by simp [pB]
      have h1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
      have h0' := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
      by_cases hss : s 0 = s 1
      · simp only [pC, pNum, pDen, hss, ↓reduceIte, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_zero, hpA1, hpA0, hpB1, hpB0] at h1 h0'
        have hd1 : (c1 * (-x5)) * (a0 * b1 - b0 * a1) = 0 := by linear_combination a0 * h1 - a1 * h0'
        have hd0 : (c0 * x0) * (a0 * b1 - b0 * a1) = 0 := by linear_combination b1 * h0' - b0 * h1
        have hc10 : c1 = 0 := by
          have := (mul_eq_zero.mp hd1).resolve_right hdet_ne
          exact (mul_eq_zero.mp this).resolve_right (neg_ne_zero.mpr hx5)
        have hc00 : c0 = 0 := by
          have := (mul_eq_zero.mp hd0).resolve_right hdet_ne
          exact (mul_eq_zero.mp this).resolve_right hx0
        exact hc10_ne.elim (fun h ↦ h hc10) (fun h ↦ h hc00)
      · simp only [pC, pNum, pDen, hss, ↓reduceIte, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_zero, hpA1, hpA0, hpB1, hpB0] at h1 h0'
        have hd1 : (c1 * (-x0 * x5)) * (a0 * b1 - b0 * a1) = 0 := by linear_combination b1 * h0' - b0 * h1
        have hd0 : c0 * (a0 * b1 - b0 * a1) = 0 := by linear_combination a0 * h1 - a1 * h0'
        have hc10 : c1 = 0 := by
          have := (mul_eq_zero.mp hd1).resolve_right hdet_ne
          exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (neg_ne_zero.mpr hx0) hx5)
        have hc00 : c0 = 0 := (mul_eq_zero.mp hd0).resolve_right hdet_ne
        exact hc10_ne.elim (fun h ↦ h hc10) (fun h ↦ h hc00)
    let pAll : Polynomial K := Polynomial.X * pA * pB * pC
    have hpAll_ne : pAll ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hpA_ne) hpB_ne) hpC_ne
    obtain ⟨t, ht_notmem⟩ := Infinite.exists_notMem_finset pAll.roots.toFinset
    have ht : pAll.eval t ≠ 0 := by
      intro hroot
      exact ht_notmem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpAll_ne).mpr hroot))
    simp only [pAll, Polynomial.eval_mul, Polynomial.eval_X] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht))
    have htA : a1 * t + a0 ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ht))
      simpa [pA] using this
    have htB : b1 * t + b0 ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
      simpa [pB] using this
    have htC : pC.eval t ≠ 0 := right_ne_zero_of_mul ht
    refine ⟨t, ht0, htA, htB, ?_⟩
    dsimp only
    intro hzero
    exact htC (by
      dsimp only [pC, pNum, pDen]
      have htA' : t * a1 + a0 ≠ 0 := by rwa [mul_comm]
      have hntB : -(b1 * t + b0) ≠ 0 := neg_ne_zero.mpr htB
      have hr14_ne : -(b1 * t + b0) / (a1 * t + a0) ≠ 0 := div_ne_zero hntB htA
      have hlF_ne : x0 / (-(b1 * t + b0) / (a1 * t + a0)) ≠ 0 := div_ne_zero hx0 hr14_ne
      have hlT_ne : -(b1 * t + b0) / (a1 * t + a0) / x0 ≠ 0 := div_ne_zero hr14_ne hx0
      cases hs0 : s 0 <;> cases hs1 : s 1 <;>
        simp only [hs0, hs1, pairVal, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, pA, pB] at hzero ⊢
      · field_simp [hx0, htA, htA', htB, hntB, hr14_ne, hlF_ne, hlT_ne] at hzero; linear_combination hzero
      · field_simp [hx0, htA, htA', htB, hntB, hr14_ne, hlF_ne, hlT_ne] at hzero; linear_combination hzero
      · field_simp [hx0, htA, htA', htB, hntB, hr14_ne, hlF_ne, hlT_ne] at hzero; linear_combination hzero
      · field_simp [hx0, htA, htA', htB, hntB, hr14_ne, hlF_ne, hlT_ne] at hzero; linear_combination hzero)
  obtain ⟨t, ht0, htA, htB, ht5⟩ := ht_ex
  let x10 : K := if s 1 then t / x2 else x2 / t
  have hx10 : x10 ≠ 0 := by cases h : s 1 <;> simp [x10, h, div_ne_zero, ht0, hx2]
  have hy1_3 : pairVal (s 1) x2 x10 = t := by
    cases h : s 1 <;> simp [pairVal, x10, h] <;> field_simp [hx2, ht0]
  -- Assemble `z = ![x0, 0, x2, x3, x4, x5, x6, x7, x8, x9, x10]` and apply `eval_cross_zero_one`!
  let z : Fin 11 → K := ![x0, 0, x2, x3, x4, x5, x6, x7, x8, x9, x10]
  -- Compute slope and solve on `C0, C1, C2, C3`!
  have hlow_slope_solve : ∀ (v : Fin 8 → K), v 0 ≠ 0 → v 4 ≠ 0 → v 5 ≠ 0 → v 6 ≠ 0 →
      let y1 := pairVal (s 1) (v 1) (v 6)
      let y2 := pairVal (s 2) (v 2) (v 5)
      let y3 := pairVal (s 3) (v 3) (v 4)
      eval ![0, y1, y2, y3] Q0 ≠ 0 → eval ![0, y1, y2, y3] Q1 ≠ 0 →
      slope (evalP P) v ≠ 0 ∧
      solve (evalP P) v =
        let r := -eval ![0, y1, y2, y3] Q0 / eval ![0, y1, y2, y3] Q1
        if s 0 then r / v 0 else v 0 / r := by
    intro v hv0 hv4 hv5 hv6 y1 y2 y3 hq0 hq1
    have h0 := heval_P (update v 7 0) (by simpa using hv4) (by simpa using hv5) (by simpa using hv6)
    have h1 := heval_P (update v 7 1) (by simpa using hv4) (by simpa using hv5) (by simpa using hv6)
    have hB1_ne : (if s 1 then (1 : K) else v 6) ≠ 0 := by cases s 1 <;> simp [hv6]
    have hB2_ne : (if s 2 then (1 : K) else v 5) ≠ 0 := by cases s 2 <;> simp [hv5]
    have hB3_ne : (if s 3 then (1 : K) else v 4) ≠ 0 := by cases s 3 <;> simp [hv4]
    have hB123_ne : (if s 1 then (1 : K) else v 6) * (if s 2 then 1 else v 5) * (if s 3 then 1 else v 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hB1_ne hB2_ne) hB3_ne
    have hsl : slope (evalP P) v =
        ((if s 1 then 1 else v 6) * (if s 2 then 1 else v 5) * (if s 3 then 1 else v 4)) *
        (if s 0 then eval ![0, y1, y2, y3] Q1 * v 0 else eval ![0, y1, y2, y3] Q0) := by
      rw [slope, h1, h0]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (1 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (3 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (4 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (5 : Fin 8) ≠ 7),
        Function.update_of_ne (by decide : (6 : Fin 8) ≠ 7)]
      cases hs0 : s 0 <;> simp only [↓reduceIte, Bool.false_eq_true, y1, y2, y3] <;> ring
    have hsl_ne : slope (evalP P) v ≠ 0 := by
      rw [hsl]; refine mul_ne_zero hB123_ne ?_
      cases hs0 : s 0 <;> simp [hq0, hq1, hv0]
    refine ⟨hsl_ne, ?_⟩
    rw [solve, hsl, h0]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 8) ≠ 7),
      Function.update_of_ne (by decide : (1 : Fin 8) ≠ 7),
      Function.update_of_ne (by decide : (2 : Fin 8) ≠ 7),
      Function.update_of_ne (by decide : (3 : Fin 8) ≠ 7),
      Function.update_of_ne (by decide : (4 : Fin 8) ≠ 7),
      Function.update_of_ne (by decide : (5 : Fin 8) ≠ 7),
      Function.update_of_ne (by decide : (6 : Fin 8) ≠ 7)]
    have hnq0 : -eval ![0, y1, y2, y3] Q0 ≠ 0 := neg_ne_zero.mpr hq0
    have hr_ne : -eval ![0, y1, y2, y3] Q0 / eval ![0, y1, y2, y3] Q1 ≠ 0 := div_ne_zero hnq0 hq1
    cases hs0 : s 0 <;> simp only [↓reduceIte, Bool.false_eq_true, mul_zero,
      zero_add, add_zero, mul_one, y1, y2, y3]
    · field_simp [hB1_ne, hB2_ne, hB3_ne, hB123_ne, hq0, hnq0, hq1, hv0, hr_ne]
    · field_simp [hB1_ne, hB2_ne, hB3_ne, hB123_ne, hq0, hnq0, hq1, hv0, hr_ne]
  have hpv0 : ∀ (b : Bool) (c : K), pairVal b 0 c = 0 := fun b c ↦ by cases b <;> simp [pairVal]
  have hL0 := hlow_slope_solve ((initialOfCoords z).lowerFace 0)
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, hx0])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, hx5])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, hx6])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, hx8])
    (by simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, hpv0] using h0_q0)
    (by simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, hpv0] using h0_q1)
  have hL1 := hlow_slope_solve ((initialOfCoords z).lowerFace 1)
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, hx0])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, hx5])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, hx7])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, hx9])
    (by simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, hpv0] using h1_q0)
    (by simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, hpv0] using h1_q1)
  have hL2 := hlow_slope_solve ((initialOfCoords z).lowerFace 2)
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, face, hx0])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, face, hx6])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, face, hx7])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, face, hx10])
    (by simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, face, hpv0] using h2_q0)
    (by simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, face, hpv0] using h2_q1)
  have hL3 := hlow_slope_solve ((initialOfCoords z).lowerFace 3)
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, hx0])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, hx8])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, hx9])
    (by simp [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, hx10])
    (by simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, hy1_3, y2_3, y3_3, hQ0_3] using htB)
    (by simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, hy1_3, y2_3, y3_3, hQ1_3] using htA)
  have hlow_all : ∀ ℓ : Fin 4, slope (evalP P) ((initialOfCoords z).lowerFace ℓ) ≠ 0 := by
    intro ℓ; fin_cases ℓ
    · exact hL0.1
    · exact hL1.1
    · exact hL2.1
    · exact hL3.1
  have hcross := eval_cross_zero_one hMA hGA z hlow_all
  -- Identify `solve` on `C0, C1, C2, C3` with `L11, L12, L13, L14`!
  have hs0_eq : solve (evalP P) ((initialOfCoords z).lowerFace 0) = L11 := by
    simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₃, face, hpv0, L11, R] using hL0.2
  have hs1_eq : solve (evalP P) ((initialOfCoords z).lowerFace 1) = L12 := by
    simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₂₄, face, hpv0, L12, R] using hL1.2
  have hs2_eq : solve (evalP P) ((initialOfCoords z).lowerFace 2) = L13 := by
    simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₁₃₄, face, hpv0, L13, R] using hL2.2
  let r14 := -(b1 * t + b0) / (a1 * t + a0)
  let L14 : K := if s 0 then r14 / x0 else x0 / r14
  have hs3_eq : solve (evalP P) ((initialOfCoords z).lowerFace 3) = L14 := by
    simpa [z, initialOfCoords, Initial.lowerFace, Initial.faceLower₂₃₄, face, hy1_3, y2_3, y3_3,
      hQ0_3, hQ1_3, L14, r14] using hL3.2
  have hL14_ne : L14 ≠ 0 := by
    have hr14 : r14 ≠ 0 := div_ne_zero (neg_ne_zero.mpr htB) htA
    cases h : s 0 <;> simp [L14, h, div_ne_zero, hr14, hx0]
  -- Evaluate `C4 = upperFace 0` and `C5 = upperFace 1` via `heval_P`!
  have hs0' : (initialOfCoords z).x₁₂₃ (evalP P) = L11 := hs0_eq
  have hs1' : (initialOfCoords z).x₁₂₄ (evalP P) = L12 := hs1_eq
  have hs2' : (initialOfCoords z).x₁₃₄ (evalP P) = L13 := hs2_eq
  have hs3' : (initialOfCoords z).x₂₃₄ (evalP P) = L14 := hs3_eq
  have hv4_eq : (initialOfCoords z).upperFace (evalP P) 0 = ![0, x5, x6, x7, L11, L12, L13, 0] := by
    ext j; fin_cases j <;>
      (simp only [Initial.upperFace, Initial.faceUpper₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, face, hs0', hs1', hs2'];
       simp [initialOfCoords, z])
  have hv5_eq : (initialOfCoords z).upperFace (evalP P) 1 = ![x2, x5, x8, x9, L11, L12, L14, 0] := by
    ext j; fin_cases j <;>
      (simp only [Initial.upperFace, Initial.faceUpper₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, face, hs0', hs1', hs3'];
       simp [initialOfCoords, z])
  rw [hv4_eq, hv5_eq] at hcross
  have h4_0 := heval_P (update ![0, x5, x6, x7, L11, L12, L13, 0] 7 0) (by simp [hL11_ne]) (by simp [hL12_ne]) (by simp [hL13_ne])
  have h4_1 := heval_P (update ![0, x5, x6, x7, L11, L12, L13, 0] 7 1) (by simp [hL11_ne]) (by simp [hL12_ne]) (by simp [hL13_ne])
  have h5_0 := heval_P (update ![x2, x5, x8, x9, L11, L12, L14, 0] 7 0) (by simp [hL11_ne]) (by simp [hL12_ne]) (by simp [hL14_ne])
  have h5_1 := heval_P (update ![x2, x5, x8, x9, L11, L12, L14, 0] 7 1) (by simp [hL11_ne]) (by simp [hL12_ne]) (by simp [hL14_ne])
  have hB4_ne : (if s 1 then (1 : K) else L13) * (if s 2 then 1 else L12) * (if s 3 then 1 else L11) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · cases s 1 <;> simp [hL13_ne]
    · cases s 2 <;> simp [hL12_ne]
    · cases s 3 <;> simp [hL11_ne]
  have hB5_ne : (if s 1 then (1 : K) else L14) * (if s 2 then 1 else L12) * (if s 3 then 1 else L11) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · cases s 1 <;> simp [hL14_ne]
    · cases s 2 <;> simp [hL12_ne]
    · cases s 3 <;> simp [hL11_ne]
  have hQ1_C5_ne : eval ![0, pairVal (s 1) x5 L14, pairVal (s 2) x8 L12, pairVal (s 3) x9 L11] Q1 ≠ 0 := by
    rw [show pairVal (s 2) x8 L12 = y2_5 from rfl, show pairVal (s 3) x9 L11 = y3_5 from rfl, hQ1_5]
    exact ht5
  rw [slope, slope, h4_0, h4_1, h5_0, h5_1] at hcross
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 8) ≠ 7),
    Function.update_of_ne (by decide : (1 : Fin 8) ≠ 7),
    Function.update_of_ne (by decide : (2 : Fin 8) ≠ 7),
    Function.update_of_ne (by decide : (3 : Fin 8) ≠ 7),
    Function.update_of_ne (by decide : (4 : Fin 8) ≠ 7),
    Function.update_of_ne (by decide : (5 : Fin 8) ≠ 7),
    Function.update_of_ne (by decide : (6 : Fin 8) ≠ 7),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcross
  have hmul : ((if s 1 then (1 : K) else L14) * (if s 2 then 1 else L12) * (if s 3 then 1 else L11)) *
      (eval ![0, pairVal (s 1) x5 L14, pairVal (s 2) x8 L12, pairVal (s 3) x9 L11] Q1 * x2) *
      ((if s 1 then (1 : K) else L13) * (if s 2 then 1 else L12) * (if s 3 then 1 else L11)) *
      eval ![0, pairVal (s 1) x5 L13, pairVal (s 2) x6 L12, pairVal (s 3) x7 L11] Q0 = 0 := by
    cases hs0 : s 0 <;> simp only [hs0, ↓reduceIte, Bool.false_eq_true, zero_mul, mul_zero,
      zero_add, add_zero, mul_one, sub_self, sub_zero] at hcross
    · linear_combination -hcross
    · linear_combination hcross
  exact (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero (mul_ne_zero hB5_ne (mul_ne_zero hQ1_C5_ne hx2)) hB4_ne)

end

end IntegrableSystems.CubeType.O2DirectPhase2
