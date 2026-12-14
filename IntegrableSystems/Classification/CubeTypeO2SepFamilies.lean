module

public import IntegrableSystems.Classification.CubeTypeO2ProdMerge
public import IntegrableSystems.Classification.CubeTypeU0SeparateMain
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Cross-family separation for the irreducible full-support list

Notes `docs/conjectures/o2-mixed-content-cover.md` §15; blueprint `thm:o2e_families`.

Invariants used: the pair ranks (`PairRankLE`, invariant under declared equivalence through
`mobEquiv_of_u0DeclEquiv`), the vanishing of every level twist on `X₁ = X₃, X₄ = X₆`
(`not_u0DeclEquiv_sBKPγ_of_eval`), and the branch kind of the degree-`≤ 2` families
(`u0Kind_eq_of_u0DeclEquiv`).

* `pairRankLE_iff_of_u0DeclEquiv`: pair-rank bounds are declared invariants.
* `pairRankLE_two_binomialPoly`, `pairRankLE_two_prodPoly`: binomials and `∏X − κ` have all pair
  ranks `≤ 2` (each monomial contributes to one pair coefficient).
* `not_u0DeclEquiv_miwa_binomialPoly`, `not_u0DeclEquiv_edge_binomialPoly` (and the `prodPoly`
  versions): no translated Miwa form and no edge quadric is declared equivalent to a binomial or to
  `∏X − κ`.
* `not_u0DeclEquiv_sBKPγ_u0Family`: no level twist is declared equivalent to a member of the three
  degree-`≤ 2` families.

Not claimed: affine rules versus binomials (both have pair ranks `≤ 2`), the guarded sector, O2.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SepFamilies

open Function Finset MvPolynomial
open O2MainConditional QuarticBinomials O2ListLevelTwist O2SepLevelTwist O2SepQuartic

noncomputable section

variable {K : Type*} [Field K]

/-- **Pair-rank bounds are declared invariants** (infinite field). -/
theorem pairRankLE_iff_of_u0DeclEquiv [Infinite K] {P P' : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) (hP' : PolyMA P') (h : U0DeclEquiv (evalP P) (evalP P')) (n : ℕ) :
    PairRankLE n P ↔ PairRankLE n P' :=
  (mobEquiv_of_u0DeclEquiv hP hP' h).pairRankLE_iff hP n

/-! ## Pair coefficients of squarefree monomials -/

theorem bsZ_prod (i : Fin 8) (S : Finset (Fin 8)) :
    bsZ i (∏ k ∈ S, X k : MvPolynomial (Fin 8) K) = if i ∈ S then 0 else ∏ k ∈ S, X k := by
  unfold bsZ
  rw [map_prod]
  split_ifs with h
  · exact prod_eq_zero h (by simp)
  · exact prod_congr rfl fun k hk ↦ by
      have : k ≠ i := fun e ↦ h (e ▸ hk)
      simp [update_of_ne this]

theorem bsDiff_prod (i : Fin 8) (S : Finset (Fin 8)) :
    bsDiff i (∏ k ∈ S, X k : MvPolynomial (Fin 8) K) =
      if i ∈ S then ∏ k ∈ S.erase i, X k else 0 := by
  unfold bsDiff
  rw [map_prod, map_prod]
  have hr : ∀ c : MvPolynomial (Fin 8) K,
      ∏ k ∈ S.erase i, aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i c)
        (X k : MvPolynomial (Fin 8) K) = ∏ k ∈ S.erase i, (X k : MvPolynomial (Fin 8) K) :=
      fun c ↦ prod_congr rfl fun k hk ↦ by
    simp [update_of_ne (ne_of_mem_erase hk)]
  split_ifs with h
  · rw [← mul_prod_erase S _ h, ← mul_prod_erase S _ h, hr, hr]
    simp
  · rw [sub_eq_zero]
    refine prod_congr rfl fun k hk ↦ ?_
    have : k ≠ i := fun e ↦ h (e ▸ hk)
    simp [update_of_ne this]

/-- Every pair coefficient of a squarefree monomial is `0` or the monomial with `i, j` removed. -/
theorem pairCoeff_prod_mem {i j : Fin 8} (hij : i ≠ j) (S : Finset (Fin 8)) (n : Fin 4) :
    pairCoeff i j (∏ k ∈ S, X k : MvPolynomial (Fin 8) K) n ∈
      Submodule.span K {∏ k ∈ (S.erase j).erase i, (X k : MvPolynomial (Fin 8) K)} := by
  have hm : (∏ k ∈ (S.erase j).erase i, (X k : MvPolynomial (Fin 8) K)) ∈
      Submodule.span K {∏ k ∈ (S.erase j).erase i, (X k : MvPolynomial (Fin 8) K)} :=
    Submodule.subset_span rfl
  have hj' : ∀ T : Finset (Fin 8), i ∈ T.erase j ↔ i ∈ T := fun T ↦ by
    simp [mem_erase, hij]
  have z1 : ∀ l : Fin 8, bsZ l (0 : MvPolynomial (Fin 8) K) = 0 := fun l ↦ map_zero _
  have z2 : ∀ l : Fin 8, bsDiff l (0 : MvPolynomial (Fin 8) K) = 0 := fun l ↦ by
    simp [bsDiff]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
  fin_cases n <;>
  simp [pairCoeff, bsZ_prod, bsDiff_prod, hi, hj, hj', erase_eq_of_notMem, hm, z1, z2,
    Submodule.zero_mem]

private theorem pairCoeff_sub (i j : Fin 8) (A B : MvPolynomial (Fin 8) K) (n : Fin 4) :
    pairCoeff i j (A - B) n = pairCoeff i j A n - pairCoeff i j B n := by
  fin_cases n <;> simp [pairCoeff, bsZ, bsDiff, map_sub] <;> ring

private theorem pairCoeff_C_mul (i j : Fin 8) (c : K) (A : MvPolynomial (Fin 8) K) (n : Fin 4) :
    pairCoeff i j (C c * A) n = C c * pairCoeff i j A n := by
  fin_cases n <;> simp [pairCoeff, bsZ, bsDiff, map_mul, aeval_C] <;> ring

/-- A difference of two scaled squarefree monomials has every pair rank `≤ 2`. -/
theorem pairRankLE_two_binom (S T : Finset (Fin 8)) (κ : K) :
    PairRankLE 2 ((∏ k ∈ S, X k) - C κ * ∏ k ∈ T, X k : MvPolynomial (Fin 8) K) := by
  intro i j hij
  let w : Fin 2 → MvPolynomial (Fin 8) K :=
    ![∏ k ∈ (S.erase j).erase i, X k, ∏ k ∈ (T.erase j).erase i, X k]
  have h0 : Submodule.span K {w 0} ≤ Submodule.span K (Set.range w) :=
    Submodule.span_mono (by simp)
  have h1 : Submodule.span K {w 1} ≤ Submodule.span K (Set.range w) :=
    Submodule.span_mono (by simp)
  have hmem : ∀ n, pairCoeff i j ((∏ k ∈ S, X k) - C κ * ∏ k ∈ T, X k) n ∈
      Submodule.span K (Set.range w) := fun n ↦ by
    rw [pairCoeff_sub, pairCoeff_C_mul]
    refine Submodule.sub_mem _ (h0 (pairCoeff_prod_mem hij S n)) ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (h1 (pairCoeff_prod_mem hij T n))
  haveI : Module.Finite K (Submodule.span K (Set.range w)) :=
    Module.Finite.span_of_finite K (Set.finite_range w)
  exact (Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem))).trans
    (by simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card w)

theorem pairRankLE_two_binomialPoly (i : Fin 35) (κ : K) :
    PairRankLE 2 (binomialPoly i κ) := pairRankLE_two_binom _ _ κ

theorem pairRankLE_two_prodPoly (κ : K) : PairRankLE 2 (prodPoly κ) := by
  have e : prodPoly κ = (∏ k ∈ univ, X k) - C κ * ∏ k ∈ (∅ : Finset (Fin 8)), X k := by
    simp [prodPoly]
  rw [e]; exact pairRankLE_two_binom _ _ κ

/-! ## Miwa and edge quadrics versus binomials and `∏ X − κ` -/

/-- A translated Miwa form does not have all pair ranks `≤ 2`. -/
theorem not_pairRankLE_two_miwa {R : MvPolynomial (Fin 8) K} (h : U0Family .miwa R) :
    ¬ PairRankLE 2 R := by
  have hR := U0Family.polyMA h
  obtain ⟨t, a, b, ha, hb, rfl⟩ := h
  have hM : PolyMA (u0MiwaPoly a b) := by
    have := polyMA_cubePull (u0Transl t (u0MiwaPoly a b)) (fun _ ↦ (1, -t, 0, 1))
    rwa [← u0Transl_eq_cubePull hR, u0Transl_neg_u0Transl] at this
  intro hr
  exact not_pairRankLE_two_u0MiwaPoly ha hb
    (((mobEquiv_u0Transl hM t).pairRankLE_iff hM 2).mpr hr)

/-- An edge quadric does not have all pair ranks `≤ 2`. -/
theorem not_pairRankLE_two_edge {R : MvPolynomial (Fin 8) K} (h : U0Family .edge R) :
    ¬ PairRankLE 2 R := by
  obtain ⟨κ, a, b, c, hκ, ha, hb, rfl⟩ := h
  have hE : PolyMA (u0EdgeQuad a b c) := polyMA_u0EdgeQuad a b c
  intro hr
  have h2 := ((mobEquiv_C_mul hE hκ).pairRankLE_iff hE 2).mpr hr
  exact not_pairRankLE_three_u0EdgeQuad ha hb c fun i j hij ↦ (h2 i j hij).trans (by norm_num)

/-- **No translated Miwa form or edge quadric is declared equivalent to a polynomial with all pair
ranks `≤ 2`** (binomials, `∏ X − κ`, affine rules). -/
theorem not_u0DeclEquiv_of_pairRankLE_two [Infinite K] {k : U0Kind} (hk : k ≠ .affine)
    {R P : MvPolynomial (Fin 8) K} (hR : U0Family k R) (hP : PolyMA P) (h2 : PairRankLE 2 P) :
    ¬ U0DeclEquiv (evalP R) (evalP P) := by
  intro h
  have := (pairRankLE_iff_of_u0DeclEquiv hR.polyMA hP h 2).mpr h2
  cases k with
  | affine => exact hk rfl
  | miwa => exact not_pairRankLE_two_miwa hR this
  | edge => exact not_pairRankLE_two_edge hR this

theorem not_u0DeclEquiv_u0Family_binomialPoly [Infinite K] {k : U0Kind} (hk : k ≠ .affine)
    {R : MvPolynomial (Fin 8) K} (hR : U0Family k R) (i : Fin 35) (κ : K) :
    ¬ U0DeclEquiv (evalP R) (evalP (binomialPoly i κ)) :=
  not_u0DeclEquiv_of_pairRankLE_two hk hR (polyMA_binomialPoly i κ) (pairRankLE_two_binomialPoly i κ)

theorem not_u0DeclEquiv_u0Family_prodPoly [Infinite K] {k : U0Kind} (hk : k ≠ .affine)
    {R : MvPolynomial (Fin 8) K} (hR : U0Family k R) (κ : K) :
    ¬ U0DeclEquiv (evalP R) (evalP (prodPoly κ)) :=
  not_u0DeclEquiv_of_pairRankLE_two hk hR (O2ProdMerge.polyMA_prodPoly κ) (pairRankLE_two_prodPoly κ)

/-! ## Level twists versus the degree-`≤ 2` families -/

/-- Every member of the three degree-`≤ 2` families is nonzero somewhere on `X₁ = X₃, X₄ = X₆`. -/
theorem exists_slice_ne_zero_u0Family [CharZero K] {k : U0Kind} {R : MvPolynomial (Fin 8) K}
    (hR : U0Family k R) : ∃ x : Fin 8 → K, x 1 = x 3 ∧ x 4 = x 6 ∧ eval x R ≠ 0 := by
  cases k with
  | affine =>
    obtain ⟨hd, -, hb⟩ := hR
    set β : Fin 8 → K := fun i ↦ R.coeff (Finsupp.single i 1)
    have eR : R = C (R.coeff 0) + linPoly β := eq_C_add_sum_of_totalDegree_le_one hd
    have h0 : β 0 ≠ 0 := hb 0
    refine ⟨Function.update 0 0 ((1 - R.coeff 0) / β 0), by simp, by simp, ?_⟩
    have e : ∀ x : Fin 8 → K, eval x R = R.coeff 0 + eval x (linPoly β) := fun x ↦ by
      conv_lhs => rw [eR]
      rw [map_add, eval_C]
    rw [e]
    have hl := congrFun (evalP_linPoly (K := K) β)
      (Function.update 0 0 ((1 - R.coeff 0) / β 0))
    simp only [evalP] at hl
    rw [hl]
    simp only [linear, Fin.sum_univ_eight]
    simp
    field_simp
    ring_nf
    exact one_ne_zero
  | miwa =>
    obtain ⟨t, a, b, ha, hb, rfl⟩ := hR
    refine ⟨fun i ↦ if i = 0 ∨ i = 7 then 1 - t else -t, by simp, by simp, ?_⟩
    have := evalP_u0Transl t (u0MiwaPoly a b) (fun i ↦ if i = 0 ∨ i = 7 then 1 - t else -t)
    simp only [evalP] at this
    rw [this]
    simp [u0MiwaPoly, ha]
  | edge =>
    obtain ⟨κ, a, b, c, hκ, ha, hb, rfl⟩ := hR
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    by_cases h1 : a * b + (a + b) * c = 0
    · refine ⟨fun i ↦ if i = 0 ∨ i = 7 then 2 else 0, by simp, by simp, ?_⟩
      simp [u0EdgeQuad, hκ]
      intro h
      apply hab
      linear_combination h / 2 - h1
    · refine ⟨fun i ↦ if i = 0 ∨ i = 7 then 1 else 0, by simp, by simp, ?_⟩
      simp [u0EdgeQuad, hκ]
      intro h
      exact h1 (by linear_combination h)

/-- **No level twist is declared equivalent to a member of the degree-`≤ 2` families.** -/
theorem not_u0DeclEquiv_sBKPγ_u0Family [CharZero K] {γ : K × K × K × K} (hγ : gdet γ ≠ 0)
    {k : U0Kind} {R : MvPolynomial (Fin 8) K} (hR : U0Family k R) :
    ¬ U0DeclEquiv (evalP (sBKPγ γ)) (evalP R) := by
  obtain ⟨x, h13, h46, hx⟩ := exists_slice_ne_zero_u0Family hR
  exact not_u0DeclEquiv_sBKPγ_of_eval hγ h13 h46 hx

end

end IntegrableSystems.CubeType.O2SepFamilies
