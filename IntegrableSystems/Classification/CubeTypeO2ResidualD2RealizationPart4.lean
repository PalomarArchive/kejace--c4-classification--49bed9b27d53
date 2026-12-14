module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2RealizationPart3

/-!
# Outer-edge Möbius bridges and middle-edge rigidity

Part 4 of `CubeTypeO2ResidualD2Realization`. Constructs the outer-edge realizations and proves
degree-one rigidity for the middle edge.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ResidualD2Realization

open Function Finset MvPolynomial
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
open IntegrableSystems.CubeType.O2ResidualWeightedDivisor
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge
open IntegrableSystems.CubeType.O2ResidualD2Moving

open Internal

noncomputable section

section OuterEdgeMobius

variable {K : Type*} [Field K]

/-- Helper: substituting `X j ↦ C (c j)` for `j ≠ k` and `X k ↦ Polynomial.X` into a polynomial
`P` with `P.degreeOf k ≤ 1` produces a univariate polynomial of `natDegree ≤ 1`. -/
private theorem natDegree_aeval_single_X_le_one {L : Type*} [Field L] [Algebra K L]
    {P : MvPolynomial (Fin 7) K} {k : Fin 7} (hPk : P.degreeOf k ≤ 1)
    (f : Fin 7 → Polynomial L) (hf_k : f k = Polynomial.X)
    (hf_other : ∀ j : Fin 7, j ≠ k → ∃ c : L, f j = Polynomial.C c) :
    (aeval f P).natDegree ≤ 1 := by
  obtain ⟨hdec, hA, hB⟩ := affine_decomp_var k hPk
  have hconst : ∀ Q : MvPolynomial (Fin 7) K, Q.degreeOf k = 0 → (aeval f Q).natDegree = 0 := by
    intro Q hQ
    rw [Q.as_sum, map_sum]
    apply Nat.eq_zero_of_le_zero
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun m hm => ?_)
    have hmk : m k = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support k hm).trans (le_of_eq hQ))
    dsimp only [Function.comp_apply]
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hC0 : (algebraMap K (Polynomial L) (Q.coeff m)).natDegree = 0 := by
      change (Polynomial.C (algebraMap K L (Q.coeff m))).natDegree = 0; simp
    rw [hC0, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    rw [Finset.sum_eq_zero]
    intro j _
    by_cases hjk : j = k
    · subst hjk; simp [hmk]
    · obtain ⟨c, hc⟩ := hf_other j hjk
      rw [hc, ← map_pow]; simp
  rw [hdec, map_add, map_mul, aeval_X, hf_k]
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [hconst _ hB]; omega))
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_X, hconst _ hA]

/-- Helper: injectivity of evaluating a polynomial free of `X 3, X 5, X 6` at `![C x, C p, C q, 0, X, 0, 0]`. -/
private theorem aeval_fM1_inj {Q : MvPolynomial (Fin 7) K}
    (hd3 : Q.degreeOf 3 = 0) (hd5 : Q.degreeOf 5 = 0) (hd6 : Q.degreeOf 6 = 0)
    (hQ0 : aeval (![Polynomial.C (algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 0)),
        Polynomial.C (algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 1)),
        Polynomial.C (algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 2)),
        0, Polynomial.X, 0, 0] : Fin 7 → Polynomial (LevelField K)) Q = 0) :
    Q = 0 := by
  let L := LevelField K
  let emb := algebraMap (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  let fM1 : Fin 7 → Polynomial L := ![Polynomial.C x, Polynomial.C p, Polynomial.C q, 0, Polynomial.X, 0, 0]
  ext m
  change Q.coeff m = 0
  by_cases hm356 : m 3 = 0 ∧ m 5 = 0 ∧ m 6 = 0
  · obtain ⟨hm3, hm5, hm6⟩ := hm356
    have hc := congrArg (fun P : Polynomial L => P.coeff (m 4)) hQ0
    rw [Polynomial.coeff_zero] at hc
    let proj : (Fin 7 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun n =>
      Finsupp.single 0 (n 0) + Finsupp.single 1 (n 1) + Finsupp.single 2 (n 2)
    let cPoly : MvPolynomial (Fin 3) K :=
      ∑ n ∈ Q.support.filter (fun n => n 4 = m 4), monomial (proj n) (Q.coeff n)
    have hc_eq : (aeval fM1 Q).coeff (m 4) = emb cPoly := by
      rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn3 : n 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hn).trans hd3.le)
      have hn5 : n 5 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 5 hn).trans hd5.le)
      have hn6 : n 6 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 6 hn).trans hd6.le)
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_seven]
      simp only [fM1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hn3, hn5, hn6, pow_zero, mul_one, ← map_pow]
      have hCmul : algebraMap K (Polynomial L) (Q.coeff n) *
          (Polynomial.C (x ^ n 0) * Polynomial.C (p ^ n 1) * Polynomial.C (q ^ n 2) * Polynomial.X ^ n 4) =
          Polynomial.C (emb (monomial (proj n) (Q.coeff n))) * Polynomial.X ^ n 4 := by
        have hmon : emb (monomial (proj n) (Q.coeff n)) =
            algebraMap K L (Q.coeff n) * x ^ n 0 * p ^ n 1 * q ^ n 2 := by
          rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
            map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
          simp only [proj, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
            add_zero, zero_add]
          change algebraMap K L (Q.coeff n) * (x ^ n 0 * p ^ n 1 * q ^ n 2) = _; ring
        rw [hmon]; change Polynomial.C (algebraMap K L (Q.coeff n)) * _ = _; simp only [map_mul]; ring
      rw [hCmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h4 : n 4 = m 4
      · simp [h4]
      · simp [h4, Ne.symm h4]
    rw [hc_eq] at hc
    have hcPoly0 : cPoly = 0 := IsFractionRing.injective (MvPolynomial (Fin 3) K) L (hc.trans (map_zero _).symm)
    have hm_coeff := congrArg (fun P : MvPolynomial (Fin 3) K => P.coeff (proj m)) hcPoly0
    change cPoly.coeff (proj m) = 0 at hm_coeff
    dsimp only [cPoly] at hm_coeff
    rw [coeff_sum] at hm_coeff
    by_cases hms : m ∈ Q.support
    · have hmem : m ∈ Q.support.filter (fun n => n 4 = m 4) := Finset.mem_filter.mpr ⟨hms, rfl⟩
      rw [Finset.sum_eq_single_of_mem m hmem] at hm_coeff
      · simpa using hm_coeff
      · intro n hn hnm
        rw [Finset.mem_filter] at hn
        rw [coeff_monomial, ite_eq_right]
        intro hproj; apply hnm; ext i
        have hn3 : n 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hn.1).trans hd3.le)
        have hn5 : n 5 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 5 hn.1).trans hd5.le)
        have hn6 : n 6 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 6 hn.1).trans hd6.le)
        fin_cases i
        · have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) hproj; simpa [proj] using this
        · have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) hproj; simpa [proj] using this
        · have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hproj; simpa [proj] using this
        · exact hn3.trans hm3.symm
        · exact hn.2
        · exact hn5.trans hm5.symm
        · exact hn6.trans hm6.symm
    · exact notMem_support_iff.mp hms
  · by_contra hne
    have hms := mem_support_iff.mpr hne
    exact hm356 ⟨Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hms).trans hd3.le),
      Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 5 hms).trans hd5.le),
      Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 6 hms).trans hd6.le)⟩

/-- Helper: injectivity of evaluating a polynomial free of `X 2, X 4, X 6` at `![C x, C p, 0, C q, 0, X, 0]`. -/
private theorem aeval_fM3_inj {Q : MvPolynomial (Fin 7) K}
    (hd2 : Q.degreeOf 2 = 0) (hd4 : Q.degreeOf 4 = 0) (hd6 : Q.degreeOf 6 = 0)
    (hQ0 : aeval (![Polynomial.C (algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 0)),
        Polynomial.C (algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 1)),
        0, Polynomial.C (algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 2)),
        0, Polynomial.X, 0] : Fin 7 → Polynomial (LevelField K)) Q = 0) :
    Q = 0 := by
  let L := LevelField K
  let emb := algebraMap (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  let fM3 : Fin 7 → Polynomial L := ![Polynomial.C x, Polynomial.C p, 0, Polynomial.C q, 0, Polynomial.X, 0]
  ext m
  change Q.coeff m = 0
  by_cases hm246 : m 2 = 0 ∧ m 4 = 0 ∧ m 6 = 0
  · obtain ⟨hm2, hm4, hm6⟩ := hm246
    have hc := congrArg (fun P : Polynomial L => P.coeff (m 5)) hQ0
    rw [Polynomial.coeff_zero] at hc
    let proj : (Fin 7 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun n =>
      Finsupp.single 0 (n 0) + Finsupp.single 1 (n 1) + Finsupp.single 2 (n 3)
    let cPoly : MvPolynomial (Fin 3) K :=
      ∑ n ∈ Q.support.filter (fun n => n 5 = m 5), monomial (proj n) (Q.coeff n)
    have hc_eq : (aeval fM3 Q).coeff (m 5) = emb cPoly := by
      rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : n 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hn).trans hd2.le)
      have hn4 : n 4 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 4 hn).trans hd4.le)
      have hn6 : n 6 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 6 hn).trans hd6.le)
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_seven]
      simp only [fM3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hn2, hn4, hn6, pow_zero, mul_one, ← map_pow]
      have hCmul : algebraMap K (Polynomial L) (Q.coeff n) *
          (Polynomial.C (x ^ n 0) * Polynomial.C (p ^ n 1) * Polynomial.C (q ^ n 3) * Polynomial.X ^ n 5) =
          Polynomial.C (emb (monomial (proj n) (Q.coeff n))) * Polynomial.X ^ n 5 := by
        have hmon : emb (monomial (proj n) (Q.coeff n)) =
            algebraMap K L (Q.coeff n) * x ^ n 0 * p ^ n 1 * q ^ n 3 := by
          rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
            map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
          simp only [proj, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
            add_zero, zero_add]
          change algebraMap K L (Q.coeff n) * (x ^ n 0 * p ^ n 1 * q ^ n 3) = _; ring
        rw [hmon]; change Polynomial.C (algebraMap K L (Q.coeff n)) * _ = _; simp only [map_mul]; ring
      rw [hCmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h5 : n 5 = m 5
      · simp [h5]
      · simp [h5, Ne.symm h5]
    rw [hc_eq] at hc
    have hcPoly0 : cPoly = 0 := IsFractionRing.injective (MvPolynomial (Fin 3) K) L (hc.trans (map_zero _).symm)
    have hm_coeff := congrArg (fun P : MvPolynomial (Fin 3) K => P.coeff (proj m)) hcPoly0
    change cPoly.coeff (proj m) = 0 at hm_coeff
    dsimp only [cPoly] at hm_coeff
    rw [coeff_sum] at hm_coeff
    by_cases hms : m ∈ Q.support
    · have hmem : m ∈ Q.support.filter (fun n => n 5 = m 5) := Finset.mem_filter.mpr ⟨hms, rfl⟩
      rw [Finset.sum_eq_single_of_mem m hmem] at hm_coeff
      · simpa using hm_coeff
      · intro n hn hnm
        rw [Finset.mem_filter] at hn
        rw [coeff_monomial, ite_eq_right]
        intro hproj; apply hnm; ext i
        have hn2 : n 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hn.1).trans hd2.le)
        have hn4 : n 4 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 4 hn.1).trans hd4.le)
        have hn6 : n 6 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 6 hn.1).trans hd6.le)
        fin_cases i
        · have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) hproj; simpa [proj] using this
        · have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) hproj; simpa [proj] using this
        · exact hn2.trans hm2.symm
        · have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hproj; simpa [proj] using this
        · exact hn4.trans hm4.symm
        · exact hn.2
        · exact hn6.trans hm6.symm
    · exact notMem_support_iff.mp hms
  · by_contra hne
    have hms := mem_support_iff.mpr hne
    exact hm246 ⟨Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hms).trans hd2.le),
      Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 4 hms).trans hd4.le),
      Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 6 hms).trans hd6.le)⟩

/-- Helper: `evalM1 c₀₂ P` is independent of variables `3, 5, 6`. -/
private theorem degreeOf_evalM1_eq_zero (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) :
    (evalM1 c₀₂ P).degreeOf 3 = 0 ∧ (evalM1 c₀₂ P).degreeOf 5 = 0 ∧ (evalM1 c₀₂ P).degreeOf 6 = 0 := by
  have hdeg_aeval : ∀ (k : Fin 7) (Q : MvPolynomial (Fin 7) K) (g : Fin 7 → MvPolynomial (Fin 7) K),
      (∀ j, (g j).degreeOf k = 0) → (aeval g Q).degreeOf k = 0 := by
    intro k Q g hg
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => rw [map_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
    | mul_X a j ha =>
      rw [map_mul, aeval_X]
      exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ha, hg j]))
  have hdeg_at2 : ∀ (k : Fin 7) (Q : MvPolynomial (Fin 2) K), k ≠ 2 → (atVar 2 Q).degreeOf k = 0 := by
    intro k Q hk
    induction Q using MvPolynomial.induction_on with
    | C r => simp [atVar]
    | add a b ha hb => dsimp only [atVar]; rw [map_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
    | mul_X a j ha =>
      dsimp only [atVar]; rw [map_mul, aeval_X]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
      rw [show (aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 7) K)) a = atVar 2 a from rfl, ha, zero_add]
      fin_cases j
      · change (X 2 : MvPolynomial (Fin 7) K).degreeOf k ≤ 0; rw [degreeOf_X, ite_eq_right hk]
      · simp
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [evalM1]; apply Nat.eq_zero_of_le_zero
      refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) ((degreeOf_mul_le _ _ _).trans ?_))
      · rw [hdeg_at2 _ _ (by decide), hdeg_aeval _ _ _ (fun j => by fin_cases j <;> simp [degreeOf_X])]
      · rw [hdeg_at2 _ _ (by decide), hdeg_aeval _ _ _ (fun j => by fin_cases j <;> simp [degreeOf_X])]

/-- Helper: `evalM3 c₀₂ P` is independent of variables `2, 4, 6`. -/
private theorem degreeOf_evalM3_eq_zero (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) :
    (evalM3 c₀₂ P).degreeOf 2 = 0 ∧ (evalM3 c₀₂ P).degreeOf 4 = 0 ∧ (evalM3 c₀₂ P).degreeOf 6 = 0 := by
  have hdeg_aeval : ∀ (k : Fin 7) (Q : MvPolynomial (Fin 7) K) (g : Fin 7 → MvPolynomial (Fin 7) K),
      (∀ j, (g j).degreeOf k = 0) → (aeval g Q).degreeOf k = 0 := by
    intro k Q g hg
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => rw [map_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
    | mul_X a j ha =>
      rw [map_mul, aeval_X]
      exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ha, hg j]))
  have hdeg_at1 : ∀ (k : Fin 7) (Q : MvPolynomial (Fin 2) K), k ≠ 1 → (atVar 1 Q).degreeOf k = 0 := by
    intro k Q hk
    induction Q using MvPolynomial.induction_on with
    | C r => simp [atVar]
    | add a b ha hb => dsimp only [atVar]; rw [map_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
    | mul_X a j ha =>
      dsimp only [atVar]; rw [map_mul, aeval_X]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
      rw [show (aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 7) K)) a = atVar 1 a from rfl, ha, zero_add]
      fin_cases j
      · change (X 1 : MvPolynomial (Fin 7) K).degreeOf k ≤ 0; rw [degreeOf_X, ite_eq_right hk]
      · simp
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [evalM3]; apply Nat.eq_zero_of_le_zero
      refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) ((degreeOf_mul_le _ _ _).trans ?_))
      · rw [hdeg_at1 _ _ (by decide), hdeg_aeval _ _ _ (fun j => by fin_cases j <;> simp [degreeOf_X])]
      · rw [hdeg_at1 _ _ (by decide), hdeg_aeval _ _ _ (fun j => by fin_cases j <;> simp [degreeOf_X])]

/-- Generic affine split along slot `k`: if `f0 k = 0` and `P.degreeOf k ≤ 1`, then
`aeval (update f0 k s) P = s * aeval f0 (pderiv k P) + aeval f0 P`. -/
private theorem aeval_update_eq_mul_pderiv_add {L : Type*} [Field L] [Algebra K L]
    {f0 : Fin 7 → Polynomial L} (k : Fin 7) (hf0k : f0 k = 0) (s : Polynomial L)
    {P : MvPolynomial (Fin 7) K} (hPk : P.degreeOf k ≤ 1) :
    aeval (update f0 k s) P = s * aeval f0 (pderiv k P) + aeval f0 P := by
  obtain ⟨hdec, hA, hB⟩ := affine_decomp_var k hPk
  have hfeq : ∀ Q : MvPolynomial (Fin 7) K, Q.degreeOf k = 0 → aeval (update f0 k s) Q = aeval f0 Q := fun Q hQ =>
    aeval_eq_of_degreeOf_eq_zero hQ fun j hj => by simp [update, hj]
  conv_lhs => rw [hdec]
  rw [map_add, map_mul, aeval_X, update_self, hfeq _ hA, hfeq _ hB]
  have hf0_B : aeval f0 (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) k 0) P) = aeval f0 P := by
    rw [aeval_comp_aeval]
    congr 2
    funext j
    by_cases hjk : j = k
    · subst hjk; simp [update, hf0k]
    · simp [update, hjk]
  rw [hf0_B]

/-- Helper: `pderiv k` preserves `∀ i, P.degreeOf i ≤ 1`. -/
private theorem degreeOf_pderiv_le_one {P : MvPolynomial (Fin 7) K} (hP : ∀ i, P.degreeOf i ≤ 1)
    (k i : Fin 7) : (pderiv k P).degreeOf i ≤ 1 := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  have hne : P.coeff (m + Finsupp.single k 1) ≠ 0 :=
    left_ne_zero_of_mul (by rwa [← coeff_pderiv, ← mem_support_iff])
  have := (le_degreeOf_of_mem_support i (mem_support_iff.mpr hne)).trans (hP i)
  simp only [Finsupp.add_apply] at this
  omega

/-- Helper: evaluating `atVar j Q` at a vector sending `X j ↦ Polynomial.C a` yields `Polynomial.C (aeval ![a, 0] Q)`. -/
private theorem aeval_atVar_C {L : Type*} [Field L] [Algebra K L]
    (f : Fin 7 → Polynomial L) (j : Fin 7) (a : L) (hfj : f j = Polynomial.C a)
    (Q : MvPolynomial (Fin 2) K) :
    aeval f (atVar j Q) = Polynomial.C (aeval (![a, 0] : Fin 2 → L) Q) := by
  rw [atVar, aeval_comp_aeval]
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | mul_X u i hu =>
    rw [map_mul, map_mul, map_mul, hu]
    fin_cases i
    · simp [hfj]
    · simp

/-- Helper: evaluating `evalM1 c₀₂ P` at `![C x, C p, C q, 0, X, 0, 0]` equals `C (γ₂(q)) * aeval fd P`. -/
private theorem aeval_evalM1_eq {L : Type*} [Field L] [Algebra K L]
    {c₀₂ : MvPolynomial (Fin 2) K} (x p q y : L)
    (hyγ : aeval (![q, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂) * y =
      -(aeval (![q, 0] : Fin 2 → L) (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)))
    {P : MvPolynomial (Fin 7) K} (hP6 : P.degreeOf 6 ≤ 1) :
    aeval (![Polynomial.C x, Polynomial.C p, Polynomial.C q, 0, Polynomial.X, 0, 0] : Fin 7 → Polynomial L)
      (evalM1 c₀₂ P) =
    Polynomial.C (aeval (![q, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂)) *
      aeval (![Polynomial.C x, Polynomial.C p, Polynomial.C q, Polynomial.C q, Polynomial.X, Polynomial.X, Polynomial.C y] : Fin 7 → Polynomial L) P := by
  let fM1 : Fin 7 → Polynomial L := ![Polynomial.C x, Polynomial.C p, Polynomial.C q, 0, Polynomial.X, 0, 0]
  let fd0 : Fin 7 → Polynomial L := ![Polynomial.C x, Polynomial.C p, Polynomial.C q, Polynomial.C q, Polynomial.X, Polynomial.X, 0]
  let fd : Fin 7 → Polynomial L := ![Polynomial.C x, Polynomial.C p, Polynomial.C q, Polynomial.C q, Polynomial.X, Polynomial.X, Polynomial.C y]
  have hfd_upd : fd = update fd0 6 (Polynomial.C y) := by
    funext i; fin_cases i <;> simp [fd, fd0, update]
  have hfd0_vec : (fun i : Fin 7 => aeval fM1 ((![X 0, X 1, X 2, X 2, X 4, X 4, 0] : Fin 7 → MvPolynomial (Fin 7) K) i)) = fd0 := by
    funext i; fin_cases i <;> simp [fM1, fd0]
  have hfd_split : aeval fd P = Polynomial.C y * aeval fd0 (pderiv 6 P) + aeval fd0 P := by
    rw [hfd_upd]
    exact aeval_update_eq_mul_pderiv_add 6 rfl (Polynomial.C y) hP6
  rw [evalM1, map_sub, map_mul, map_mul, aeval_comp_aeval, aeval_comp_aeval, hfd0_vec,
    aeval_atVar_C fM1 2 q rfl, aeval_atVar_C fM1 2 q rfl,
    hfd_split, mul_add, ← mul_assoc, ← map_mul, hyγ, map_neg, neg_mul, add_comm, ← sub_eq_add_neg]

/-- Helper: evaluating `evalM3 c₀₂ P` at `![C x, C p, 0, C q, 0, X, 0]` equals `C (γ₂(p)) * aeval fd P`. -/
private theorem aeval_evalM3_eq {L : Type*} [Field L] [Algebra K L]
    {c₀₂ : MvPolynomial (Fin 2) K} (x p q y : L)
    (hyγ : aeval (![p, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂) * y =
      -(aeval (![p, 0] : Fin 2 → L) (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)))
    {P : MvPolynomial (Fin 7) K} (hP4 : P.degreeOf 4 ≤ 1) :
    aeval (![Polynomial.C x, Polynomial.C p, 0, Polynomial.C q, 0, Polynomial.X, 0] : Fin 7 → Polynomial L)
      (evalM3 c₀₂ P) =
    Polynomial.C (aeval (![p, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂)) *
      aeval (![Polynomial.C x, Polynomial.C p, Polynomial.C p, Polynomial.C q, Polynomial.C y, Polynomial.X, Polynomial.X] : Fin 7 → Polynomial L) P := by
  let fM3 : Fin 7 → Polynomial L := ![Polynomial.C x, Polynomial.C p, 0, Polynomial.C q, 0, Polynomial.X, 0]
  let fd0 : Fin 7 → Polynomial L := ![Polynomial.C x, Polynomial.C p, Polynomial.C p, Polynomial.C q, 0, Polynomial.X, Polynomial.X]
  let fd : Fin 7 → Polynomial L := ![Polynomial.C x, Polynomial.C p, Polynomial.C p, Polynomial.C q, Polynomial.C y, Polynomial.X, Polynomial.X]
  have hfd_upd : fd = update fd0 4 (Polynomial.C y) := by
    funext i; fin_cases i <;> simp [fd, fd0, update]
  have hfd0_vec : (fun i : Fin 7 => aeval fM3 ((![X 0, X 1, X 1, X 3, 0, X 5, X 5] : Fin 7 → MvPolynomial (Fin 7) K) i)) = fd0 := by
    funext i; fin_cases i <;> simp [fM3, fd0]
  have hfd_split : aeval fd P = Polynomial.C y * aeval fd0 (pderiv 4 P) + aeval fd0 P := by
    rw [hfd_upd]
    exact aeval_update_eq_mul_pderiv_add 4 rfl (Polynomial.C y) hP4
  rw [evalM3, map_sub, map_mul, map_mul, aeval_comp_aeval, aeval_comp_aeval, hfd0_vec,
    aeval_atVar_C fM3 1 p rfl, aeval_atVar_C fM3 1 p rfl,
    hfd_split, mul_add, ← mul_assoc, ← map_mul, hyγ, map_neg, neg_mul, add_comm, ← sub_eq_add_neg]

/-- Abstract-field core for `outerEdge_e4_mobius_realization`. -/
private theorem outerEdge_e4_core {L : Type*} [Field L] [Algebra K L]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {c₀₂ : MvPolynomial (Fin 2) K}
    (x p q y : L)
    (hγ_q : aeval (![q, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂) ≠ 0)
    (hyγ : aeval (![q, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂) * y =
      -(aeval (![q, 0] : Fin 2 → L) (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)))
    (hblind5 : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 5 (const7Free R) - const7Free R * pderiv 5 (pivot7Free R)) = 0)
    (hA_ev_ne : aeval (![Polynomial.C x, Polynomial.C p, Polynomial.C q, 0, Polynomial.X, 0, 0] : Fin 7 → Polynomial L)
      (evalM1 c₀₂ (pivot7Free R)) ≠ 0)
    (hf_M1 : evalM1 c₀₂ (const7Free R) * atVar 4 (pderiv 1 c₀₂) =
      evalM1 c₀₂ (pivot7Free R) * atVar 4 (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    ∃ A' B' : Polynomial L,
      A' ≠ 0 ∧ A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1 ∧
      A' * aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L)
          (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) =
        B' * aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (pderiv (1 : Fin 2) c₀₂) := by
  let f0 : Fin 7 → Polynomial L :=
    ![Polynomial.C x, Polynomial.C p, Polynomial.C q, Polynomial.C q, Polynomial.X, 0, Polynomial.C y]
  let fd : Fin 7 → Polynomial L :=
    ![Polynomial.C x, Polynomial.C p, Polynomial.C q, Polynomial.C q, Polynomial.X, Polynomial.X, Polynomial.C y]
  let fM1 : Fin 7 → Polynomial L :=
    ![Polynomial.C x, Polynomial.C p, Polynomial.C q, 0, Polynomial.X, 0, 0]
  have hfd_upd : fd = update f0 5 Polynomial.X := by funext i; fin_cases i <;> simp [fd, f0, update]
  have hf0_other : ∀ j : Fin 7, j ≠ 4 → ∃ c : L, f0 j = Polynomial.C c := fun j hj => by
    fin_cases j
    · exact ⟨x, rfl⟩
    · exact ⟨p, rfl⟩
    · exact ⟨q, rfl⟩
    · exact ⟨q, rfl⟩
    · exact absurd rfl hj
    · exact ⟨0, by simp [f0]⟩
    · exact ⟨y, rfl⟩
  have hA0d := natDegree_aeval_single_X_le_one (pivot7Free_ma hR 4) f0 rfl hf0_other
  have hA1d := natDegree_aeval_single_X_le_one (degreeOf_pderiv_le_one (pivot7Free_ma hR) 5 4) f0 rfl hf0_other
  have hB0d := natDegree_aeval_single_X_le_one (const7Free_ma hR 4) f0 rfl hf0_other
  have hB1d := natDegree_aeval_single_X_le_one (degreeOf_pderiv_le_one (const7Free_ma hR) 5 4) f0 rfl hf0_other
  have hbl : aeval f0 (pivot7Free R) * aeval f0 (pderiv 5 (const7Free R)) =
      aeval f0 (const7Free R) * aeval f0 (pderiv 5 (pivot7Free R)) := by
    have h1 := congrArg (aeval f0) hblind5
    rw [map_zero, aeval_comp_aeval] at h1
    have hvec : (fun i : Fin 7 => aeval f0 ((![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) = f0 := by
      funext i; fin_cases i <;> simp [f0]
    rw [hvec, map_sub, map_mul, map_mul] at h1
    exact sub_eq_zero.mp h1
  have hdiagA : aeval fd (pivot7Free R) = Polynomial.X * aeval f0 (pderiv 5 (pivot7Free R)) + aeval f0 (pivot7Free R) := by
    rw [hfd_upd]; exact aeval_update_eq_mul_pderiv_add 5 rfl Polynomial.X (pivot7Free_ma hR 5)
  have hdiagB : aeval fd (const7Free R) = Polynomial.X * aeval f0 (pderiv 5 (const7Free R)) + aeval f0 (const7Free R) := by
    rw [hfd_upd]; exact aeval_update_eq_mul_pderiv_add 5 rfl Polynomial.X (const7Free_ma hR 5)
  have hevA := aeval_evalM1_eq x p q y hyγ (pivot7Free_ma hR 6)
  have hevB := aeval_evalM1_eq x p q y hyγ (const7Free_ma hR 6)
  have hdiag_ne : Polynomial.X * aeval f0 (pderiv 5 (pivot7Free R)) + aeval f0 (pivot7Free R) ≠ 0 := by
    intro h0
    rw [hdiagA, h0, mul_zero] at hevA
    exact hA_ev_ne hevA
  have hdiag_id : (Polynomial.X * aeval f0 (pderiv 5 (pivot7Free R)) + aeval f0 (pivot7Free R)) *
        aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) =
      (Polynomial.X * aeval f0 (pderiv 5 (const7Free R)) + aeval f0 (const7Free R)) *
        aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (pderiv (1 : Fin 2) c₀₂) := by
    have h1 := congrArg (aeval fM1) hf_M1
    have hat4 : ∀ Q : MvPolynomial (Fin 2) K, aeval fM1 (atVar 4 Q) = aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) Q := fun Q => by
      rw [atVar, aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [fM1]
    rw [map_mul, map_mul, hevB, hevA, hdiagB, hdiagA, hat4, hat4] at h1
    have hmul : Polynomial.C (aeval (![q, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂)) *
        ((Polynomial.X * aeval f0 (pderiv 5 (pivot7Free R)) + aeval f0 (pivot7Free R)) *
            aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) -
         (Polynomial.X * aeval f0 (pderiv 5 (const7Free R)) + aeval f0 (const7Free R)) *
            aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (pderiv (1 : Fin 2) c₀₂)) = 0 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← h1, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Polynomial.C_ne_zero.mpr hγ_q))
  exact affine_diag_blind_mobius_pair hA0d hA1d hB0d hB1d hbl hdiag_ne hdiag_id

/-- Abstract-field core for `outerEdge_e6_mobius_realization`. -/
private theorem outerEdge_e6_core {L : Type*} [Field L] [Algebra K L]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {c₀₂ : MvPolynomial (Fin 2) K}
    (x p q y : L)
    (hγ_p : aeval (![p, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂) ≠ 0)
    (hyγ : aeval (![p, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂) * y =
      -(aeval (![p, 0] : Fin 2 → L) (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)))
    (hblind5 : aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 5 (const7Free R) - const7Free R * pderiv 5 (pivot7Free R)) = 0)
    (hA_ev_ne : aeval (![Polynomial.C x, Polynomial.C p, 0, Polynomial.C q, 0, Polynomial.X, 0] : Fin 7 → Polynomial L)
      (evalM3 c₀₂ (pivot7Free R)) ≠ 0)
    (hf_M3 : evalM3 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalM3 c₀₂ (pivot7Free R) * atVar 5 (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    ∃ A' B' : Polynomial L,
      A' ≠ 0 ∧ A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1 ∧
      A' * aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L)
          (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) =
        B' * aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (pderiv (1 : Fin 2) c₀₂) := by
  let f0 : Fin 7 → Polynomial L :=
    ![Polynomial.C x, Polynomial.C p, Polynomial.C p, Polynomial.C q, Polynomial.C y, 0, Polynomial.X]
  let fd : Fin 7 → Polynomial L :=
    ![Polynomial.C x, Polynomial.C p, Polynomial.C p, Polynomial.C q, Polynomial.C y, Polynomial.X, Polynomial.X]
  let fM3 : Fin 7 → Polynomial L :=
    ![Polynomial.C x, Polynomial.C p, 0, Polynomial.C q, 0, Polynomial.X, 0]
  have hfd_upd : fd = update f0 5 Polynomial.X := by funext i; fin_cases i <;> simp [fd, f0, update]
  have hf0_other : ∀ j : Fin 7, j ≠ 6 → ∃ c : L, f0 j = Polynomial.C c := fun j hj => by
    fin_cases j
    · exact ⟨x, rfl⟩
    · exact ⟨p, rfl⟩
    · exact ⟨p, rfl⟩
    · exact ⟨q, rfl⟩
    · exact ⟨y, rfl⟩
    · exact ⟨0, by simp [f0]⟩
    · exact absurd rfl hj
  have hA0d := natDegree_aeval_single_X_le_one (pivot7Free_ma hR 6) f0 rfl hf0_other
  have hA1d := natDegree_aeval_single_X_le_one (degreeOf_pderiv_le_one (pivot7Free_ma hR) 5 6) f0 rfl hf0_other
  have hB0d := natDegree_aeval_single_X_le_one (const7Free_ma hR 6) f0 rfl hf0_other
  have hB1d := natDegree_aeval_single_X_le_one (degreeOf_pderiv_le_one (const7Free_ma hR) 5 6) f0 rfl hf0_other
  have hbl : aeval f0 (pivot7Free R) * aeval f0 (pderiv 5 (const7Free R)) =
      aeval f0 (const7Free R) * aeval f0 (pderiv 5 (pivot7Free R)) := by
    have h1 := congrArg (aeval f0) hblind5
    rw [map_zero, aeval_comp_aeval] at h1
    have hvec : (fun i : Fin 7 => aeval f0 ((![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) = f0 := by
      funext i; fin_cases i <;> simp [f0]
    rw [hvec, map_sub, map_mul, map_mul] at h1
    exact sub_eq_zero.mp h1
  have hdiagA : aeval fd (pivot7Free R) = Polynomial.X * aeval f0 (pderiv 5 (pivot7Free R)) + aeval f0 (pivot7Free R) := by
    rw [hfd_upd]; exact aeval_update_eq_mul_pderiv_add 5 rfl Polynomial.X (pivot7Free_ma hR 5)
  have hdiagB : aeval fd (const7Free R) = Polynomial.X * aeval f0 (pderiv 5 (const7Free R)) + aeval f0 (const7Free R) := by
    rw [hfd_upd]; exact aeval_update_eq_mul_pderiv_add 5 rfl Polynomial.X (const7Free_ma hR 5)
  have hevA := aeval_evalM3_eq x p q y hyγ (pivot7Free_ma hR 4)
  have hevB := aeval_evalM3_eq x p q y hyγ (const7Free_ma hR 4)
  have hdiag_ne : Polynomial.X * aeval f0 (pderiv 5 (pivot7Free R)) + aeval f0 (pivot7Free R) ≠ 0 := by
    intro h0
    rw [hdiagA, h0, mul_zero] at hevA
    exact hA_ev_ne hevA
  have hdiag_id : (Polynomial.X * aeval f0 (pderiv 5 (pivot7Free R)) + aeval f0 (pivot7Free R)) *
        aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) =
      (Polynomial.X * aeval f0 (pderiv 5 (const7Free R)) + aeval f0 (const7Free R)) *
        aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (pderiv (1 : Fin 2) c₀₂) := by
    have h1 := congrArg (aeval fM3) hf_M3
    have hat5 : ∀ Q : MvPolynomial (Fin 2) K, aeval fM3 (atVar 5 Q) = aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) Q := fun Q => by
      rw [atVar, aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [fM3]
    rw [map_mul, map_mul, hevB, hevA, hdiagB, hdiagA, hat5, hat5] at h1
    have hmul : Polynomial.C (aeval (![p, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂)) *
        ((Polynomial.X * aeval f0 (pderiv 5 (pivot7Free R)) + aeval f0 (pivot7Free R)) *
            aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) -
         (Polynomial.X * aeval f0 (pderiv 5 (const7Free R)) + aeval f0 (const7Free R)) *
            aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (pderiv (1 : Fin 2) c₀₂)) = 0 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← h1, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Polynomial.C_ne_zero.mpr hγ_p))
  exact affine_diag_blind_mobius_pair hA0d hA1d hB0d hB1d hbl hdiag_ne hdiag_id

/-- **§18.1 Outer-edge `e₄` realization (feeds Case 6 & `mobius_of_rational_deg_le_one`)**:
From `PolyMA R`, blindness of `f|_{L₂₃}` to `X₅`, nonvanishing pivot `evalM1 c₀₂ A ≠ 0`, and
`f = ψ(X₄)` on `M₁^φ`, constructs `A', B' : Polynomial (LevelField K)` with `A' ≠ 0`,
`A'.natDegree ≤ 1`, `B'.natDegree ≤ 1`, and `A' * toUniL δ₂ = B' * toUniL γ₂`. -/
theorem outerEdge_e4_mobius_realization [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
    (hblind5 : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 5 (const7Free R) - const7Free R * pderiv 5 (pivot7Free R)) = 0)
    (hA_M1 : evalM1 c₀₂ (pivot7Free R) ≠ 0)
    (hf_M1 : evalM1 c₀₂ (const7Free R) * atVar 4 (pderiv 1 c₀₂) =
      evalM1 c₀₂ (pivot7Free R) * atVar 4 (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    let L := LevelField K
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂
    let toUniL : MvPolynomial (Fin 2) K →ₐ[K] Polynomial L :=
      aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L)
    ∃ A' B' : Polynomial L,
      A' ≠ 0 ∧ A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1 ∧
      A' * toUniL δ₂ = B' * toUniL γ₂ := by
  have _ := hc₂
  have _ := hdc0
  intro L γ₂ δ₂ toUniL
  let emb := algebraMap (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  obtain ⟨hdec, hγ1, _⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
  have hγ_ne : γ₂ ≠ 0 := by
    intro h0; change c₀₂ = X 1 * γ₂ + _ at hdec; rw [h0, mul_zero, zero_add] at hdec; rw [hdec] at hdc1; omega
  have hγ_q : aeval (![q, 0] : Fin 2 → L) γ₂ ≠ 0 := by
    intro h0
    have h1 : aeval (![q, 0] : Fin 2 → L) γ₂ = emb (rename (![2, 0] : Fin 2 → Fin 3) γ₂) := by
      have hvec : (fun i : Fin 3 => emb (X i)) ∘ (![2, 0] : Fin 2 → Fin 3) = ![q, emb (X 0)] := by
        funext i; fin_cases i <;> rfl
      rw [← aeval_levelField_X, aeval_rename, hvec]
      exact aeval_eq_of_degreeOf_eq_zero hγ1 fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj
    rw [h1] at h0
    have hren0 : rename (![2, 0] : Fin 2 → Fin 3) γ₂ = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) L (h0.trans (map_zero _).symm)
    exact hγ_ne (rename_injective (![2, 0] : Fin 2 → Fin 3) (by decide) (hren0.trans (map_zero _).symm))
  let y : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
  have hyγ : aeval (![q, 0] : Fin 2 → L) γ₂ * y = -(aeval (![q, 0] : Fin 2 → L) δ₂) :=
    mul_div_cancel₀ _ hγ_q
  have hA_ev_ne : aeval (![Polynomial.C x, Polynomial.C p, Polynomial.C q, 0, Polynomial.X, 0, 0] : Fin 7 → Polynomial L)
      (evalM1 c₀₂ (pivot7Free R)) ≠ 0 := fun h0 => by
    have hv := degreeOf_evalM1_eq_zero c₀₂ (pivot7Free R)
    exact hA_M1 (aeval_fM1_inj hv.1 hv.2.1 hv.2.2 h0)
  exact outerEdge_e4_core hR x p q y hγ_q hyγ hblind5 hA_ev_ne hf_M1

/-- **§18.1 Outer-edge `e₆` realization (mirror of `e₄`, feeds Case 6 & `mobius_of_rational_deg_le_one`)**:
From `PolyMA R`, blindness of `f|_{L₁₂}` to `X₅`, nonvanishing pivot `evalM3 c₀₂ A ≠ 0`, and
`f = ψ(X₆)` on `M₃^φ` (`X₅ = X₆`), constructs `A', B' : Polynomial (LevelField K)` with `A' ≠ 0`,
`A'.natDegree ≤ 1`, `B'.natDegree ≤ 1`, and `A' * toUniL δ₂ = B' * toUniL γ₂`. -/
theorem outerEdge_e6_mobius_realization [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
    (hblind5 : aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 5 (const7Free R) - const7Free R * pderiv 5 (pivot7Free R)) = 0)
    (hA_M3 : evalM3 c₀₂ (pivot7Free R) ≠ 0)
    (hf_M3 : evalM3 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalM3 c₀₂ (pivot7Free R) * atVar 5 (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    let L := LevelField K
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂
    let toUniL : MvPolynomial (Fin 2) K →ₐ[K] Polynomial L :=
      aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L)
    ∃ A' B' : Polynomial L,
      A' ≠ 0 ∧ A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1 ∧
      A' * toUniL δ₂ = B' * toUniL γ₂ := by
  have _ := hc₂
  have _ := hdc0
  intro L γ₂ δ₂ toUniL
  let emb := algebraMap (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  obtain ⟨hdec, hγ1, _⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
  have hγ_ne : γ₂ ≠ 0 := by
    intro h0; change c₀₂ = X 1 * γ₂ + _ at hdec; rw [h0, mul_zero, zero_add] at hdec; rw [hdec] at hdc1; omega
  have hγ_p : aeval (![p, 0] : Fin 2 → L) γ₂ ≠ 0 := by
    intro h0
    have h1 : aeval (![p, 0] : Fin 2 → L) γ₂ = emb (rename (![1, 0] : Fin 2 → Fin 3) γ₂) := by
      have hvec : (fun i : Fin 3 => emb (X i)) ∘ (![1, 0] : Fin 2 → Fin 3) = ![p, emb (X 0)] := by
        funext i; fin_cases i <;> rfl
      rw [← aeval_levelField_X, aeval_rename, hvec]
      exact aeval_eq_of_degreeOf_eq_zero hγ1 fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj
    rw [h1] at h0
    have hren0 : rename (![1, 0] : Fin 2 → Fin 3) γ₂ = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) L (h0.trans (map_zero _).symm)
    exact hγ_ne (rename_injective (![1, 0] : Fin 2 → Fin 3) (by decide) (hren0.trans (map_zero _).symm))
  let y : L := -(aeval (![p, 0] : Fin 2 → L) δ₂) / (aeval (![p, 0] : Fin 2 → L) γ₂)
  have hyγ : aeval (![p, 0] : Fin 2 → L) γ₂ * y = -(aeval (![p, 0] : Fin 2 → L) δ₂) :=
    mul_div_cancel₀ _ hγ_p
  have hA_ev_ne : aeval (![Polynomial.C x, Polynomial.C p, 0, Polynomial.C q, 0, Polynomial.X, 0] : Fin 7 → Polynomial L)
      (evalM3 c₀₂ (pivot7Free R)) ≠ 0 := fun h0 => by
    have hv := degreeOf_evalM3_eq_zero c₀₂ (pivot7Free R)
    exact hA_M3 (aeval_fM3_inj hv.1 hv.2.1 hv.2.2 h0)
  exact outerEdge_e6_core hR x p q y hγ_p hyγ hblind5 hA_ev_ne hf_M3

end OuterEdgeMobius

/-! ## Section 5: §10.1 — Middle-edge global affine realization (Case 5) -/

section MiddleEdgeRealization

variable {K : Type*} [Field K]

/-- **One-line affine blindness transfer**:
If `P, Q : MvPolynomial (Fin 7) K` are affine in slot `k` (`degreeOf k ≤ 1`) and
`σ : Fin 7 → MvPolynomial (Fin 7) K` satisfies `σ k = X k` and
`aeval σ (P * pderiv k Q - Q * pderiv k P) = 0`, then for ANY `v₁ v₂ : MvPolynomial (Fin 7) K`:
`aeval (update σ k v₁) P * aeval (update σ k v₂) Q = aeval (update σ k v₁) Q * aeval (update σ k v₂) P`. -/
theorem affine_blind_two_vals {P Q : MvPolynomial (Fin 7) K} {k : Fin 7}
    (hP : P.degreeOf k ≤ 1) (hQ : Q.degreeOf k ≤ 1)
    {σ : Fin 7 → MvPolynomial (Fin 7) K} (hσk : σ k = X k)
    (hbl : aeval σ (P * pderiv k Q - Q * pderiv k P) = 0)
    (v₁ v₂ : MvPolynomial (Fin 7) K) :
    aeval (update σ k v₁) P * aeval (update σ k v₂) Q =
      aeval (update σ k v₁) Q * aeval (update σ k v₂) P := by
  have _ := hσk
  obtain ⟨hPdec, hPA, hPB⟩ := affine_decomp_var k hP
  obtain ⟨hQdec, hQA, hQB⟩ := affine_decomp_var k hQ
  have hfree : ∀ (F : MvPolynomial (Fin 7) K) (v : MvPolynomial (Fin 7) K),
      F.degreeOf k = 0 → aeval (update σ k v) F = aeval (update σ k 0) F := fun F v hF =>
    aeval_eq_of_degreeOf_eq_zero hF fun j hj => by simp [update, hj]
  have hrel0 : aeval (update σ k 0) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) k 0) P) * aeval (update σ k 0) (pderiv k Q) =
      aeval (update σ k 0) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) k 0) Q) * aeval (update σ k 0) (pderiv k P) := by
    -- Evaluate `hbl` directly using `hPdec, hQdec`!
    have hbl_eq : P * pderiv k Q - Q * pderiv k P =
        aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) k 0) P * pderiv k Q -
        aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) k 0) Q * pderiv k P := by
      calc P * pderiv k Q - Q * pderiv k P
          = (X k * pderiv k P + aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) k 0) P) * pderiv k Q -
            (X k * pderiv k Q + aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) k 0) Q) * pderiv k P := by
            rw [← hPdec, ← hQdec]
        _ = _ := by ring
    rw [hbl_eq, map_sub, map_mul, map_mul] at hbl
    have hdeg0 : ∀ F : MvPolynomial (Fin 7) K, F.degreeOf k = 0 → aeval σ F = aeval (update σ k 0) F := fun F hF =>
      aeval_eq_of_degreeOf_eq_zero hF fun j hj => by simp [update, hj]
    rw [hdeg0 _ hPB, hdeg0 _ hQA, hdeg0 _ hQB, hdeg0 _ hPA] at hbl
    exact sub_eq_zero.mp hbl
  have hexp : ∀ (F : MvPolynomial (Fin 7) K) (hF : F.degreeOf k ≤ 1) (v : MvPolynomial (Fin 7) K),
      aeval (update σ k v) F =
        v * aeval (update σ k 0) (pderiv k F) + aeval (update σ k 0) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) k 0) F) := fun F hF v => by
    obtain ⟨hd, hA, hB⟩ := affine_decomp_var k hF
    conv_lhs => rw [hd]
    rw [map_add, map_mul, aeval_X, update_self, hfree _ v hA, hfree _ v hB]
  rw [hexp P hP v₁, hexp Q hQ v₂, hexp Q hQ v₁, hexp P hP v₂]
  linear_combination (v₂ - v₁) * hrel0

/-- Self-contained Möbius degree-1 rigidity (same statement as `Edge.mobius_of_rational_deg_le_one`,
proved directly here so `D2Realization` compiles independently of `Edge`). -/
private theorem mobius_deg_eq_one_of_deg_le_one {L : Type*} [Field L] [Algebra K L]
    {c₀₂ : MvPolynomial (Fin 2) K} (hc₂ : Irreducible c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
    {A' B' : Polynomial L} (hA' : A' ≠ 0) (hA'_deg : A'.natDegree ≤ 1) (hB'_deg : B'.natDegree ≤ 1)
    (hid : A' * aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L)
        (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) =
      B' * aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) (pderiv 1 c₀₂)) :
    c₀₂.degreeOf 0 = 1 := by
  obtain ⟨hdec, hγ1, hδ1⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
  set γ₂ := pderiv (1 : Fin 2) c₀₂
  set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
  have hδ_eq : aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂ = δ₂ := by
    dsimp only [δ₂]; congr 2; funext i; fin_cases i <;> simp [update]
  rw [hδ_eq] at hid
  let toUni : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    aeval (![Polynomial.X, (0 : Polynomial K)] : Fin 2 → Polynomial K)
  let fromUni : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
  have hmap_toUni : ∀ Q : MvPolynomial (Fin 2) K,
      aeval (![Polynomial.X, 0] : Fin 2 → Polynomial L) Q = Polynomial.map (algebraMap K L) (toUni Q) := by
    intro Q; induction Q using MvPolynomial.induction_on with
    | C r => simp [toUni]
    | add a b ha hb => rw [map_add, map_add, Polynomial.map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, Polynomial.map_mul, ha]
      congr 1; fin_cases j <;> simp [toUni]
  rw [hmap_toUni, hmap_toUni] at hid
  have hround : ∀ f : MvPolynomial (Fin 2) K, f.degreeOf 1 = 0 → fromUni (toUni f) = f := by
    intro f hf1
    have hcomp : ∀ p : MvPolynomial (Fin 2) K,
        fromUni (toUni p) = aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) p := by
      intro p; induction p using MvPolynomial.induction_on with
      | C r => simp [fromUni, toUni]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha]; congr 1; fin_cases j <;> simp [fromUni, toUni, aeval_X]
    rw [hcomp f]
    have h1 := aeval_eq_of_degreeOf_eq_zero hf1 (f := (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K)) (g := X) fun j hj => by
      fin_cases j
      · simp
      · exact absurd rfl hj
    rw [h1, aeval_X_left_apply]
  have hdeg_uni : ∀ f : MvPolynomial (Fin 2) K, f.degreeOf 1 = 0 → (toUni f).natDegree = f.degreeOf 0 := by
    intro f hf1
    have hle1 : (toUni f).natDegree ≤ f.degreeOf 0 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro n hn
      have hc : ∀ p : Polynomial K, (fromUni p).coeff (Finsupp.single 0 n) = p.coeff n := by
        intro p
        induction p using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, coeff_add, Polynomial.coeff_add, ha, hb]
        | monomial k a =>
          simp only [fromUni, Polynomial.aeval_monomial, Polynomial.coeff_monomial, MvPolynomial.algebraMap_eq]
          rw [coeff_C_mul, show (X 0 : MvPolynomial (Fin 2) K) ^ k = monomial (Finsupp.single 0 k) 1 by
            rw [MvPolynomial.X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one], coeff_monomial]
          by_cases hkn : k = n
          · subst hkn; simp
          · have hne : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single 0 n := fun h =>
              hkn (by have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simpa using this)
            simp [hne, hkn]
      rw [← hc (toUni f), hround f hf1]
      by_contra hne
      have := le_degreeOf_of_mem_support (0 : Fin 2) (mem_support_iff.mpr hne)
      simp at this; omega
    have hle2 : f.degreeOf 0 ≤ (toUni f).natDegree := by
      conv_lhs => rw [← hround f hf1]
      rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
      by_contra hlt; push Not at hlt
      apply (mem_support_iff.mp hm)
      rw [(toUni f).as_sum_range, map_sum, coeff_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k < (toUni f).natDegree + 1 := Finset.mem_range.mp hk
      simp only [fromUni, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      rw [coeff_C_mul, show (X 0 : MvPolynomial (Fin 2) K) ^ k = monomial (Finsupp.single 0 k) 1 by
        rw [MvPolynomial.X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one], coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) k ≠ m := fun h => by
        have hkm : k = m 0 := by simpa using congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
        omega
      simp [hne]
    omega
  have hrel_K : IsRelPrime (toUni γ₂) (toUni δ₂) := by
    have htf : ∀ p : Polynomial K, toUni (fromUni p) = p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial k a => simp [fromUni, toUni, Polynomial.C_mul_X_pow_eq_monomial]
    have hfd_d1 : ∀ p : Polynomial K, (fromUni p).degreeOf 1 = 0 := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
      | monomial k a =>
        simp only [fromUni, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        apply Nat.eq_zero_of_le_zero
        refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_C, zero_add]
        exact (degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X]; simp)
    intro d hd1 hd2
    have h1 : fromUni d ∣ γ₂ := by obtain ⟨q, hq⟩ := hd1; exact ⟨fromUni q, by rw [← hround γ₂ hγ1, hq, map_mul]⟩
    have h2 : fromUni d ∣ δ₂ := by obtain ⟨q, hq⟩ := hd2; exact ⟨fromUni q, by rw [← hround δ₂ hδ1, hq, map_mul]⟩
    obtain ⟨k, hk⟩ : fromUni d ∣ c₀₂ := by rw [hdec]; exact dvd_add (dvd_mul_of_dvd_right h1 _) h2
    rcases hc₂.isUnit_or_isUnit hk with hu | hk_u
    · obtain ⟨v, hv⟩ := hu.exists_right_inv
      have h' := congrArg toUni hv; rw [map_mul, map_one, htf d] at h'
      exact isUnit_iff_exists_inv.mpr ⟨toUni v, h'⟩
    · exfalso
      have hk_d1 : k.degreeOf 1 = 0 := by
        obtain ⟨v, hv⟩ := hk_u.exists_right_inv
        have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
        have := degreeOf_mul_eq (n := (1 : Fin 2)) hk_u.ne_zero hv0
        rw [hv, degreeOf_one] at this; omega
      have := degreeOf_mul_eq (n := (1 : Fin 2)) (left_ne_zero_of_mul (hk ▸ hc₂.ne_zero)) hk_u.ne_zero
      rw [← hk, hdc1, hfd_d1 d, hk_d1] at this; omega
  obtain ⟨u, v, huv⟩ := IsRelPrime.isCoprime hrel_K
  have hcop_L : IsCoprime (Polynomial.map (algebraMap K L) (toUni γ₂))
      (Polynomial.map (algebraMap K L) (toUni δ₂)) :=
    ⟨Polynomial.map (algebraMap K L) u, Polynomial.map (algebraMap K L) v, by
      have := congrArg (Polynomial.map (algebraMap K L)) huv
      simpa [Polynomial.map_add, Polynomial.map_mul] using this⟩
  have hγ_dvd : Polynomial.map (algebraMap K L) (toUni γ₂) ∣ A' :=
    hcop_L.dvd_of_dvd_mul_right ⟨B', by linear_combination hid⟩
  have hδ_dvd : Polynomial.map (algebraMap K L) (toUni δ₂) ∣ B' :=
    hcop_L.symm.dvd_of_dvd_mul_right ⟨A', by linear_combination -hid⟩
  have hγ_deg : (toUni γ₂).natDegree ≤ 1 := by
    have h1 := Polynomial.natDegree_le_of_dvd hγ_dvd hA'
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective] at h1; omega
  have hδ_deg : (toUni δ₂).natDegree ≤ 1 := by
    by_cases hB'0 : B' = 0
    · rw [hB'0, zero_mul] at hid
      have hδ0 := (mul_eq_zero.mp hid).resolve_left hA'
      have : toUni δ₂ = 0 := Polynomial.map_injective _ (algebraMap K L).injective (by simpa using hδ0)
      rw [this, Polynomial.natDegree_zero]; omega
    · have h1 := Polynomial.natDegree_le_of_dvd hδ_dvd hB'0
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective] at h1; omega
  rw [hdeg_uni γ₂ hγ1] at hγ_deg; rw [hdeg_uni δ₂ hδ1] at hδ_deg
  have hle : c₀₂.degreeOf 0 ≤ 1 := by
    rw [hdec]; refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) hδ_deg)
    rw [degreeOf_X]; simp; exact hγ_deg
  omega

/-- Bilinear expansion of any `P : MvPolynomial (Fin 2) K` with `P.degreeOf 0 ≤ 1, P.degreeOf 1 ≤ 1`. -/
theorem Internal.bilinear_decomp_fin2 {P : MvPolynomial (Fin 2) K}
    (hd0 : P.degreeOf 0 ≤ 1) (hd1 : P.degreeOf 1 ≤ 1) :
    ∃ a b d e : K, P = C a * X 0 * X 1 + C b * X 0 + C d * X 1 + C e := by
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  refine ⟨P.coeff (e0 + e1), P.coeff e0, P.coeff e1, P.coeff 0, ?_⟩
  ext m
  have h1 : (C (P.coeff (e0 + e1)) * X 0 * X 1 + C (P.coeff e0) * X 0 +
      C (P.coeff e1) * X 1 + C (P.coeff 0) : MvPolynomial (Fin 2) K) =
      monomial (e0 + e1) (P.coeff (e0 + e1)) + monomial e0 (P.coeff e0) +
      monomial e1 (P.coeff e1) + monomial 0 (P.coeff 0) := by
    simp only [e0, e1, C_mul_X_eq_monomial]
    rw [C_apply, show (X 1 : MvPolynomial (Fin 2) K) = monomial (Finsupp.single 1 1) 1 from rfl,
      monomial_mul_monomial, mul_one]
  rw [h1]
  simp only [coeff_add, coeff_monomial]
  by_cases hm : m 0 ≤ 1 ∧ m 1 ≤ 1
  · rcases (by omega : m 0 = 0 ∨ m 0 = 1) with h0 | h0 <;>
      rcases (by omega : m 1 = 0 ∨ m 1 = 1) with h1' | h1'
    · have : m = 0 := by ext i; fin_cases i <;> simp [h0, h1']
      subst this; simp [e0, e1, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have : m = e1 := by ext i; fin_cases i <;> simp [e1, h0, h1']
      subst this; simp [e0, e1, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have : m = e0 := by ext i; fin_cases i <;> simp [e0, h0, h1']
      subst this; simp [e0, e1, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have : m = e0 + e1 := by ext i; fin_cases i <;> simp [e0, e1, h0, h1']
      subst this; simp [e0, e1, Finsupp.ext_iff, Fin.forall_fin_succ]
  · have hP0 : P.coeff m = 0 := by
      by_contra hne; have hms := mem_support_iff.mpr hne
      exact hm ⟨(le_degreeOf_of_mem_support 0 hms).trans hd0, (le_degreeOf_of_mem_support 1 hms).trans hd1⟩
    have hne_all : ∀ n : Fin 2 →₀ ℕ, n 0 ≤ 1 → n 1 ≤ 1 → n ≠ m := fun n h0 h1 hnm => hm (hnm ▸ ⟨h0, h1⟩)
    rw [hP0, ite_eq_right (hne_all (e0 + e1) (by simp [e0, e1]) (by simp [e0, e1])),
      ite_eq_right (hne_all e0 (by simp [e0]) (by simp [e0])),
      ite_eq_right (hne_all e1 (by simp [e1]) (by simp [e1])),
      ite_eq_right (hne_all 0 (by simp) (by simp))]
    simp

/-- Nonvanishing determinant `a * e - b * d ≠ 0` of an irreducible bilinear `c₀₂`. -/
theorem Internal.bilinear_det_ne_zero' {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hd0 : c₀₂.degreeOf 0 = 1) (hd1 : c₀₂.degreeOf 1 = 1)
    {a b d e : K} (heq : c₀₂ = C a * X 0 * X 1 + C b * X 0 + C d * X 1 + C e) :
    a * e - b * d ≠ 0 := by
  intro hdet
  by_cases ha : a = 0
  · have hbd : b * d = 0 := by linear_combination -hdet + ha * e
    rcases mul_eq_zero.mp hbd with hb | hd
    · have h0 : c₀₂.degreeOf 0 = 0 := by
        rw [heq, ha, hb]; simp only [map_zero, zero_mul, zero_add]
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans
          (max_le ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; simp)) (by simp)))
      omega
    · have h1 : c₀₂.degreeOf 1 = 0 := by
        rw [heq, ha, hd]; simp only [map_zero, zero_mul, zero_add, add_zero]
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans
          (max_le ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; simp)) (by simp)))
      omega
  · have hfac : c₀₂ = (C a⁻¹ * (C a * X 0 + C d)) * (C a * X 1 + C b) := by
      have hae : a * e = b * d := sub_eq_zero.mp hdet
      rw [heq]
      have h1 : (C a * (C a * X 0 * X 1 + C b * X 0 + C d * X 1 + C e) : MvPolynomial (Fin 2) K) =
          (C a * X 0 + C d) * (C a * X 1 + C b) := by
        have hCe : (C a * C e : MvPolynomial (Fin 2) K) = C b * C d := by rw [← map_mul, ← map_mul, hae]
        linear_combination hCe
      have h2 := congrArg (C a⁻¹ * ·) h1
      simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] using h2
    rcases hc₂.isUnit_or_isUnit hfac with hu1 | hu2
    · obtain ⟨v, hv⟩ := hu1.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have h0 : (X 0 + C (a⁻¹ * d) : MvPolynomial (Fin 2) K).degreeOf 0 = 0 := by
        have := degreeOf_mul_eq (n := (0 : Fin 2)) hu1.ne_zero hv0
        rw [hv, degreeOf_one] at this
        have h1 : (C a⁻¹ * (C a * X 0 + C d) : MvPolynomial (Fin 2) K) = X 0 + C (a⁻¹ * d) := by
          simp only [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
        rw [← h1]; omega
      have hc1 : (X 0 + C (a⁻¹ * d) : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
        rw [coeff_add, coeff_X, coeff_C]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
      have hle := le_degreeOf_of_mem_support (0 : Fin 2)
        (mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero) : Finsupp.single 0 1 ∈ (X 0 + C (a⁻¹ * d) : MvPolynomial (Fin 2) K).support)
      rw [h0] at hle; simp at hle
    · obtain ⟨v, hv⟩ := hu2.exists_right_inv
      have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact zero_ne_one hv
      have h1 : (C a * X 1 + C b : MvPolynomial (Fin 2) K).degreeOf 1 = 0 := by
        have := degreeOf_mul_eq (n := (1 : Fin 2)) hu2.ne_zero hv0
        rw [hv, degreeOf_one] at this; omega
      have hc1 : (C a * X 1 + C b : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 1) = a := by
        rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
      have hle := le_degreeOf_of_mem_support (1 : Fin 2)
        (mem_support_iff.mpr (by rw [hc1]; exact ha) : Finsupp.single 1 1 ∈ (C a * X 1 + C b : MvPolynomial (Fin 2) K).support)
      rw [h1] at hle; simp at hle

noncomputable def Internal.evalL12H4 (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) :
    MvPolynomial (Fin 7) K :=
  atVar 1 (pderiv (1 : Fin 2) c₀₂) *
      aeval (![X 0, X 1, X 1, X 3, 0, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) P -
  atVar 1 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) *
      aeval (![X 0, X 1, X 1, X 3, 0, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 4 P)

noncomputable def Internal.evalL23H6 (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) :
    MvPolynomial (Fin 7) K :=
  atVar 2 (pderiv (1 : Fin 2) c₀₂) *
      aeval (![X 0, X 1, X 2, X 2, X 4, X 5, 0] : Fin 7 → MvPolynomial (Fin 7) K) P -
  atVar 2 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) *
      aeval (![X 0, X 1, X 2, X 2, X 4, X 5, 0] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 6 P)

theorem Internal.eq_zero_of_eval_ne_zero [CharZero K]
    {P Q : MvPolynomial (Fin 7) K} (hQ : Q ≠ 0)
    (hev : ∀ u : Fin 7 → K, MvPolynomial.eval u Q ≠ 0 → MvPolynomial.eval u P = 0) : P = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hPQ : P * Q = 0 := MvPolynomial.funext fun u => by
    rw [map_mul, map_zero]
    by_cases h : MvPolynomial.eval u Q = 0
    · rw [h, mul_zero]
    · rw [hev u h, zero_mul]
  exact (mul_eq_zero.mp hPQ).resolve_right hQ

noncomputable def Internal.nzProd7 : MvPolynomial (Fin 7) K :=
  X 0 * X 1 * X 2 * X 3 * X 4 * X 5 * X 6

theorem Internal.nzProd7_ne_zero : (nzProd7 : MvPolynomial (Fin 7) K) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) (X_ne_zero 3)) (X_ne_zero 4)) (X_ne_zero 5)) (X_ne_zero 6)

theorem Internal.eval_nzProd7_ne_zero {u : Fin 7 → K} (h : MvPolynomial.eval u (nzProd7 : MvPolynomial (Fin 7) K) ≠ 0) :
    ∀ i : Fin 7, u i ≠ 0 := by
  simp only [nzProd7, map_mul, eval_X] at h
  intro i; fin_cases i
  · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))))
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))))
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))))
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  · exact right_ne_zero_of_mul h

theorem Internal.C_mul_X_add_C_ne_zero {α β : K} (hα : α ≠ 0) (i : Fin 7) :
    (C α * X i + C β : MvPolynomial (Fin 7) K) ≠ 0 := fun h0 => by
  have hc := congrArg (fun F : MvPolynomial (Fin 7) K => F.coeff (Finsupp.single i 1)) h0
  change (C α * X i + C β : MvPolynomial (Fin 7) K).coeff (Finsupp.single i 1) = 0 at hc
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C] at hc
  have hne : Finsupp.single i 1 ≠ (0 : Fin 7 →₀ ℕ) := fun h => by
    have := congrArg (fun f : Fin 7 →₀ ℕ => f i) h; simp at this
  simp [hne.symm] at hc; exact hα hc

theorem Internal.X_sub_C_ne_zero (t₀ : K) (i : Fin 7) :
    (X i - C t₀ : MvPolynomial (Fin 7) K) ≠ 0 := fun h0 => by
  have hc := congrArg (fun F : MvPolynomial (Fin 7) K => F.coeff (Finsupp.single i 1)) h0
  change (X i - C t₀ : MvPolynomial (Fin 7) K).coeff (Finsupp.single i 1) = 0 at hc
  rw [coeff_sub, coeff_X, coeff_C] at hc
  have hne : Finsupp.single i 1 ≠ (0 : Fin 7 →₀ ℕ) := fun h => by
    have := congrArg (fun f : Fin 7 →₀ ℕ => f i) h; simp at this
  simp [hne.symm] at hc

theorem Internal.middleEdge_pi1_data
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K}
    (hA_lev : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
      (pivot7Free R) ≠ 0)
    (hf_lev :
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) (const7Free R) *
        aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) (pderiv 1 c₀₂) =
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) (pivot7Free R) *
        aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K)
          (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂))
    (hbl6 : aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 6 (const7Free R) - const7Free R * pderiv 6 (pivot7Free R)) = 0)
    (hbl4 : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 4 (const7Free R) - const7Free R * pderiv 4 (pivot7Free R)) = 0) :
    aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R) ≠ 0 ∧
    aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R) *
        atVar 5 (pderiv 1 c₀₂) =
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) := by
  have hA_ma := pivot7Free_ma hGood.1
  have hB_ma := const7Free_ma hGood.1
  let Pi1 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 1, X 4, X 5, X 6]
  let Pi1_5 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 1, X 4, X 5, X 5]
  let Lev7 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 1, X 5, X 5, X 5]
  have hLev7_A_ne : aeval Lev7 (pivot7Free R) ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval (![X 0, X 1, 0, 0, 0, X 2, 0] : Fin 7 → MvPolynomial (Fin 3) K)) h0
    rw [map_zero, aeval_comp_aeval] at h1
    have hv : (fun i : Fin 7 => aeval (![X 0, X 1, 0, 0, 0, X 2, 0] : Fin 7 → MvPolynomial (Fin 3) K) (Lev7 i)) =
        ![X 0, X 1, X 1, X 1, X 2, X 2, X 2] := by funext i; fin_cases i <;> simp [Lev7]
    rw [hv] at h1; exact hA_lev h1
  have hPi1_5_A_ne : aeval Pi1_5 (pivot7Free R) ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (X 5))) h0
    rw [map_zero, aeval_comp_aeval] at h1
    have hv : (fun i : Fin 7 => aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (X 5)) (Pi1_5 i)) = Lev7 := by
      funext i; fin_cases i <;> simp [Pi1_5, Lev7, update]
    rw [hv] at h1; exact hLev7_A_ne h1
  have hPi1_A_ne : aeval Pi1 (pivot7Free R) ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (X 5))) h0
    rw [map_zero, aeval_comp_aeval] at h1
    have hv : (fun i : Fin 7 => aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (X 5)) (Pi1 i)) = Pi1_5 := by
      funext i; fin_cases i <;> simp [Pi1, Pi1_5, update]
    rw [hv] at h1; exact hPi1_5_A_ne h1
  have hLev7_f : aeval Lev7 (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      aeval Lev7 (pivot7Free R) * atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) := by
    have h1 := congrArg (aeval (![X 0, X 1, X 5] : Fin 3 → MvPolynomial (Fin 7) K)) hf_lev
    rw [map_mul, map_mul, aeval_comp_aeval, aeval_comp_aeval, aeval_comp_aeval, aeval_comp_aeval] at h1
    have hv1 : (fun i : Fin 7 => aeval (![X 0, X 1, X 5] : Fin 3 → MvPolynomial (Fin 7) K)
        ((![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) i)) = Lev7 := by
      funext i; fin_cases i <;> simp [Lev7]
    have hv2 : (fun i : Fin 2 => aeval (![X 0, X 1, X 5] : Fin 3 → MvPolynomial (Fin 7) K)
        ((![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) i)) = ![X 5, 0] := by
      funext i; fin_cases i <;> simp
    rw [hv1, hv2] at h1; exact h1
  have hbl6_Pi1 : aeval Pi1 (pivot7Free R * pderiv 6 (const7Free R) - const7Free R * pderiv 6 (pivot7Free R)) = 0 := by
    have h1 := congrArg (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 3 (X 1))) hbl6
    rw [map_zero, aeval_comp_aeval] at h1
    have hv : (fun i : Fin 7 => aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 3 (X 1))
        ((![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) = Pi1 := by
      funext i; fin_cases i <;> simp [Pi1, update]
    rwa [hv] at h1
  have hstep1 := affine_blind_two_vals (hA_ma 6) (hB_ma 6) (σ := Pi1) rfl hbl6_Pi1 (X 6) (X 5)
  have hupd1 : update Pi1 6 (X 6) = Pi1 := by funext i; fin_cases i <;> simp [Pi1, update]
  have hupd2 : update Pi1 6 (X 5) = Pi1_5 := by funext i; fin_cases i <;> simp [Pi1, Pi1_5, update]
  rw [hupd1, hupd2] at hstep1
  have hbl4_Pi1_5 : aeval Pi1_5 (pivot7Free R * pderiv 4 (const7Free R) - const7Free R * pderiv 4 (pivot7Free R)) = 0 := by
    have h1 := congrArg (aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 5] : Fin 7 → MvPolynomial (Fin 7) K)) hbl4
    rw [map_zero, aeval_comp_aeval] at h1
    have hv : (fun i : Fin 7 => aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 5] : Fin 7 → MvPolynomial (Fin 7) K)
        ((![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) = Pi1_5 := by
      funext i; fin_cases i <;> simp [Pi1_5]
    rwa [hv] at h1
  have hstep2 := affine_blind_two_vals (hA_ma 4) (hB_ma 4) (σ := Pi1_5) rfl hbl4_Pi1_5 (X 4) (X 5)
  have hupd3 : update Pi1_5 4 (X 4) = Pi1_5 := by funext i; fin_cases i <;> simp [Pi1_5, update]
  have hupd4 : update Pi1_5 4 (X 5) = Lev7 := by funext i; fin_cases i <;> simp [Pi1_5, Lev7, update]
  rw [hupd3, hupd4] at hstep2
  have hmul : aeval Pi1_5 (pivot7Free R) * aeval Lev7 (pivot7Free R) *
      (aeval Pi1 (const7Free R) * atVar 5 (pderiv 1 c₀₂) -
        aeval Pi1 (pivot7Free R) * atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) = 0 := by
    linear_combination
      -(aeval Lev7 (pivot7Free R) * atVar 5 (pderiv 1 c₀₂) * hstep1) -
      (aeval Pi1 (pivot7Free R) * atVar 5 (pderiv 1 c₀₂) * hstep2) +
      (aeval Pi1 (pivot7Free R) * aeval Pi1_5 (pivot7Free R) * hLev7_f)
  exact ⟨hPi1_A_ne, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hPi1_5_A_ne hLev7_A_ne))⟩

theorem Internal.middleEdge_deg0_eq_one
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
    (hA_lev : aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K)
      (pivot7Free R) ≠ 0)
    (hPi1_f : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R) *
        atVar 5 (pderiv 1 c₀₂) =
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    c₀₂.degreeOf 0 = 1 := by
  let x : LevelField K := algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 0)
  let p : LevelField K := algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 1)
  let q : LevelField K := algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 2)
  let f5 : Fin 7 → Polynomial (LevelField K) :=
    ![Polynomial.C x, Polynomial.C p, Polynomial.C p, Polynomial.C p, Polynomial.C q, Polynomial.X, Polynomial.C q]
  have hf5_other : ∀ j : Fin 7, j ≠ 5 → ∃ c : LevelField K, f5 j = Polynomial.C c := fun j hj => by
    fin_cases j
    · exact ⟨x, rfl⟩
    · exact ⟨p, rfl⟩
    · exact ⟨p, rfl⟩
    · exact ⟨p, rfl⟩
    · exact ⟨q, rfl⟩
    · exact absurd rfl hj
    · exact ⟨q, rfl⟩
  have hA'd : (aeval f5 (pivot7Free R)).natDegree ≤ 1 :=
    natDegree_aeval_single_X_le_one (pivot7Free_ma hGood.1 5) f5 rfl hf5_other
  have hB'd : (aeval f5 (const7Free R)).natDegree ≤ 1 :=
    natDegree_aeval_single_X_le_one (const7Free_ma hGood.1 5) f5 rfl hf5_other
  have hA'_ne : aeval f5 (pivot7Free R) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval q) h0
    rw [Polynomial.eval_zero] at hev
    have hev_eq : ∀ P : MvPolynomial (Fin 7) K,
        Polynomial.eval q (aeval f5 P) = aeval (lowerLevel7 x p q) P := fun P => by
      induction P using MvPolynomial.induction_on with
      | C r => simp
      | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
      | mul_X a j ha =>
        rw [map_mul, Polynomial.eval_mul, map_mul, ha, aeval_X, aeval_X]
        congr 1; fin_cases j <;> simp [f5, lowerLevel7]
    rw [hev_eq] at hev
    have hvec : aeval (lowerLevel7 x p q) (pivot7Free R) =
        algebraMap (MvPolynomial (Fin 3) K) (LevelField K)
          (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) (pivot7Free R)) := by
      rw [← aeval_levelField_X, aeval_comp_aeval]
      congr 2; funext i
      fin_cases i <;> (dsimp [lowerLevel7, x, p, q]; rw [aeval_X])
    rw [hvec] at hev
    exact hA_lev (IsFractionRing.injective (MvPolynomial (Fin 3) K) (LevelField K) (hev.trans (map_zero _).symm))
  have hid : aeval f5 (pivot7Free R) *
        aeval (![Polynomial.X, 0] : Fin 2 → Polynomial (LevelField K))
          (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) =
      aeval f5 (const7Free R) * aeval (![Polynomial.X, 0] : Fin 2 → Polynomial (LevelField K)) (pderiv 1 c₀₂) := by
    have h1 := congrArg (aeval f5) hPi1_f
    rw [map_mul, map_mul, aeval_comp_aeval, aeval_comp_aeval] at h1
    have hv1 : (fun i : Fin 7 => aeval f5 ((![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) = f5 := by
      funext i; fin_cases i <;> simp [f5]
    have hat5 : ∀ Q : MvPolynomial (Fin 2) K,
        aeval f5 (atVar 5 Q) = aeval (![Polynomial.X, 0] : Fin 2 → Polynomial (LevelField K)) Q := fun Q => by
      rw [atVar, aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [f5]
    rw [hv1, hat5, hat5] at h1
    exact h1.symm
  exact mobius_deg_eq_one_of_deg_le_one hc₂ hdc0 hdc1 hA'_ne hA'd hB'd hid

noncomputable def Internal.evalM1_5 (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) :
    MvPolynomial (Fin 7) K :=
  atVar 2 (pderiv (1 : Fin 2) c₀₂) *
      aeval (![X 0, X 1, X 2, X 2, X 5, X 5, 0] : Fin 7 → MvPolynomial (Fin 7) K) P -
  atVar 2 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) *
      aeval (![X 0, X 1, X 2, X 2, X 5, X 5, 0] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 6 P)

theorem Internal.eval_cleared_affine_var {k : Fin 7} {P : MvPolynomial (Fin 7) K} (hPk : P.degreeOf k ≤ 1)
    {u0 : Fin 7 → K} (hu0k : u0 k = 0) {γ δ : K} (hγ : γ ≠ 0) :
    γ * MvPolynomial.eval u0 P - δ * MvPolynomial.eval u0 (pderiv k P) =
      γ * MvPolynomial.eval (update u0 k (-δ / γ)) P := by
  obtain ⟨hdec, hA, hB⟩ := affine_decomp_var k hPk
  conv_rhs => rw [hdec]
  rw [map_add, map_mul, eval_X, update_self,
      eval_eq_of_degreeOf_eq_zero hA (f := update u0 k (-δ / γ)) (g := u0) (fun j hj => update_of_ne hj _ _),
      eval_eq_of_degreeOf_eq_zero hB (f := update u0 k (-δ / γ)) (g := u0) (fun j hj => update_of_ne hj _ _)]
  have h0B : MvPolynomial.eval u0 (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) k 0) P) =
      MvPolynomial.eval u0 P := by
    rw [eval_aeval]; congr 2; funext j; by_cases hj : j = k
    · subst hj; simp [update, hu0k]
    · simp [update, hj]
  rw [h0B, mul_add, ← mul_assoc, mul_div_cancel₀ _ hγ, neg_mul, add_comm, ← sub_eq_add_neg]

end MiddleEdgeRealization

end

end IntegrableSystems.CubeType.O2ResidualD2Realization
