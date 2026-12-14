module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2RealizationPart2

/-!
# Repeated-level realization and outer-edge algebra

Part 3 of `CubeTypeO2ResidualD2Realization`. Proves the repeated vanishing and nonzero-ratio
bridges, then introduces cleared outer-edge restrictions.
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

section PureLevel2Repeated

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 600000 in
/-- **Lemma 18.2 / Case 4 realization (`A₁ = C₁ = 0`)**:
For any `PolyMA R'` with repeated affine level polynomial
`levelPoly R' = rename embLeft (rename midToLeft M) * (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c)`
(`κ ≠ 0`, `M ≠ 0`), if `A₁ = 0` and `C₁ = 0` at `μ = upperLevel7 p q (κ q + c)` (with
`a₄ = κ (κ q + c) + c`), then ALL quadratic and cubic Taylor hypotheses of Case 4 /
`false_of_pureLevel2_repeated_A1_C1_zero` hold! -/
theorem d2_repeated_A1_C1_zero_realization {R' : MvPolynomial (Fin 8) K} (hR' : PolyMA R')
    {κ c : K} {M : MvPolynomial (Fin 2) K} (hκ : κ ≠ 0) (hM : M ≠ 0)
    (hfac' : levelPoly R' = rename embLeft (rename midToLeft M) *
      (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c))
    {g4 g5 g6 : LevelField K} (hsum : g4 + g5 + g6 = algebraMap K (LevelField K) κ)
    (hA1 :
      let L := LevelField K
      let p : L := algebraMap (MvPolynomial (Fin 3) K) L (X 1)
      let q : L := algebraMap (MvPolynomial (Fin 3) K) L (X 2)
      let y₀ : L := algebraMap K L κ * q + algebraMap K L c
      homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R')) = 0)
    (hC1 :
      let L := LevelField K
      let p : L := algebraMap (MvPolynomial (Fin 3) K) L (X 1)
      let q : L := algebraMap (MvPolynomial (Fin 3) K) L (X 2)
      let y₀ : L := algebraMap K L κ * q + algebraMap K L c
      let a₄ : L := algebraMap K L κ * y₀ + algebraMap K L c
      homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R') +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R')) = 0) :
    let L := LevelField K
    let p : L := algebraMap (MvPolynomial (Fin 3) K) L (X 1)
    let q : L := algebraMap (MvPolynomial (Fin 3) K) L (X 2)
    let y₀ : L := algebraMap K L κ * q + algebraMap K L c
    let a₄ : L := algebraMap K L κ * y₀ + algebraMap K L c
    let μ : Fin 7 → L := upperLevel7 p q y₀
    let Ashift := coefficientShift μ (pivot7Free R')
    let Cshift := coefficientShift μ (const7Free R') + C a₄ * Ashift
    (homogeneousComponent 2 Ashift).degreeOf 0 = 0 ∧
    (homogeneousComponent 2 Cshift).degreeOf 0 = 0 ∧
    (∀ i : Fin 6, (drop0 (homogeneousComponent 2 Ashift)).degreeOf i ≤ 1) ∧
    (∀ i : Fin 6, (drop0 (homogeneousComponent 2 Cshift)).degreeOf i ≤ 1) ∧
    (∀ v : Fin 6 → L,
      let A2 := drop0 (homogeneousComponent 2 Ashift)
      let τold : Fin 6 → L := ![1, 1, 1, g4 + g5 + g6, g4 + g5 + g6, g4 + g5 + g6]
      MvPolynomial.eval (fun i => v i + τold i) A2 - MvPolynomial.eval v A2 - MvPolynomial.eval τold A2 = 0) ∧
    MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 Ashift)) ≠ 0 ∧
    MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 Cshift)) = 0 ∧
    (homogeneousComponent 2 Cshift = 0 → (homogeneousComponent 3 Cshift).degreeOf 0 = 0) ∧
    (∀ i : Fin 6, (drop0 (homogeneousComponent 3 Cshift)).degreeOf i ≤ 1) ∧
    MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 3 Cshift)) ≠ 0 := by
  intro L p q y₀ a₄ μ Ashift Cshift
  set κL : L := algebraMap K L κ
  set cL : L := algebraMap K L c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hM_pq, hA2_R, hC2_R, hC3_R, _⟩ :=
    d2_repeated_affine_levelDatum hR' hκ hM hfac'
  have hκL : κL ≠ 0 := fun h => hκ ((algebraMap K L).injective (h.trans (map_zero _).symm))
  have hAshift_ma : ∀ i : Fin 7, Ashift.degreeOf i ≤ 1 := fun i =>
    degreeOf_coefficientShift_le μ (pivot7Free R') (pivot7Free_ma hR') i
  have hCshift_ma : ∀ i : Fin 7, Cshift.degreeOf i ≤ 1 := fun i => by
    refine le_trans (degreeOf_add_le _ _ _) (max_le
      (degreeOf_coefficientShift_le μ (const7Free R') (const7Free_ma hR') i) ?_)
    refine le_trans (degreeOf_mul_le _ _ _) ?_
    rw [degreeOf_C, zero_add]; exact hAshift_ma i
  -- Derivations on `y₀`, `a₄`, `μ`
  have hdy1 : levelDeriv 1 y₀ = 0 := by
    dsimp only [y₀]; rw [levelDeriv_add, levelDeriv_mul, levelDeriv_algebraMap, levelDeriv_algebraMap,
      show levelDeriv 1 q = 0 from by dsimp only [q]; rw [levelDeriv_X_emb]; simp]
    simp
  have hda1 : levelDeriv 1 a₄ = 0 := by
    dsimp only [a₄]; rw [levelDeriv_add, levelDeriv_mul, levelDeriv_algebraMap, levelDeriv_algebraMap, hdy1]
    simp
  have hdy2 : levelDeriv 2 y₀ = κL := by
    dsimp only [y₀]; rw [levelDeriv_add, levelDeriv_mul, levelDeriv_algebraMap, levelDeriv_algebraMap,
      show levelDeriv 2 q = 1 from by dsimp only [q]; rw [levelDeriv_X_emb]; simp]
    simp [κL]
  have hd1_μ : ∀ r : Fin 7, levelDeriv 1 (μ r) = if r = 0 then (1 : L) else 0 := fun r => by
    fin_cases r
    · change levelDeriv 1 p = 1; dsimp only [p]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 q = 0; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 q = 0; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 q = 0; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 y₀ = 0; exact hdy1
    · change levelDeriv 1 y₀ = 0; exact hdy1
    · change levelDeriv 1 y₀ = 0; exact hdy1
  have hd1_aeval : ∀ Q : MvPolynomial (Fin 7) K, levelDeriv 1 (aeval μ Q) = aeval μ (pderiv 0 Q) := fun Q => by
    rw [levelDeriv_aeval, Finset.sum_eq_single (0 : Fin 7)]
    · simp [hd1_μ]
    · intro r _ hr; simp [hd1_μ, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd2_μ : ∀ r : Fin 7, levelDeriv 2 (μ r) = (![0, 1, 1, 1, κL, κL, κL] : Fin 7 → L) r := fun r => by
    fin_cases r
    · change levelDeriv 2 p = 0; dsimp only [p]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 2 q = 1; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 2 q = 1; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 2 q = 1; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 2 y₀ = κL; exact hdy2
    · change levelDeriv 2 y₀ = κL; exact hdy2
    · change levelDeriv 2 y₀ = κL; exact hdy2
  have hd2_aeval : ∀ Q : MvPolynomial (Fin 7) K,
      levelDeriv 2 (aeval μ Q) =
        ∑ k : Fin 6, (![1, 1, 1, κL, κL, κL] : Fin 6 → L) k * aeval μ (pderiv k.succ Q) := fun Q => by
    rw [levelDeriv_aeval, Fin.sum_univ_succ]
    simp only [hd2_μ, Matrix.cons_val_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ => by fin_cases k <;> rfl
  -- Pointwise vanishing from `hA1` and `hC1`
  have hA1_zero : ∀ j : Fin 7, aeval μ (pderiv j (pivot7Free R')) = 0 := fun j => by
    have hc := congrArg (fun F : MvPolynomial (Fin 7) L => F.coeff (Finsupp.single j 1)) hA1
    change (homogeneousComponent 1 Ashift).coeff (Finsupp.single j 1) = 0 at hc
    rw [homogeneousComponent_one_eq_sum, coeff_sum, Finset.sum_eq_single j] at hc
    · rw [coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one] at hc
      simpa only [Ashift, pderiv_coefficientShift, eval_zero_coefficientShift] using hc
    · intro k _ hkj; rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := fun h =>
        hkj (by have := congrArg (fun f : Fin 7 →₀ ℕ => f k) h; simp [hkj] at this)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC1_zero : ∀ j : Fin 7,
      aeval μ (pderiv j (const7Free R')) + a₄ * aeval μ (pderiv j (pivot7Free R')) = 0 := fun j => by
    have hc := congrArg (fun F : MvPolynomial (Fin 7) L => F.coeff (Finsupp.single j 1)) hC1
    change (homogeneousComponent 1 Cshift).coeff (Finsupp.single j 1) = 0 at hc
    rw [homogeneousComponent_one_eq_sum, coeff_sum, Finset.sum_eq_single j] at hc
    · rw [coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one] at hc
      simpa only [Cshift, Ashift, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero,
        add_zero, pderiv_coefficientShift, eval_C, eval_zero_coefficientShift, map_mul] using hc
    · intro k _ hkj; rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := fun h =>
        hkj (by have := congrArg (fun f : Fin 7 →₀ ℕ => f k) h; simp [hkj] at this)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC_p2 : ∀ i j : Fin 7, MvPolynomial.eval (0 : Fin 7 → L) (pderiv i (pderiv j Cshift)) =
      aeval μ (pderiv i (pderiv j (const7Free R'))) +
        a₄ * aeval μ (pderiv i (pderiv j (pivot7Free R'))) := fun i j => by
    simp only [Cshift, Ashift, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero,
      pderiv_coefficientShift, eval_C, eval_zero_coefficientShift, map_mul]
  have hC_p3 : ∀ i j k : Fin 7, MvPolynomial.eval (0 : Fin 7 → L) (pderiv i (pderiv j (pderiv k Cshift))) =
      aeval μ (pderiv i (pderiv j (pderiv k (const7Free R')))) +
        a₄ * aeval μ (pderiv i (pderiv j (pderiv k (pivot7Free R')))) := fun i j k => by
    simp only [Cshift, Ashift, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero,
      pderiv_coefficientShift, eval_C, eval_zero_coefficientShift, map_mul]
  -- 1. `hA2_d0`, `hC2_d0`
  have hA2_d0 : (homogeneousComponent 2 Ashift).degreeOf 0 = 0 := by
    refine homogeneousComponent_two_degreeOf_zero_eq_zero hAshift_ma fun j => ?_
    dsimp only [Ashift]
    rw [pderiv_coefficientShift, pderiv_coefficientShift, eval_zero_coefficientShift]
    have h := congrArg (levelDeriv 1) (hA1_zero j.succ)
    rwa [hd1_aeval, levelDeriv_zero] at h
  have hC2_d0 : (homogeneousComponent 2 Cshift).degreeOf 0 = 0 := by
    refine homogeneousComponent_two_degreeOf_zero_eq_zero hCshift_ma fun j => ?_
    rw [hC_p2]
    have h := congrArg (levelDeriv 1) (hC1_zero j.succ)
    rwa [levelDeriv_add, levelDeriv_mul, hda1, zero_mul, zero_add, hd1_aeval, hd1_aeval,
      levelDeriv_zero] at h
  -- 2. `hA2_sqfree`, `hC2_sqfree`, `hC3_ma`
  have hA2_sq : ∀ i : Fin 6, (drop0 (homogeneousComponent 2 Ashift)).degreeOf i ≤ 1 := fun i =>
    (degreeOf_drop0_le _ i).trans ((degreeOf_homogeneousComponent_le 2 Ashift i.succ).trans (hAshift_ma i.succ))
  have hC2_sq : ∀ i : Fin 6, (drop0 (homogeneousComponent 2 Cshift)).degreeOf i ≤ 1 := fun i =>
    (degreeOf_drop0_le _ i).trans ((degreeOf_homogeneousComponent_le 2 Cshift i.succ).trans (hCshift_ma i.succ))
  have hC3_ma : ∀ i : Fin 6, (drop0 (homogeneousComponent 3 Cshift)).degreeOf i ≤ 1 := fun i =>
    (degreeOf_drop0_le _ i).trans ((degreeOf_homogeneousComponent_le 3 Cshift i.succ).trans (hCshift_ma i.succ))
  -- 3. `hA2_pol_tau`
  have hA2_pol : ∀ v : Fin 6 → L,
      let A2 := drop0 (homogeneousComponent 2 Ashift)
      let τold : Fin 6 → L := ![1, 1, 1, g4 + g5 + g6, g4 + g5 + g6, g4 + g5 + g6]
      MvPolynomial.eval (fun i => v i + τold i) A2 - MvPolynomial.eval v A2 - MvPolynomial.eval τold A2 = 0 := by
    intro v A2 τold
    rw [eval_polar_drop0_homog2 hAshift_ma v τold]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := congrArg (levelDeriv 2) (hA1_zero j.succ)
    rw [hd2_aeval, levelDeriv_zero] at h
    have hsum_j : ∑ k : Fin 6, τold k * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ Ashift)) = 0 := by
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Ashift, τold]
      rw [pderiv_coefficientShift, pderiv_coefficientShift, eval_zero_coefficientShift,
        pderiv_comm_fin j.succ k.succ (pivot7Free R'), hsum]
    rw [hsum_j, mul_zero]
  -- 4. `hC3_d0`: if `homogeneousComponent 2 Cshift = 0`, apply `levelDeriv 1` to `c_{jk} = 0`!
  have hC3_d0 : homogeneousComponent 2 Cshift = 0 → (homogeneousComponent 3 Cshift).degreeOf 0 = 0 := by
    intro hC2_0
    refine homogeneousComponent_three_degreeOf_zero_eq_zero hCshift_ma fun j k hjk => ?_
    have hjk_0 : aeval μ (pderiv j.succ (pderiv k.succ (const7Free R'))) +
        a₄ * aeval μ (pderiv j.succ (pderiv k.succ (pivot7Free R'))) = 0 := by
      have hc := congrArg (fun F : MvPolynomial (Fin 7) L =>
        F.coeff (Finsupp.single j.succ 1 + Finsupp.single k.succ 1)) hC2_0
      change (homogeneousComponent 2 Cshift).coeff _ = 0 at hc
      rw [coeff_homogeneousComponent, ite_eq_left (by rw [finsupp_degree_eq_sum]; simp [Finset.sum_add_distrib]),
        ← eval_zero_pderiv_pderiv (Fin.succ_injective _ |>.ne hjk) Cshift, hC_p2] at hc
      exact hc
    rw [hC_p3]
    have h := congrArg (levelDeriv 1) hjk_0
    rwa [levelDeriv_add, levelDeriv_mul, hda1, zero_mul, zero_add, hd1_aeval, hd1_aeval, levelDeriv_zero] at h
  exact ⟨hA2_d0, hC2_d0, hA2_sq, hC2_sq, hA2_pol,
    by rw [hA2_R]; exact hM_pq,
    hC2_R, hC3_d0, hC3_ma,
    by rw [hC3_R]; exact neg_ne_zero.mpr (mul_ne_zero hκL hM_pq)⟩

set_option maxHeartbeats 600000 in
omit [CharZero K] in
/-- Helper: linear coefficient of `aeval (initSeries x p q) (rename (lowerFaceMap ℓ) P)` in `PowerSeries (SrcPoly L)`. -/
private theorem coeff_one_aeval_initSeries_rename {L : Type*} [Field L] [Algebra K L]
    (x p q : L) (ℓ : Fin 4) (P : MvPolynomial (Fin 7) K) :
    PowerSeries.coeff 1 (aeval (initSeries x p q) (rename (lowerFaceMap ℓ) P)) =
      ∑ k : Fin 6, C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ P))) *
        X (lowerFace6 ℓ k) := by
  rw [aeval_rename]
  let linVec : Fin 7 → SrcPoly L := Fin.cases (motive := fun _ => SrcPoly L) 0 (fun k => X (lowerFace6 ℓ k))
  have hinit : ∀ i : Fin 7, initSeries x p q (lowerFaceMap ℓ i) =
      PowerSeries.C (C (lowerLevel7 x p q i)) + PowerSeries.X * PowerSeries.C (linVec i) := fun i => by
    fin_cases ℓ <;> fin_cases i <;>
      (dsimp [initSeries, lowerFaceMap, lowerLevel7, lowerFace6, linVec];
       first | rfl | simp only [map_zero, mul_zero, add_zero])
  have hcomp : aeval (initSeries x p q ∘ lowerFaceMap ℓ) P =
      aeval (fun i : Fin 7 => PowerSeries.X * PowerSeries.C (linVec i))
        (coefficientShift (lowerLevel7 x p q) P) := by
    induction P using MvPolynomial.induction_on with
    | C r =>
      have hC : coefficientShift (lowerLevel7 x p q) (C r : MvPolynomial (Fin 7) K) = C (algebraMap K L r) := by
        simp [coefficientShift, shiftHom]
      rw [hC, aeval_C, aeval_C]
      exact IsScalarTower.algebraMap_apply K L (PowerSeries (SrcPoly L)) r
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a j ha =>
      have hX : coefficientShift (lowerLevel7 x p q) (X j : MvPolynomial (Fin 7) K) =
          X j + C (lowerLevel7 x p q j) := by simp [coefficientShift, shiftHom]
      rw [map_mul, map_mul, map_mul, hX, ha, aeval_X, map_add, aeval_X, aeval_C]
      have hC_j : algebraMap L (PowerSeries (SrcPoly L)) (lowerLevel7 x p q j) =
          PowerSeries.C (C (lowerLevel7 x p q j)) := by
        rw [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)), MvPolynomial.algebraMap_eq]; rfl
      rw [hC_j]
      change _ * initSeries x p q (lowerFaceMap ℓ j) = _
      rw [hinit j]; ring
  rw [hcomp]
  have hc1 : ∀ F : MvPolynomial (Fin 7) L,
      PowerSeries.coeff 1 (aeval (fun i : Fin 7 => PowerSeries.X * PowerSeries.C (linVec i)) F) =
        aeval linVec (homogeneousComponent 1 F) := by
    intro F
    induction F using MvPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | monomial m c =>
      have hpow : ∀ (i : Fin 7) (k : ℕ),
          (PowerSeries.X * PowerSeries.C (linVec i)) ^ k =
          PowerSeries.X ^ k * PowerSeries.C ((linVec i) ^ k) :=
        fun i k => by rw [mul_pow, ← map_pow]
      have hprod : (∏ i ∈ m.support, (PowerSeries.X * PowerSeries.C (linVec i)) ^ m i) =
          PowerSeries.X ^ m.degree * PowerSeries.C (∏ i ∈ m.support, (linVec i) ^ m i) := by
        simp_rw [hpow]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod]
        rfl
      have hlhs : aeval (fun i : Fin 7 => PowerSeries.X * PowerSeries.C (linVec i)) (monomial m c) =
          PowerSeries.X ^ m.degree * PowerSeries.C (C c * ∏ i ∈ m.support, (linVec i) ^ m i) := by
        have hC_eq : algebraMap L (PowerSeries (SrcPoly L)) c = PowerSeries.C (C c) := by
          rw [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)), MvPolynomial.algebraMap_eq]; rfl
        rw [aeval_monomial, Finsupp.prod, hprod, hC_eq, map_mul]; ring
      rw [hlhs, PowerSeries.coeff_X_pow_mul']
      by_cases hm1 : m.degree = 1
      · rw [ite_eq_left (le_of_eq hm1), hm1, Nat.sub_self, PowerSeries.coeff_zero_C]
        have hhom : homogeneousComponent 1 (monomial m c) = monomial m c := by
          ext e; rw [coeff_homogeneousComponent, coeff_monomial]
          by_cases hme : m = e
          · subst hme; simp [hm1]
          · split_ifs <;> simp
        rw [hhom, aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq]
      · have hhom : homogeneousComponent 1 (monomial m c) = 0 := by
          ext e; rw [coeff_homogeneousComponent, coeff_monomial]
          by_cases hme : m = e
          · subst hme; simp [hm1]
          · split_ifs <;> simp
        rw [hhom, map_zero]
        split_ifs with hle
        · rw [PowerSeries.coeff_C, ite_eq_right (by omega)]
        · rfl
  rw [hc1, homogeneousComponent_one_eq_sum, map_sum, Fin.sum_univ_succ]
  simp only [linVec, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, Fin.cases_zero, Fin.cases_succ,
    mul_zero, zero_add, pderiv_coefficientShift, eval_zero_coefficientShift]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aeval_def, MvPolynomial.eval_map]

/-- Helper: order-`d` leading coefficient extraction for `aeval U F` in `PowerSeries (SrcPoly L)`
when `∀ i, coeff 0 (U i) = 0` and `∀ j < d, homogeneousComponent j F = 0`. -/
private theorem powerSeries_lead_aeval {L : Type*} [Field L]
    (U : Fin 7 → PowerSeries (SrcPoly L)) (F : MvPolynomial (Fin 7) L) (d : ℕ)
    (hU0 : ∀ i : Fin 7, PowerSeries.coeff 0 (U i) = 0)
    (hFlow : ∀ j < d, homogeneousComponent j F = 0) :
    (∀ j < d, PowerSeries.coeff j (aeval U F) = 0) ∧
    PowerSeries.coeff d (aeval U F) =
      aeval (fun i => PowerSeries.coeff 1 (U i)) (homogeneousComponent d F) := by
  have hcoeff_mon : ∀ (m : Fin 7 →₀ ℕ) (c : L) (r : ℕ),
      (r < m.degree → PowerSeries.coeff r (aeval U (monomial m c)) = 0) ∧
      (r = m.degree → PowerSeries.coeff r (aeval U (monomial m c)) =
        aeval (fun i => PowerSeries.coeff 1 (U i)) (monomial m c)) := by
    intro m c r
    have hpow : ∀ (i : Fin 7) (k : ℕ),
        (∀ j < k, PowerSeries.coeff j (U i ^ k) = 0) ∧
        PowerSeries.coeff k (U i ^ k) = (PowerSeries.coeff 1 (U i)) ^ k := by
      intro i k
      induction k with
      | zero => exact ⟨fun _ hj => by omega, by simp⟩
      | succ k ih =>
        constructor
        · intro j hj
          rw [pow_succ, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab => ?_
          have hsum_ab := Finset.mem_antidiagonal.mp hab
          by_cases ha : ab.1 < k
          · rw [ih.1 ab.1 ha, zero_mul]
          · have hb : ab.2 = 0 := by omega
            rw [hb, hU0 i, mul_zero]
        · rw [pow_succ, pow_succ, PowerSeries.coeff_mul]
          rw [Finset.sum_eq_single (k, 1)]
          · rw [ih.2]
          · intro ab hab hne
            have hsum_ab := Finset.mem_antidiagonal.mp hab
            by_cases ha : ab.1 < k
            · rw [ih.1 ab.1 ha, zero_mul]
            · have hb : ab.2 = 0 := by
                by_contra hb0; apply hne; ext <;> dsimp <;> omega
              rw [hb, hU0 i, mul_zero]
          · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp)) h
    have hprod : ∀ S : Finset (Fin 7),
        (∀ j < ∑ i ∈ S, m i, PowerSeries.coeff j (∏ i ∈ S, U i ^ m i) = 0) ∧
        PowerSeries.coeff (∑ i ∈ S, m i) (∏ i ∈ S, U i ^ m i) =
          ∏ i ∈ S, (PowerSeries.coeff 1 (U i)) ^ m i := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨fun _ hj => by simp at hj, by simp⟩
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
        constructor
        · intro j hj
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab => ?_
          have hsum_ab := Finset.mem_antidiagonal.mp hab
          by_cases h1 : ab.1 < m a
          · rw [(hpow a (m a)).1 ab.1 h1, zero_mul]
          · rw [ih.1 ab.2 (by omega), mul_zero]
        · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (m a, ∑ i ∈ s, m i)]
          · rw [(hpow a (m a)).2, ih.2]
          · intro ab hab hne
            have hsum_ab := Finset.mem_antidiagonal.mp hab
            by_cases h1 : ab.1 < m a
            · rw [(hpow a (m a)).1 ab.1 h1, zero_mul]
            · by_cases h2 : ab.2 < ∑ i ∈ s, m i
              · rw [ih.1 ab.2 h2, mul_zero]
              · exfalso; apply hne; ext <;> dsimp <;> omega
          · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp)) h
    have hC_eq : algebraMap L (PowerSeries (SrcPoly L)) c = PowerSeries.C (C c) := by
      rw [IsScalarTower.algebraMap_apply L (SrcPoly L) (PowerSeries (SrcPoly L)), MvPolynomial.algebraMap_eq]; rfl
    constructor
    · intro hr
      rw [aeval_monomial, Finsupp.prod, hC_eq, PowerSeries.coeff_C_mul, (hprod m.support).1 r hr, mul_zero]
    · intro hr
      rw [aeval_monomial, Finsupp.prod, aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq,
        hC_eq, PowerSeries.coeff_C_mul, hr, show m.degree = ∑ i ∈ m.support, m i from rfl, (hprod m.support).2]
  have hdeg_ge : ∀ m ∈ F.support, d ≤ m.degree := fun m hm => by
    by_contra hlt; push Not at hlt
    have h0 := congrArg (fun P => P.coeff m) (hFlow m.degree hlt)
    change (homogeneousComponent m.degree F).coeff m = 0 at h0
    rw [coeff_homogeneousComponent, ite_eq_left rfl] at h0
    exact mem_support_iff.mp hm h0
  constructor
  · intro j hj
    rw [F.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => (hcoeff_mon m (F.coeff m) j).1 (lt_of_lt_of_le hj (hdeg_ge m hm))
  · conv_lhs => rw [F.as_sum, map_sum, map_sum]
    have hhom_sum : homogeneousComponent d F =
        ∑ m ∈ F.support, if m.degree = d then monomial m (F.coeff m) else 0 := by
      ext e; rw [coeff_homogeneousComponent, coeff_sum]
      by_cases he : e ∈ F.support
      · rw [Finset.sum_eq_single e]
        · split_ifs <;> simp
        · intro m _ hme; split_ifs <;> simp [coeff_monomial, hme]
        · intro h; exact absurd he h
      · rw [mem_support_iff, not_not] at he
        rw [he, ite_self]
        symm; refine Finset.sum_eq_zero fun m hm => ?_
        have hme : m ≠ e := fun h => by subst h; exact mem_support_iff.mp hm he
        split_ifs <;> simp [coeff_monomial, hme]
    rw [hhom_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases hmd : m.degree = d
    · rw [ite_eq_left hmd]; exact (hcoeff_mon m (F.coeff m) d).2 hmd.symm
    · rw [ite_eq_right hmd, map_zero]
      have hlt : d < m.degree := lt_of_le_of_ne (hdeg_ge m hm) (Ne.symm hmd)
      exact (hcoeff_mon m (F.coeff m) d).1 hlt

set_option maxHeartbeats 1200000 in
/-- **Proposition 14.2 (Part 1) + Lemma 18.2 — Private-singleton `θ_p = 0` and quadratic ratio bridge**:
In the repeated affine setting (`levelPoly R' = M(x, p)(q - κ p - c)²(y - κ q - c)`), if
`G' = ![0, 0, 0, g4, g5, g6]` with `g4 ≠ 0, g6 ≠ 0, g4 + g5 + g6 = κ`, and if `A₁` is a nonzero
right-difference form (`A₁ = C d4 * X 4 + C d5 * X 5 + C d6 * X 6`, `d4 + d5 + d6 = 0`,
`d4 ≠ 0 ∨ d5 ≠ 0 ∨ d6 ≠ 0`) with `C₁ = C k * A₁` (`k ≠ 0`), then for `θ = a₄ - k` and
`Dshift = Bshift + C θ * Ashift`:
1. `D₀ = 0`, `D₁ = 0`, `levelDeriv 1 θ = 0`, `(homogeneousComponent 2 Dshift).degreeOf 0 = 0`,
2. `Q := drop0 (homogeneousComponent 2 Dshift)` is homogeneous of degree 2, squarefree, and
   satisfies `eval ![0, 0, 0, 1, 1, 1] Q = -(k * M(p, q)) ≠ 0`,
3. Under the right-scaled variables `scaleRight6 κL`, `Q' = aeval (scaleRight6 κL) Q` and
   `T' = C (κL * d4) * X 3 + C (κL * d5) * X 4 + C (κL * d6) * X 5` satisfy the all-pairs
   quadratic-over-linear cross identity `Q'(V_l) * T'(V_m) = Q'(V_m) * T'(V_l)` for `u = g4/κL, w = g5/κL, v = g6/κL`
   (the exact input to `right_diff_quad_eq_zero` in `PureRepeated`, which forces `Q' = 0` and
   contradicts `eval ![0, 0, 0, 1, 1, 1] Q ≠ 0`!). -/
theorem d2_repeated_A1_ne_zero_k_ne_zero_bridge
    {R' : MvPolynomial (Fin 8) K} (hR' : PolyMA R') (hGA' : GenericAgree (evalP R'))
    {κ c : K} {M : MvPolynomial (Fin 2) K} (hκ : κ ≠ 0) (hM : M ≠ 0)
    (hfac' : levelPoly R' = rename embLeft (rename midToLeft M) *
      (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c))
    {g4 g5 g6 k d4 d5 d6 : LevelField K}
    (hg4 : g4 ≠ 0) (hg6 : g6 ≠ 0) (hsum : g4 + g5 + g6 = algebraMap K (LevelField K) κ)
    (hk : k ≠ 0) (hd_sum : d4 + d5 + d6 = 0) (hd_ne : d4 ≠ 0 ∨ d5 ≠ 0 ∨ d6 ≠ 0)
    (hgrad :
      let L := LevelField K
      let emb := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let y₀ : L := algebraMap K L κ * q + algebraMap K L c
      ∀ j : Fin 6,
        eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv j.succ (const7Free R'))) +
        y₀ * eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv j.succ (pivot7Free R'))) =
        -(eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R')) *
          (![0, 0, 0, g4, g5, g6] : Fin 6 → L) j))
    (hA1_eq :
      let L := LevelField K
      let p : L := algebraMap (MvPolynomial (Fin 3) K) L (X 1)
      let q : L := algebraMap (MvPolynomial (Fin 3) K) L (X 2)
      let y₀ : L := algebraMap K L κ * q + algebraMap K L c
      homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R')) =
        C d4 * X 4 + C d5 * X 5 + C d6 * X 6)
    (hC1_eq :
      let L := LevelField K
      let p : L := algebraMap (MvPolynomial (Fin 3) K) L (X 1)
      let q : L := algebraMap (MvPolynomial (Fin 3) K) L (X 2)
      let y₀ : L := algebraMap K L κ * q + algebraMap K L c
      let a₄ : L := algebraMap K L κ * y₀ + algebraMap K L c
      homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R') +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R')) =
        C k * homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R'))) :
    let L := LevelField K
    let p : L := algebraMap (MvPolynomial (Fin 3) K) L (X 1)
    let q : L := algebraMap (MvPolynomial (Fin 3) K) L (X 2)
    let κL : L := algebraMap K L κ
    let y₀ : L := κL * q + algebraMap K L c
    let a₄ : L := κL * y₀ + algebraMap K L c
    let μ : Fin 7 → L := upperLevel7 p q y₀
    let Ashift := coefficientShift μ (pivot7Free R')
    let Dshift := coefficientShift μ (const7Free R') + C (a₄ - k) * Ashift
    let Q := drop0 (homogeneousComponent 2 Dshift)
    let scaleR : Fin 6 → MvPolynomial (Fin 6) L := ![X 0, X 1, X 2, C κL * X 3, C κL * X 4, C κL * X 5]
    let Q' := aeval scaleR Q
    let u := g4 / κL; let w := g5 / κL; let v := g6 / κL
    let V : Fin 4 → Fin 6 → MvPolynomial (Fin 6) L :=
      let p0 := C u * X 0 + C w * X 1 + C v * X 3
      let p1 := C u * X 0 + C w * X 2 + C v * X 4
      let p2 := C u * X 1 + C w * X 2 + C v * X 5
      let p3 := C u * X 3 + C w * X 4 + C v * X 5
      ![![X 0, X 1, X 2, p0, p1, p2],
        ![X 0, X 3, X 4, p0, p1, p3],
        ![X 1, X 3, X 5, p0, p2, p3],
        ![X 2, X 4, X 5, p1, p2, p3]]
    let T' : MvPolynomial (Fin 6) L := C (κL * d4) * X 3 + C (κL * d5) * X 4 + C (κL * d6) * X 5
    levelDeriv 1 (a₄ - k) = 0 ∧
    (homogeneousComponent 2 Dshift).degreeOf 0 = 0 ∧
    Q'.IsHomogeneous 2 ∧
    (∀ i : Fin 6, Q'.degreeOf i ≤ 1) ∧
    MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) Q ≠ 0 ∧
    (∀ l m : Fin 4, aeval (V l) Q' * aeval (V m) T' = aeval (V m) Q' * aeval (V l) T') := by
  have _ := hsum
  intro L p q κL y₀ a₄ μ Ashift Dshift Q scaleR Q' u w v V T'
  set x : L := algebraMap (MvPolynomial (Fin 3) K) L (X 0)
  set cL : L := algebraMap K L c
  classical
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨ha₀_ne, hsol_a, _, _, _, hA0, hC0, _, _, _, _, hM_pq, _, _, _, hD2_R⟩ :=
    d2_repeated_affine_levelDatum hR' hκ hM hfac'
  have hκL : κL ≠ 0 := fun h => hκ ((algebraMap K L).injective (h.trans (map_zero _).symm))
  have ha₀ : MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R')) ≠ 0 := by
    simpa only [aeval_def, MvPolynomial.eval_map] using ha₀_ne
  have hsol : MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R')) +
      y₀ * MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R')) = 0 := by
    simpa only [aeval_def, MvPolynomial.eval_map] using hsol_a
  -- `D₀ = 0`, `D₁ = 0`
  have hD0 : homogeneousComponent 0 Dshift = 0 := by
    have hsplit : Dshift = (coefficientShift μ (const7Free R') + C a₄ * Ashift) - C k * Ashift := by
      dsimp only [Dshift]; rw [map_sub]; ring
    rw [hsplit, map_sub, homogeneousComponent_C_mul, hC0, hA0, mul_zero, sub_self]
  have hD1 : homogeneousComponent 1 Dshift = 0 := by
    have hsplit : Dshift = (coefficientShift μ (const7Free R') + C a₄ * Ashift) - C k * Ashift := by
      dsimp only [Dshift]; rw [map_sub]; ring
    rw [hsplit, map_sub, homogeneousComponent_C_mul, hC1_eq, sub_self]
  -- Multiaffinity of `Dshift` and `D₂ = -C (levelDeriv 1 (a₄ - k)) * X 0 * A₁ + rename Fin.succ Q`!
  have hDshift_ma : ∀ i : Fin 7, Dshift.degreeOf i ≤ 1 := fun i => by
    refine le_trans (degreeOf_add_le _ _ _) (max_le
      (degreeOf_coefficientShift_le μ (const7Free R') (const7Free_ma hR') i) ?_)
    refine le_trans (degreeOf_mul_le _ _ _) ?_
    rw [degreeOf_C, zero_add]
    exact degreeOf_coefficientShift_le μ (pivot7Free R') (pivot7Free_ma hR') i
  have hD1_zero : ∀ j : Fin 7,
      aeval μ (pderiv j (const7Free R')) + (a₄ - k) * aeval μ (pderiv j (pivot7Free R')) = 0 := fun j => by
    have hc := congrArg (fun F : MvPolynomial (Fin 7) L => F.coeff (Finsupp.single j 1)) hD1
    change (homogeneousComponent 1 Dshift).coeff (Finsupp.single j 1) = 0 at hc
    rw [homogeneousComponent_one_eq_sum, coeff_sum, Finset.sum_eq_single j] at hc
    · rw [coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one] at hc
      simpa only [Dshift, Ashift, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero,
        add_zero, pderiv_coefficientShift, eval_C, eval_zero_coefficientShift, map_mul] using hc
    · intro r _ hrj; rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single r 1 ≠ Finsupp.single j 1 := fun h =>
        hrj (by have := congrArg (fun f : Fin 7 →₀ ℕ => f r) h; simp [hrj] at this)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdy1 : levelDeriv 1 y₀ = 0 := by
    dsimp only [y₀]; rw [levelDeriv_add, levelDeriv_mul, levelDeriv_algebraMap, levelDeriv_algebraMap,
      show levelDeriv 1 q = 0 from by dsimp only [q]; rw [levelDeriv_X_emb]; simp]
    simp
  have hd1_μ : ∀ r : Fin 7, levelDeriv 1 (μ r) = if r = 0 then (1 : L) else 0 := fun r => by
    fin_cases r
    · change levelDeriv 1 p = 1; dsimp only [p]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 q = 0; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 q = 0; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 q = 0; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 y₀ = 0; exact hdy1
    · change levelDeriv 1 y₀ = 0; exact hdy1
    · change levelDeriv 1 y₀ = 0; exact hdy1
  have hd1_aeval : ∀ P : MvPolynomial (Fin 7) K, levelDeriv 1 (aeval μ P) = aeval μ (pderiv 0 P) := fun P => by
    rw [levelDeriv_aeval, Finset.sum_eq_single (0 : Fin 7)]
    · simp [hd1_μ]
    · intro r _ hr; simp [hd1_μ, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  set θ_p : L := levelDeriv 1 (a₄ - k)
  -- Differentiate `hD1_zero j.succ` by `levelDeriv 1` -> `D₂`'s `X 0 * X j.succ` coeff is `-θ_p * (A₁)_{j.succ}`!
  have hD2_0j : ∀ j : Fin 6,
      MvPolynomial.eval (0 : Fin 7 → L) (pderiv 0 (pderiv j.succ Dshift)) =
        -(θ_p * aeval μ (pderiv j.succ (pivot7Free R'))) := fun j => by
    have h := congrArg (levelDeriv 1) (hD1_zero j.succ)
    rw [levelDeriv_add, levelDeriv_mul, hd1_aeval, hd1_aeval, levelDeriv_zero] at h
    have hp2 : MvPolynomial.eval (0 : Fin 7 → L) (pderiv 0 (pderiv j.succ Dshift)) =
        aeval μ (pderiv 0 (pderiv j.succ (const7Free R'))) +
          (a₄ - k) * aeval μ (pderiv 0 (pderiv j.succ (pivot7Free R'))) := by
      dsimp only [Dshift, Ashift]
      simp only [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
        map_mul, eval_C]
      rw [pderiv_coefficientShift, pderiv_coefficientShift, pderiv_coefficientShift, pderiv_coefficientShift,
        eval_zero_coefficientShift, eval_zero_coefficientShift]
    rw [hp2]; linear_combination h
  have hD2_decomp : homogeneousComponent 2 Dshift =
      -(C θ_p * X 0 * homogeneousComponent 1 Ashift) + rename Fin.succ Q := by
    ext m
    rw [coeff_add, coeff_neg]
    by_cases hm0 : m 0 = 0
    · -- `m 0 = 0`: the `X 0` term vanishes and `rename Fin.succ Q` matches `homogeneousComponent 2 Dshift`!
      have hterm0 : (C θ_p * X 0 * homogeneousComponent 1 Ashift).coeff m = 0 := by
        rw [mul_assoc, coeff_C_mul, coeff_X_mul']
        rw [ite_eq_right (by simp [hm0]), mul_zero]
      rw [hterm0, neg_zero, zero_add]
      have hm_eq : m = Finsupp.mapDomain Fin.succ (Finsupp.comapDomain Fin.succ m (Fin.succ_injective _).injOn) := by
        ext r; refine Fin.cases ?_ (fun i => ?_) r
        · rw [hm0, Finsupp.mapDomain_of_notMem_range]; intro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
        · rw [mapDomain_succ_apply, Finsupp.comapDomain_apply]
      conv_rhs => rw [hm_eq]
      rw [coeff_rename_mapDomain Fin.succ (Fin.succ_injective _),
        show Q = drop0 (homogeneousComponent 2 Dshift) from rfl, coeff_drop0, ← hm_eq]
    · -- `m 0 ≠ 0`: `rename Fin.succ Q` has coeff 0!
      have hren0 : (rename Fin.succ Q).coeff m = 0 := by
        by_contra hne
        obtain ⟨n, hn1, _⟩ := coeff_rename_ne_zero _ _ _ hne
        have : m 0 = 0 := by
          rw [← hn1, Finsupp.mapDomain_of_notMem_range]; intro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
        exact hm0 this
      rw [hren0, add_zero, coeff_homogeneousComponent]
      by_cases hvalid : m.degree = 2 ∧ ∀ i : Fin 7, m i ≤ 1
      · obtain ⟨hdeg2, hle1⟩ := hvalid
        rw [ite_eq_left hdeg2]
        have hm0_1 : m 0 = 1 := by have := hle1 0; omega
        have hex : ∃ j : Fin 6, m = Finsupp.single 0 1 + Finsupp.single j.succ 1 := by
          have hsum' : ∑ i : Fin 7, m i = 2 := by rw [← finsupp_degree_eq_sum]; exact hdeg2
          rw [Fin.sum_univ_succ, hm0_1] at hsum'
          have hexj : ∃ j : Fin 6, m j.succ ≠ 0 := by
            by_contra hall; push Not at hall
            have : ∑ j : Fin 6, m j.succ = 0 := Finset.sum_eq_zero fun j _ => hall j
            omega
          obtain ⟨j, hj⟩ := hexj
          have hmj : m j.succ = 1 := by have := hle1 j.succ; omega
          refine ⟨j, Finsupp.ext fun r => ?_⟩
          refine Fin.cases (by simp [hm0_1]) (fun s => ?_) r
          by_cases hsj : s = j
          · subst hsj; simp [hmj]
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero s),
              Finsupp.single_eq_of_ne (Fin.succ_injective _ |>.ne hsj), add_zero]
            by_contra hs0
            have hsum2 : m j.succ + m s.succ ≤ ∑ l : Fin 6, m l.succ :=
              Finset.add_le_sum (f := fun l : Fin 6 => m l.succ) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ j) (Finset.mem_univ s) (Ne.symm hsj)
            omega
        obtain ⟨j, rfl⟩ := hex
        rw [← eval_zero_pderiv_pderiv (Fin.succ_ne_zero j).symm Dshift, hD2_0j j]
        rw [mul_assoc, coeff_C_mul, coeff_X_mul']
        have hpos0 : (0 : Fin 7) ∈ (Finsupp.single (0 : Fin 7) 1 + Finsupp.single j.succ 1).support := by
          simp [Finsupp.mem_support_iff]
        rw [ite_eq_left hpos0]
        have hsub0 : (Finsupp.single (0 : Fin 7) 1 + Finsupp.single j.succ 1) - Finsupp.single 0 1 =
            Finsupp.single j.succ 1 := by
          ext r; simp only [Finsupp.tsub_apply, Finsupp.add_apply]
          by_cases hr0 : r = 0
          · subst hr0; simp
          · rw [Finsupp.single_eq_of_ne hr0]; omega
        rw [hsub0, coeff_homogeneousComponent, ite_eq_left (by simp), ← eval_zero_pderiv,
          show Ashift = coefficientShift μ (pivot7Free R') from rfl, pderiv_coefficientShift,
          eval_zero_coefficientShift]
      · have hlhs : (if m.degree = 2 then Dshift.coeff m else 0) = 0 := by
          split_ifs with hd
          · by_contra hne
            exact hvalid ⟨hd, fun i => (le_degreeOf_of_mem_support i (mem_support_iff.mpr hne)).trans (hDshift_ma i)⟩
          · rfl
        rw [hlhs, eq_comm, neg_eq_zero, mul_assoc, coeff_C_mul, coeff_X_mul']
        split_ifs with h1
        · have hA1_0 : (homogeneousComponent 1 Ashift).coeff (m - Finsupp.single 0 1) = 0 := by
            rw [coeff_homogeneousComponent]
            split_ifs with hd1
            · by_cases hm0_1 : m 0 = 1
              · exfalso; apply hvalid
                have hrest : ∑ i : Fin 6, ((m - Finsupp.single (0 : Fin 7) 1 : Fin 7 →₀ ℕ) i.succ) = ∑ i : Fin 6, m i.succ :=
                  Finset.sum_congr rfl fun i _ => by simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)]
                have h0' : (m - Finsupp.single (0 : Fin 7) 1 : Fin 7 →₀ ℕ) 0 = 0 := by simp [Finsupp.tsub_apply, hm0_1]
                have hdeg_m : m.degree = 2 := by
                  rw [finsupp_degree_eq_sum] at hd1 ⊢
                  rw [Fin.sum_univ_succ] at hd1 ⊢
                  rw [h0', zero_add, hrest] at hd1; omega
                refine ⟨hdeg_m, fun i => ?_⟩
                refine Fin.cases (by omega) (fun r => ?_) i
                have hle : m r.succ ≤ ∑ s : Fin 6, m s.succ :=
                  Finset.single_le_sum (f := fun s : Fin 6 => m s.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
                have hsum' : ∑ s : Fin 6, m s.succ = 1 := by
                  rw [finsupp_degree_eq_sum, Fin.sum_univ_succ] at hd1
                  rw [h0', zero_add, hrest] at hd1; exact hd1
                omega
              · have h0_pos : (m - Finsupp.single (0 : Fin 7) 1 : Fin 7 →₀ ℕ) 0 ≥ 1 := by
                  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
                have hA1_d0 : (homogeneousComponent 1 Ashift).degreeOf 0 = 0 := by
                  rw [hA1_eq]; apply Nat.eq_zero_of_le_zero
                  refine le_trans (degreeOf_add_le _ _ _) (max_le (le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)) ?_)
                  all_goals refine le_trans (degreeOf_mul_le _ _ _) ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp
                by_contra hne
                have hle := le_degreeOf_of_mem_support (0 : Fin 7) (mem_support_iff.mpr
                  (show (homogeneousComponent 1 Ashift).coeff (m - Finsupp.single 0 1) ≠ 0 by
                    rw [coeff_homogeneousComponent, ite_eq_left hd1]; exact hne))
                rw [hA1_d0] at hle; omega
            · rfl
          rw [hA1_0, mul_zero]
        · rw [mul_zero]
  -- Extract `PowerSeries.coeff 0` and `coeff 1` of `lowSolveSeries hR' ha₀ ℓ - C (C y₀)`!
  have hlow_jet : ∀ ℓ : Fin 4,
      PowerSeries.coeff 0 (lowSolveSeries hR' ha₀ ℓ - PowerSeries.C (C y₀)) = 0 ∧
      PowerSeries.coeff 1 (lowSolveSeries hR' ha₀ ℓ - PowerSeries.C (C y₀)) =
        C g4 * X (lowerFace6 ℓ 3) + C g5 * X (lowerFace6 ℓ 4) + C g6 * X (lowerFace6 ℓ 5) := by
    intro ℓ
    set yS := lowSolveSeries hR' ha₀ ℓ - PowerSeries.C (C y₀)
    have hmul_eq : lowASeries R' x p q ℓ * yS =
        -(lowBSeries R' x p q ℓ + PowerSeries.C (C y₀) * lowASeries R' x p q ℓ) := by
      dsimp only [yS]
      rw [mul_sub, lowASeries_mul_lowSolveSeries hR' ha₀ ℓ]; ring
    have ha0_eq : PowerSeries.coeff 0 (lowASeries R' x p q ℓ) =
        C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R'))) := by
      simpa using constantCoeff_lowASeries hR' x p q ℓ
    have hRHS_0 : PowerSeries.coeff 0 (lowBSeries R' x p q ℓ + PowerSeries.C (C y₀) * lowASeries R' x p q ℓ) = 0 := by
      have hB0 : PowerSeries.coeff 0 (lowBSeries R' x p q ℓ) =
          C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R'))) := by
        have hhom : (PowerSeries.constantCoeff (R := SrcPoly L)).comp
            (aeval (initSeries x p q) : MvPolynomial (Fin 11) K →ₐ[K] PowerSeries (SrcPoly L)).toRingHom =
            (C : L →+* SrcPoly L).comp ((MvPolynomial.eval (lowerLevel11 x p q)).comp
              (MvPolynomial.map (algebraMap K L))) := by
          apply MvPolynomial.ringHom_ext
          · intro r
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
              MvPolynomial.map_C, eval_C]
            rfl
          · intro i; fin_cases i <;> simp [initSeries, lowerLevel11]
        have h1 := RingHom.congr_fun hhom (lowerB (evalP R') ℓ)
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        change (PowerSeries.constantCoeff (R := SrcPoly L)) (aeval (initSeries x p q) (lowerB (evalP R') ℓ)) = _
        rw [show (PowerSeries.constantCoeff (R := SrcPoly L)) (aeval (initSeries x p q) (lowerB (evalP R') ℓ)) =
            C (MvPolynomial.eval (lowerLevel11 x p q) (MvPolynomial.map (algebraMap K L) (lowerB (evalP R') ℓ))) from h1,
          lowerB_eq_rename hR' ℓ, map_rename, eval_rename]
        have hc : lowerLevel11 x p q ∘ lowerFaceMap ℓ = lowerLevel7 x p q := by
          funext i; fin_cases ℓ <;> fin_cases i <;> rfl
        rw [hc]
      rw [map_add, PowerSeries.coeff_C_mul, ha0_eq, hB0, ← map_mul, ← map_add, hsol, map_zero]
    have hRHS_1 : PowerSeries.coeff 1 (lowBSeries R' x p q ℓ + PowerSeries.C (C y₀) * lowASeries R' x p q ℓ) =
        -(C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R'))) *
          (C g4 * X (lowerFace6 ℓ 3) + C g5 * X (lowerFace6 ℓ 4) + C g6 * X (lowerFace6 ℓ 5))) := by
      rw [map_add, PowerSeries.coeff_C_mul, lowBSeries, lowASeries, lowerB_eq_rename hR' ℓ,
        lowerA_eq_rename hR' ℓ, coeff_one_aeval_initSeries_rename, coeff_one_aeval_initSeries_rename,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin 6,
          C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv j.succ (const7Free R')))) * X (lowerFace6 ℓ j) +
          C y₀ * (C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv j.succ (pivot7Free R')))) * X (lowerFace6 ℓ j)) =
          -(C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R'))) *
            (C ((![0, 0, 0, g4, g5, g6] : Fin 6 → L) j) * X (lowerFace6 ℓ j))) := fun j => by
        have hg := hgrad j
        have hC := congrArg (C : L →+* SrcPoly L) hg
        rw [map_add, map_mul, map_neg, map_mul] at hC
        change C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv j.succ (const7Free R')))) +
          C y₀ * C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv j.succ (pivot7Free R')))) =
          -(C (MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R'))) *
            C ((![0, 0, 0, g4, g5, g6] : Fin 6 → L) j)) at hC
        linear_combination X (lowerFace6 ℓ j) * hC
      simp_rw [hterm]
      rw [Fin.sum_univ_six]
      change -(C _ * (C 0 * _)) + -(C _ * (C 0 * _)) + -(C _ * (C 0 * _)) +
        -(C _ * (C g4 * _)) + -(C _ * (C g5 * _)) + -(C _ * (C g6 * _)) = _
      simp only [map_zero, zero_mul, mul_zero, neg_zero, zero_add]
      ring
    have hy0 : PowerSeries.coeff 0 yS = 0 := by
      have h0 := congrArg (PowerSeries.coeff 0) hmul_eq
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        ha0_eq, map_neg, hRHS_0, neg_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (C_ne_zero.mpr ha₀)
    have hy1 : PowerSeries.coeff 1 yS =
        C g4 * X (lowerFace6 ℓ 3) + C g5 * X (lowerFace6 ℓ 4) + C g6 * X (lowerFace6 ℓ 5) := by
      have h1 := congrArg (PowerSeries.coeff 1) hmul_eq
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, ha0_eq, hy0, mul_zero, add_zero, map_neg, hRHS_1, neg_neg] at h1
      exact mul_left_cancel₀ (C_ne_zero.mpr ha₀) h1
    exact ⟨hy0, hy1⟩
  -- Apply `powerSeries_lead_aeval` to `U l = upperInputSeries hR' ha₀ y₀ l`, `Ashift` (`d = 1`), and `Dshift` (`d = 2`)!
  let U := upperInputSeries hR' ha₀ y₀
  have hU0 : ∀ (l : Fin 4) (i : Fin 7), PowerSeries.coeff 0 (U l i) = 0 := fun l i => by
    have hX0 : ∀ a : SrcPoly L, PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.C a) = 0 := fun a => by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    fin_cases l <;> fin_cases i <;>
      first | exact hX0 _ | exact (hlow_jet _).1
  let u1 : Fin 4 → Fin 7 → SrcPoly L := fun l i => PowerSeries.coeff 1 (U l i)
  have hU1_0 : ∀ l : Fin 4, u1 l 0 = X (Fin.castAdd 6 l) := fun l => by
    have hX1 : ∀ a : SrcPoly L, PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C a) = a := fun a => by
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C]
    fin_cases l <;> exact hX1 _
  -- Map `Fin 6 → Fin 10` (`Fin.natAdd 4`) embedding `MvPolynomial (Fin 6) L` into `SrcPoly L`!
  let emb6 : Fin 6 → Fin 10 := Fin.natAdd 4
  have hU1_succ : ∀ (l : Fin 4) (j : Fin 6),
      u1 l j.succ = rename emb6 (aeval (V l) (scaleR j)) := by
    intro l j
    have hX1 : ∀ a : SrcPoly L, PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.C a) = a := fun a => by
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C]
    have hmul_div : ∀ a : L, C κL * C (a / κL) = (C a : SrcPoly L) := fun a => by
      rw [← map_mul, mul_div_cancel₀ _ hκL]
    have hmul_inv1 : ∀ a : L, C κL * C (a * κL⁻¹) = (C a : SrcPoly L) := fun a => by
      rw [← map_mul, mul_comm a κL⁻¹, ← mul_assoc, mul_inv_cancel₀ hκL, one_mul]
    have hmul_inv2 : ∀ a : L, C κL * C (κL⁻¹ * a) = (C a : SrcPoly L) := fun a => by
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hκL, one_mul]
    fin_cases l <;> fin_cases j <;> (
      dsimp [u1, U, upperInputSeries, V, scaleR, u, w, v, emb6, lowerFace6]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hX1, (hlow_jet 0).2, (hlow_jet 1).2, (hlow_jet 2).2, (hlow_jet 3).2,
        map_add, map_mul, bind₁_X_right, bind₁_C_right,
        rename_X, rename_C,
        mul_add, ← mul_assoc, hmul_div, Fin.natAdd]
      rfl)
  -- Order-3 cross identity in `SrcPoly L`:
  have hcr_3 : ∀ l m : Fin 4,
      aeval (u1 l) (homogeneousComponent 1 Ashift) * aeval (u1 m) (homogeneousComponent 2 Dshift) =
      aeval (u1 m) (homogeneousComponent 1 Ashift) * aeval (u1 l) (homogeneousComponent 2 Dshift) := by
    intro l m
    have hcr := cross_upperInputSeries hR' hGA' ha₀ y₀ l m
    have hcr_AD : aeval (U l) Ashift * aeval (U m) Dshift = aeval (U m) Ashift * aeval (U l) Dshift := by
      dsimp only [Dshift, Ashift, U]; simp only [map_add, map_mul, aeval_C]; linear_combination hcr
    have hA_l := powerSeries_lead_aeval (U l) Ashift 1 (hU0 l) (fun j hj => by have : j = 0 := (by omega); subst this; exact hA0)
    have hA_m := powerSeries_lead_aeval (U m) Ashift 1 (hU0 m) (fun j hj => by have : j = 0 := (by omega); subst this; exact hA0)
    have hD_l := powerSeries_lead_aeval (U l) Dshift 2 (hU0 l) (fun j hj => by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption)
    have hD_m := powerSeries_lead_aeval (U m) Dshift 2 (hU0 m) (fun j hj => by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption)
    have h3 := congrArg (PowerSeries.coeff 3) hcr_AD
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at h3
    have hsum3 : ∀ (f g : PowerSeries (SrcPoly L)),
        PowerSeries.coeff 0 f = 0 → PowerSeries.coeff 0 g = 0 → PowerSeries.coeff 1 g = 0 →
        ∑ x ∈ Finset.antidiagonal 3, PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g =
          PowerSeries.coeff 1 f * PowerSeries.coeff 2 g := fun f g hf0 hg0 hg1 => by
      rw [Finset.sum_eq_single (1, 2)]
      · intro ab hab hne
        have hsum_ab := Finset.mem_antidiagonal.mp hab
        have hne' : ab.1 ≠ 1 ∨ ab.2 ≠ 2 := by
          by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        rcases (by omega : ab.1 = 0 ∨ ab.2 = 0 ∨ ab.2 = 1) with h | h | h
        · rw [h, hf0, zero_mul]
        · rw [h, hg0, mul_zero]
        · rw [h, hg1, mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp)) h
    rw [hsum3 _ _ (hA_l.1 0 (by omega)) (hD_m.1 0 (by omega)) (hD_m.1 1 (by omega)),
        hsum3 _ _ (hA_m.1 0 (by omega)) (hD_l.1 0 (by omega)) (hD_l.1 1 (by omega)),
        hA_l.2, hA_m.2, hD_l.2, hD_m.2] at h3
    exact h3
  -- Express `aeval (u1 l) (homogeneousComponent 1 Ashift)` and `aeval (u1 l) (rename Fin.succ Q)` via `rename emb6`!
  have hA1_u1 : ∀ l : Fin 4,
      aeval (u1 l) (homogeneousComponent 1 Ashift) = rename emb6 (aeval (V l) T') := fun l => by
    rw [hA1_eq]
    simp only [T', map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
      show (4 : Fin 7) = (3 : Fin 6).succ from rfl, show (5 : Fin 7) = (4 : Fin 6).succ from rfl,
      show (6 : Fin 7) = (5 : Fin 6).succ from rfl, hU1_succ]
    simp only [scaleR, map_mul, aeval_C, aeval_X, rename_C, MvPolynomial.algebraMap_eq,
      Matrix.cons_val]
    ring
  have hQ_u1 : ∀ l : Fin 4,
      aeval (u1 l) (rename Fin.succ Q) = rename emb6 (aeval (V l) Q') := fun l => by
    rw [aeval_rename]
    have hfun : u1 l ∘ Fin.succ = fun j : Fin 6 => rename emb6 (aeval (V l) (scaleR j)) := by
      funext j; exact hU1_succ l j
    rw [hfun]
    have hcomp : ∀ G : MvPolynomial (Fin 6) L,
        aeval (fun j : Fin 6 => rename emb6 (aeval (V l) (scaleR j))) G =
          rename emb6 (aeval (V l) (aeval scaleR G)) := fun G => by
      induction G using MvPolynomial.induction_on with
      | C r => simp
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a j ha => rw [map_mul, map_mul, map_mul, map_mul, ha, aeval_X, aeval_X]
    exact hcomp Q
  -- Step 1: Differentiate `hcr_3 0 3` wrt `X 3` (`pderiv (3 : Fin 10)`) to prove `θ_p = 0`!
  have hp3_emb6 : ∀ F : MvPolynomial (Fin 6) L, pderiv (3 : Fin 10) (rename emb6 F) = 0 := fun F =>
    pderiv_eq_zero_of_notMem_vars fun hm => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename emb6 F hm)
      have := congrArg Fin.val hj; simp [emb6] at this; omega
  have hT'_0_ne : aeval (V 0) T' ≠ 0 := by
    intro h0
    have hv : v ≠ 0 := div_ne_zero hg6 hκL
    have he3 := congrArg (MvPolynomial.eval (Pi.single (M := fun _ => L) 3 1)) h0
    have he4 := congrArg (MvPolynomial.eval (Pi.single (M := fun _ => L) 4 1)) h0
    have he5 := congrArg (MvPolynomial.eval (Pi.single (M := fun _ => L) 5 1)) h0
    simp only [eval_aeval, map_zero, T', V, map_add, map_mul, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val, Pi.single_apply] at he3 he4 he5
    simp at he3 he4 he5
    rcases hd_ne with h | h | h
    · exact h ((he3.resolve_right hv).resolve_left hκL)
    · exact h ((he4.resolve_right hv).resolve_left hκL)
    · exact h ((he5.resolve_right hv).resolve_left hκL)
  have hT'_3_ne : aeval (V 3) T' ≠ 0 := by
    intro h0
    have hu : u ≠ 0 := div_ne_zero hg4 hκL
    have he0 := congrArg (MvPolynomial.eval (Pi.single (M := fun _ => L) 0 1)) h0
    have he1 := congrArg (MvPolynomial.eval (Pi.single (M := fun _ => L) 1 1)) h0
    simp only [eval_aeval, map_zero, T', V, map_add, map_mul, eval_C, eval_X,
      Matrix.cons_val, Pi.single_apply] at he0 he1
    simp at he0 he1
    have hd40 : d4 = 0 := (he0.resolve_right hu).resolve_left hκL
    have hd50 : d5 = 0 := (he1.resolve_right hu).resolve_left hκL
    have hd60 : d6 = 0 := by linear_combination hd_sum - hd40 - hd50
    rcases hd_ne with h | h | h
    · exact h hd40
    · exact h hd50
    · exact h hd60
  have hθ_p : θ_p = 0 := by
    have h03 := hcr_3 0 3
    rw [hD2_decomp, map_add, map_neg, map_mul, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
        map_add, map_neg, map_mul, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
        hU1_0 0, hU1_0 3, hA1_u1 0, hA1_u1 3, hQ_u1 0, hQ_u1 3] at h03
    have hd3 := congrArg (pderiv (3 : Fin 10)) h03
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_neg, pderiv_C, hp3_emb6, pderiv_X,
      mul_zero, add_zero, zero_add] at hd3
    have hp30 : (Pi.single (M := fun _ => SrcPoly L) (3 : Fin 10) (1 : SrcPoly L) (Fin.castAdd 6 0)) = 0 := by
      simp
    have hp33 : (Pi.single (M := fun _ => SrcPoly L) (3 : Fin 10) (1 : SrcPoly L) (Fin.castAdd 6 3)) = 1 := by
      simp
    rw [hp30, hp33] at hd3
    have hprod0 : C θ_p * (rename emb6 (aeval (V 0) T') * rename emb6 (aeval (V 3) T')) = 0 := by
      linear_combination -hd3
    have hemb6_inj : Function.Injective emb6 := Fin.natAdd_injective 6 4
    have hT0_ren : rename emb6 (aeval (V 0) T') ≠ 0 := fun h =>
      hT'_0_ne (rename_injective emb6 hemb6_inj (h.trans (map_zero _).symm))
    have hT3_ren : rename emb6 (aeval (V 3) T') ≠ 0 := fun h =>
      hT'_3_ne (rename_injective emb6 hemb6_inj (h.trans (map_zero _).symm))
    have hC0' := (mul_eq_zero.mp hprod0).resolve_right (mul_ne_zero hT0_ren hT3_ren)
    exact C_eq_zero.mp hC0'
  -- Step 2: Plug `θ_p = 0` back into `hD2_decomp` and `hcr_3`!
  have hD2_eq_ren : homogeneousComponent 2 Dshift = rename Fin.succ Q := by
    rw [hD2_decomp, hθ_p, map_zero, zero_mul, zero_mul, neg_zero, zero_add]
  have hD2_d0 : (homogeneousComponent 2 Dshift).degreeOf 0 = 0 := by
    rw [hD2_eq_ren]
    exact degreeOf_eq_zero_of_notMem fun hm => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Fin.succ Q hm)
      exact Fin.succ_ne_zero j hj
  have hQ'_cross : ∀ l m : Fin 4, aeval (V l) Q' * aeval (V m) T' = aeval (V m) Q' * aeval (V l) T' := by
    intro l m
    have hlm := hcr_3 l m
    rw [hD2_eq_ren, hA1_u1 l, hA1_u1 m, hQ_u1 l, hQ_u1 m, ← map_mul, ← map_mul] at hlm
    have hemb6_inj : Function.Injective emb6 := Fin.natAdd_injective 6 4
    have h1 := rename_injective emb6 hemb6_inj hlm
    linear_combination -h1
  -- Homogeneity and squarefreeness of `Q'`
  have hQ_hom : Q.IsHomogeneous 2 := by
    intro m hm
    have h1 := congrArg (fun F => F.coeff (Finsupp.mapDomain Fin.succ m)) hD2_eq_ren
    rw [coeff_rename_mapDomain Fin.succ (Fin.succ_injective _)] at h1
    have h7 := homogeneousComponent_isHomogeneous 2 Dshift (by rw [h1]; exact hm)
    have hdeg_map : (Finsupp.mapDomain Fin.succ m).degree = m.degree := by
      rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, Fin.sum_univ_succ]
      have h0 : Finsupp.mapDomain Fin.succ m 0 = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]; intro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun i _ => mapDomain_succ_apply m i
    have hwt : ∀ {n : ℕ} (f : Fin n →₀ ℕ), Finsupp.weight (1 : Fin n → ℕ) f = f.degree := fun f => by
      rw [Finsupp.weight_apply]; simp only [Pi.one_apply, smul_eq_mul, mul_one]; rfl
    rw [hwt] at h7 ⊢
    exact hdeg_map.symm.trans h7
  have hQ_sq : ∀ i : Fin 6, Q.degreeOf i ≤ 1 := fun i =>
    (degreeOf_drop0_le _ i).trans ((degreeOf_homogeneousComponent_le 2 Dshift i.succ).trans (hDshift_ma i.succ))
  have hsc : ∀ j : Fin 6, ∃ s : L, scaleR j = C s * X j := fun j =>
    ⟨![1, 1, 1, κL, κL, κL] j, by fin_cases j <;> simp [scaleR]⟩
  choose s hs using hsc
  have hQ'_sum : Q' = ∑ m ∈ Q.support, C (Q.coeff m * ∏ i : Fin 6, s i ^ m i) * monomial m 1 := by
    dsimp only [Q']; conv_lhs => rw [Q.as_sum]
    rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), MvPolynomial.algebraMap_eq]
    simp_rw [hs, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow]
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; ring
  have hQ'_hom : Q'.IsHomogeneous 2 := by
    rw [hQ'_sum]
    refine IsHomogeneous.sum _ _ _ fun m hm => ?_
    have hwm := hQ_hom (mem_support_iff.mp hm)
    have hmon : (monomial m (1 : L)).IsHomogeneous 2 := by
      intro e he; rw [coeff_monomial] at he; split_ifs at he with hme
      · subst hme; exact hwm
      · exact absurd rfl he
    exact (isHomogeneous_C _ _).mul hmon
  have hQ'_sq : ∀ i : Fin 6, Q'.degreeOf i ≤ 1 := by
    intro i; rw [hQ'_sum, degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    by_contra hgt; push Not at hgt
    apply (mem_support_iff.mp hm)
    rw [coeff_sum]; refine Finset.sum_eq_zero fun n hn => ?_
    rw [coeff_C_mul, coeff_monomial]
    have hne : n ≠ m := fun heq => by subst heq; have := (le_degreeOf_of_mem_support i hn).trans (hQ_sq i); omega
    simp [hne]
  have hQ_ne : MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) Q ≠ 0 := by
    rw [show Q = drop0 (homogeneousComponent 2 Dshift) from rfl, hD2_R k]
    exact neg_ne_zero.mpr (mul_ne_zero hk hM_pq)
  exact ⟨hθ_p, hD2_d0, hQ'_hom, hQ'_sq, hQ_ne, hQ'_cross⟩

end PureLevel2Repeated

/-! ## Section 4: §18.1 — Outer-edge Möbius realization (Case 6) -/

section OuterEdgeMobius

variable {K : Type*} [Field K]

/-- Evaluate a `Fin 2` polynomial (assumed independent of `X 1`) at variable `X i` of `Fin 7`. -/
def atVar (i : Fin 7) (Q : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 7) K :=
  aeval (![X i, (0 : MvPolynomial (Fin 7) K)] : Fin 2 → MvPolynomial (Fin 7) K) Q

/-- Cleared restriction of a polynomial `P : MvPolynomial (Fin 7) K` (multiaffine in `X 4`)
to the H3 locus `M₃^φ = {X₁ = X₂, X₅ = X₆, c₀₂(X₁, X₄) = 0}`, cleared by `γ₂(X₁)`:
equals `γ₂(X₁) · P(X₀, X₁, X₁, X₃, -δ₂(X₁)/γ₂(X₁), X₅, X₅)`. -/
def evalM3 (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) : MvPolynomial (Fin 7) K :=
  let γ₂ := pderiv (1 : Fin 2) c₀₂
  let δ₂ := aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂
  atVar 1 γ₂ * aeval (![X 0, X 1, X 1, X 3, 0, X 5, X 5] : Fin 7 → MvPolynomial (Fin 7) K) P -
  atVar 1 δ₂ * aeval (![X 0, X 1, X 1, X 3, 0, X 5, X 5] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 4 P)

/-- Cleared restriction of a polynomial `P : MvPolynomial (Fin 7) K` (multiaffine in `X 6`)
to the H1 locus `M₁^φ = {X₂ = X₃, X₄ = X₅, c₀₂(X₂, X₆) = 0}`, cleared by `γ₂(X₂)`:
equals `γ₂(X₂) · P(X₀, X₁, X₂, X₂, X₄, X₄, -δ₂(X₂)/γ₂(X₂))`. -/
def evalM1 (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) : MvPolynomial (Fin 7) K :=
  let γ₂ := pderiv (1 : Fin 2) c₀₂
  let δ₂ := aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂
  atVar 2 γ₂ * aeval (![X 0, X 1, X 2, X 2, X 4, X 4, 0] : Fin 7 → MvPolynomial (Fin 7) K) P -
  atVar 2 δ₂ * aeval (![X 0, X 1, X 2, X 2, X 4, X 4, 0] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 6 P)

/-- **Four-line algebraic core of Lemma 18.1**:
If `A(t, s) = s A₁(t) + A₀(t)` and `B(t, s) = s B₁(t) + B₀(t)` have `natDegree ≤ 1` in `t`,
satisfy `s`-blindness `A₀ B₁ = B₀ A₁`, and on the diagonal `s = t` satisfy
`A(t, t) ≠ 0` and `A(t, t) δ(t) = B(t, t) γ(t)`, then either `(A₀, B₀)` or `(A₁, B₁)` gives
`A' ≠ 0`, `A'.natDegree ≤ 1`, `B'.natDegree ≤ 1`, `A' * δ = B' * γ`. -/
theorem affine_diag_blind_mobius_pair {L : Type*} [Field L]
    {A₀ A₁ B₀ B₁ γ δ : Polynomial L}
    (hA0d : A₀.natDegree ≤ 1) (hA1d : A₁.natDegree ≤ 1)
    (hB0d : B₀.natDegree ≤ 1) (hB1d : B₁.natDegree ≤ 1)
    (hbl : A₀ * B₁ = B₀ * A₁)
    (hdiag_ne : Polynomial.X * A₁ + A₀ ≠ 0)
    (hdiag_id : (Polynomial.X * A₁ + A₀) * δ = (Polynomial.X * B₁ + B₀) * γ) :
    ∃ A' B' : Polynomial L, A' ≠ 0 ∧ A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1 ∧ A' * δ = B' * γ := by
  by_cases hA0 : A₀ = 0
  · have hA1 : A₁ ≠ 0 := fun h1 => hdiag_ne (by rw [hA0, h1]; simp)
    refine ⟨A₁, B₁, hA1, hA1d, hB1d, ?_⟩
    have hmul : (Polynomial.X * A₁ + A₀) * (A₁ * δ - B₁ * γ) = 0 := by
      linear_combination A₁ * hdiag_id - γ * hbl
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdiag_ne)
  · refine ⟨A₀, B₀, hA0, hA0d, hB0d, ?_⟩
    have hmul : (Polynomial.X * A₁ + A₀) * (A₀ * δ - B₀ * γ) = 0 := by
      linear_combination A₀ * hdiag_id + Polynomial.X * γ * hbl
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdiag_ne)

end OuterEdgeMobius

end

end IntegrableSystems.CubeType.O2ResidualD2Realization
