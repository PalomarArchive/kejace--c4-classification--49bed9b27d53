module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2RealizationPart1

/-!
# Pure-level-2 realizations and the repeated affine datum

Part 2 of `CubeTypeO2ResidualD2Realization`. Builds the simple and general pure-level-2 bridges,
followed by derivative transport and the repeated affine datum.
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

/-! ## Section 2: §13.3 — Pure-level-2 simple (and general `C₁ = 0`) realization -/

section PureLevel2Simple

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **§13.3 / §14 first-order upper-surface realization**:
For any `PolyMA R` with moving D2 factorization
`levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight (rename midToRight c₀₂)`
whose generic lower-level gradient has zero level-one part `G 0 = G 1 = G 2 = 0`, proves over
`L = LevelField K` (with `y = ψ(q)`, `a₄ = ψ(y)`, `κ₂ = ψ'(q)`, `κ₃ = ψ'(y)`, `μ = upperLevel7 p q y`):
1. `y` agrees with `d2_moving_generic_levelDatum`, `κ₂ ≠ 0`, `κ₃ ≠ 0`,
2. `A₀ = 0`, `C₀ = 0`, `(A₁)₀ = 0`,
3. `C₁` is a right-difference form: `∀ i : Fin 4, C₁.degreeOf (Fin.castAdd 3 i) = 0` and
   `eval ![0, 0, 0, 0, 1, 1, 1] C₁ = 0` (exact inputs for both `pure_C1_eq_zero_of_simple` and
   `pure_C1_eq_zero_of_A1_zero_repeated`),
4. `A₁(τold) = 0`,
5. In the simple-factor case `¬ c₀₂ ∣ ς_rem`: `A₁(e₄+e₅+e₆) ≠ 0` and `A₁ ≠ 0`. -/
theorem d2_moving_pure_firstOrder_data {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hG_left0 :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
      let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
      let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
      ∀ i : Fin 3,
        aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (pivot7Free R)) = 0) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let γ₂ : MvPolynomial (Fin 2) K := pderiv 1 c₀₂
    let δ₂ : MvPolynomial (Fin 2) K := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    let y : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
    let a₄ : L := -(aeval (![y, 0] : Fin 2 → L) δ₂) / (aeval (![y, 0] : Fin 2 → L) γ₂)
    let κ₂ : L := -(aeval (![q, y] : Fin 2 → L) (pderiv 0 c₀₂)) / (aeval (![q, 0] : Fin 2 → L) γ₂)
    let κ₃ : L := -(aeval (![y, a₄] : Fin 2 → L) (pderiv 0 c₀₂)) / (aeval (![y, 0] : Fin 2 → L) γ₂)
    let μ : Fin 7 → L := upperLevel7 p q y
    let Ashift := coefficientShift μ (pivot7Free R)
    let Cshift := coefficientShift μ (const7Free R) + C a₄ * Ashift
    y = -(aeval (![p, q, 0] : Fin 3 → L) (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀)) /
          (aeval (![p, q, 0] : Fin 3 → L) (pderiv 2 c₀)) ∧
    κ₂ ≠ 0 ∧ κ₃ ≠ 0 ∧
    homogeneousComponent 0 Ashift = 0 ∧
    homogeneousComponent 0 Cshift = 0 ∧
    (homogeneousComponent 1 Ashift).degreeOf 0 = 0 ∧
    (∀ i : Fin 4, (homogeneousComponent 1 Cshift).degreeOf (Fin.castAdd 3 i) = 0) ∧
    MvPolynomial.eval (![0, 0, 0, 0, 1, 1, 1]) (homogeneousComponent 1 Cshift) = 0 ∧
    MvPolynomial.eval (![0, 1, 1, 1, κ₂, κ₂, κ₂]) (homogeneousComponent 1 Ashift) = 0 ∧
    (¬ c₀₂ ∣ ς_rem →
      MvPolynomial.eval (![0, 0, 0, 0, 1, 1, 1]) (homogeneousComponent 1 Ashift) ≠ 0 ∧
      homogeneousComponent 1 Ashift ≠ 0) := by
  intro L emb p q γ₂ δ₂ y a₄ κ₂ κ₃ μ Ashift Cshift
  set x : L := emb (X 0)
  obtain ⟨hγ_q, hγ_y, hc_qy, hc_ya4, hκ₂_ne, hκ₃_ne, hdy0, hdy1, hdy2, hda0, hda1, hda2⟩ :=
    d2_exit_deriv_package hc₂ hdc0 hdc1
  have hc₀A_eq : pderiv (2 : Fin 3) c₀ = rename midToRight γ₂ := by
    rw [hc_eq, pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 2)]
    · simp [midToRight, γ₂]
    · intro i _ hi; fin_cases i <;> simp [midToRight] at hi ⊢
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc₀B_eq : aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀ = rename midToRight δ₂ := by
    rw [hc_eq, aeval_rename, rename_eq_aeval, aeval_comp_aeval]
    congr 2; funext i; fin_cases i <;> simp [midToRight, update]
  have hy_eq : y = -(aeval (![p, q, 0] : Fin 3 → L)
      (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀)) /
      (aeval (![p, q, 0] : Fin 3 → L) (pderiv 2 c₀)) := by
    rw [hc₀A_eq, hc₀B_eq, aeval_rename, aeval_rename]
    have hcomp : (![p, q, 0] : Fin 3 → L) ∘ midToRight = ![q, 0] := by funext i; fin_cases i <;> rfl
    rw [hcomp]
  obtain ⟨ha_ne, hsol, hgrad, hG123, hG456, hup_A, hup_B, hup_d0A, hup_d0B, hsimple⟩ :=
    d2_moving_generic_levelDatum hR hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  have hup_A' : aeval μ (pivot7Free R) = 0 := by simpa only [μ, hy_eq] using hup_A
  have hup_B' : aeval μ (const7Free R) = 0 := by simpa only [μ, hy_eq] using hup_B
  have hup_d0A' : aeval μ (pderiv 0 (pivot7Free R)) = 0 := by simpa only [μ, hy_eq] using hup_d0A
  have hup_d0B' : aeval μ (pderiv 0 (const7Free R)) = 0 := by simpa only [μ, hy_eq] using hup_d0B
  have hsimple_y : ¬ c₀₂ ∣ ς_rem →
      aeval μ (pderiv 4 (pivot7Free R)) + aeval μ (pderiv 5 (pivot7Free R)) +
        aeval μ (pderiv 6 (pivot7Free R)) ≠ 0 := by simpa only [μ, hy_eq] using hsimple
  -- `hA0`, `hC0`, `hA1_d0`
  have hA0 : homogeneousComponent 0 Ashift = 0 := by
    rw [homogeneousComponent_zero_eq_C_eval_zero, eval_zero_coefficientShift, hup_A', map_zero]
  have hC0 : homogeneousComponent 0 Cshift = 0 := by
    rw [homogeneousComponent_zero_eq_C_eval_zero, map_add, map_mul, eval_C,
      eval_zero_coefficientShift, eval_zero_coefficientShift, hup_B', hup_A', mul_zero, add_zero, map_zero]
  have hA1_d0 : (homogeneousComponent 1 Ashift).degreeOf 0 = 0 := by
    rw [homogeneousComponent_one_eq_sum]
    apply Nat.eq_zero_of_le_zero
    refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun j _ => ?_)
    by_cases hj : j = 0
    · subst hj
      rw [show Ashift = coefficientShift μ (pivot7Free R) from rfl, pderiv_coefficientShift,
        eval_zero_coefficientShift, hup_d0A', map_zero, zero_mul, degreeOf_zero]
    · refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right (Ne.symm hj)]
  have hC1_val : ∀ i : Fin 7, MvPolynomial.eval (0 : Fin 7 → L) (pderiv i Cshift) =
      aeval μ (pderiv i (const7Free R)) + a₄ * aeval μ (pderiv i (pivot7Free R)) := fun i => by
    simp only [Cshift, Ashift, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, add_zero,
      pderiv_coefficientShift, eval_C, eval_zero_coefficientShift, map_mul, mul_zero]
  have hC1_0_coeff : MvPolynomial.eval (0 : Fin 7 → L) (pderiv 0 Cshift) = 0 := by
    rw [hC1_val, hup_d0B', hup_d0A', mul_zero, add_zero]
  have hC1_123_coeff : ∀ i : Fin 3,
      aeval μ (pderiv (Fin.castAdd 3 i).succ (const7Free R)) +
        a₄ * aeval μ (pderiv (Fin.castAdd 3 i).succ (pivot7Free R)) = 0 := by
    intro i
    have hi : aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (pivot7Free R)) = 0 := by
      simpa only [x, p, q, hy_eq] using hG_left0 i
    let lowMap : Fin 7 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 1, X 1, X 2, X 2, X 2]
    let γ₂_3 : MvPolynomial (Fin 3) K := aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) γ₂
    let δ₂_3 : MvPolynomial (Fin 3) K := aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) δ₂
    let P_i : MvPolynomial (Fin 3) K :=
      γ₂_3 * aeval lowMap (pderiv (Fin.castAdd 3 i).succ (const7Free R)) -
      δ₂_3 * aeval lowMap (pderiv (Fin.castAdd 3 i).succ (pivot7Free R))
    have hP_ev : aeval (![x, p, q] : Fin 3 → L) P_i = 0 := by
      have hlow : ∀ Q : MvPolynomial (Fin 7) K,
          aeval (![x, p, q] : Fin 3 → L) (aeval lowMap Q) = aeval (lowerLevel7 x p q) Q := fun Q => by
        rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [lowMap, lowerLevel7]
      have hγ3 : aeval (![x, p, q] : Fin 3 → L) γ₂_3 = aeval (![q, 0] : Fin 2 → L) γ₂ := by
        rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [x, p, q]
      have hδ3 : aeval (![x, p, q] : Fin 3 → L) δ₂_3 = aeval (![q, 0] : Fin 2 → L) δ₂ := by
        rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [x, p, q]
      simp only [P_i, map_sub, map_mul, hlow, hγ3, hδ3]
      have hmul := congrArg (aeval (![q, 0] : Fin 2 → L) γ₂ * ·) hi
      rw [mul_zero, mul_add] at hmul
      have hyγ : aeval (![q, 0] : Fin 2 → L) γ₂ * y = -(aeval (![q, 0] : Fin 2 → L) δ₂) := by
        dsimp only [y]; rw [mul_div_cancel₀ _ hγ_q]
      linear_combination hmul - aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (pivot7Free R)) * hyγ
    have hP_zero : P_i = 0 := by
      have hvec : (![x, p, q] : Fin 3 → L) = fun j : Fin 3 => emb (X j) := by
        funext j; fin_cases j <;> rfl
      rw [hvec, aeval_levelField_X] at hP_ev
      exact IsFractionRing.injective (MvPolynomial (Fin 3) K) L (hP_ev.trans (map_zero _).symm)
    have hev_pqy := congrArg (aeval (![p, q, y] : Fin 3 → L)) hP_zero
    have hlow_pqy : ∀ Q : MvPolynomial (Fin 7) K,
        aeval (![p, q, y] : Fin 3 → L) (aeval lowMap Q) = aeval μ Q := fun Q => by
      rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [lowMap, μ, upperLevel7]
    have hγ3_y : aeval (![p, q, y] : Fin 3 → L) γ₂_3 = aeval (![y, 0] : Fin 2 → L) γ₂ := by
      rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp
    have hδ3_y : aeval (![p, q, y] : Fin 3 → L) δ₂_3 = aeval (![y, 0] : Fin 2 → L) δ₂ := by
      rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp
    simp only [P_i, map_sub, map_mul, map_zero, hlow_pqy, hγ3_y, hδ3_y] at hev_pqy
    have ha4γ : aeval (![y, 0] : Fin 2 → L) γ₂ * a₄ = -(aeval (![y, 0] : Fin 2 → L) δ₂) := by
      dsimp only [a₄]; rw [mul_div_cancel₀ _ hγ_y]
    have hcancel : aeval (![y, 0] : Fin 2 → L) γ₂ *
        (aeval μ (pderiv (Fin.castAdd 3 i).succ (const7Free R)) +
          a₄ * aeval μ (pderiv (Fin.castAdd 3 i).succ (pivot7Free R))) = 0 := by
      linear_combination hev_pqy + aeval μ (pderiv (Fin.castAdd 3 i).succ (pivot7Free R)) * ha4γ
    exact (mul_eq_zero.mp hcancel).resolve_left hγ_y
  have hC1_left0 : ∀ i : Fin 4, (homogeneousComponent 1 Cshift).degreeOf (Fin.castAdd 3 i) = 0 := by
    intro i
    rw [homogeneousComponent_one_eq_sum]
    apply Nat.eq_zero_of_le_zero
    refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun j _ => ?_)
    by_cases hj : j = Fin.castAdd 3 i
    · subst hj
      have h0 : MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i) Cshift) = 0 := by
        refine Fin.cases hC1_0_coeff (fun r => ?_) i
        rw [show Fin.castAdd 3 r.succ = (Fin.castAdd 3 r).succ from by fin_cases r <;> rfl,
          hC1_val]
        exact hC1_123_coeff r
      rw [h0, map_zero, zero_mul, degreeOf_zero]
    · refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right (Ne.symm hj)]
  have hC1_right_zero : MvPolynomial.eval (![0, 0, 0, 0, 1, 1, 1]) (homogeneousComponent 1 Cshift) = 0 := by
    rw [homogeneousComponent_one_eq_sum, map_sum, Fin.sum_univ_seven]
    simp only [map_mul, eval_C, eval_X, hC1_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, mul_one, zero_add]
    have hpoly := congrArg (pderiv (2 : Fin 4)) (levelPoly_eq_X3_mul_add hR)
    rw [hfac] at hpoly
    have hp2X : pderiv (2 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hp2X, pderiv_2_rename_levelMap7,
      mul_zero, add_zero] at hpoly
    have hev := congrArg (aeval (![p, q, y, a₄] : Fin 4 → L)) hpoly
    have hcomp4 : (![p, q, y, a₄] : Fin 4 → L) ∘ levelMap7 = μ := by funext i; fin_cases i <;> rfl
    have hM4 : (![p, q, y, a₄] : Fin 4 → L) ∘ embMid = ![q, y] := by funext i; fin_cases i <;> rfl
    have hR4 : (![p, q, y, a₄] : Fin 4 → L) ∘ embRight = ![q, y, a₄] := by funext i; fin_cases i <;> rfl
    have hc₀_ya4 : aeval (![q, y, a₄] : Fin 3 → L) c₀ = 0 := by
      rw [hc_eq, aeval_rename]
      have h1 : (![q, y, a₄] : Fin 3 → L) ∘ midToRight = ![y, a₄] := by funext i; fin_cases i <;> rfl
      rw [h1, hc_ya4]
    simp only [map_add, map_mul, aeval_X, aeval_rename, hcomp4, hM4, hR4, hc₀_ya4,
      zero_mul, add_zero] at hev
    rw [hc_qy, zero_mul, mul_zero, zero_mul] at hev
    rw [show (![p, q, y, a₄] : Fin 4 → L) 3 = a₄ from rfl] at hev
    linear_combination -hev
  have hA1_tau : MvPolynomial.eval (![0, 1, 1, 1, κ₂, κ₂, κ₂]) (homogeneousComponent 1 Ashift) = 0 := by
    rw [homogeneousComponent_one_eq_sum, map_sum, Fin.sum_univ_seven]
    simp only [map_mul, eval_C, eval_X, Ashift, pderiv_coefficientShift, eval_zero_coefficientShift,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, mul_one, zero_add]
    have h := congrArg (levelDeriv 2) hup_A'
    rw [levelDeriv_aeval, levelDeriv_zero, Fin.sum_univ_seven] at h
    have hdμ : ∀ i : Fin 7, levelDeriv 2 (μ i) = (![0, 1, 1, 1, κ₂, κ₂, κ₂] : Fin 7 → L) i := fun i => by
      fin_cases i
      · change levelDeriv 2 p = 0; dsimp only [p]; rw [levelDeriv_X_emb]; simp
      · change levelDeriv 2 q = 1; dsimp only [q]; rw [levelDeriv_X_emb]; simp
      · change levelDeriv 2 q = 1; dsimp only [q]; rw [levelDeriv_X_emb]; simp
      · change levelDeriv 2 q = 1; dsimp only [q]; rw [levelDeriv_X_emb]; simp
      · change levelDeriv 2 y = κ₂; exact hdy2
      · change levelDeriv 2 y = κ₂; exact hdy2
      · change levelDeriv 2 y = κ₂; exact hdy2
    simp only [hdμ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, one_mul, zero_add] at h
    linear_combination h
  have hsimple' : ¬ c₀₂ ∣ ς_rem →
      MvPolynomial.eval (![0, 0, 0, 0, 1, 1, 1]) (homogeneousComponent 1 Ashift) ≠ 0 ∧
      homogeneousComponent 1 Ashift ≠ 0 := fun hndvd => by
    have hne := hsimple_y hndvd
    have hev : MvPolynomial.eval (![0, 0, 0, 0, 1, 1, 1]) (homogeneousComponent 1 Ashift) =
        aeval μ (pderiv 4 (pivot7Free R)) + aeval μ (pderiv 5 (pivot7Free R)) +
          aeval μ (pderiv 6 (pivot7Free R)) := by
      rw [homogeneousComponent_one_eq_sum, map_sum, Fin.sum_univ_seven]
      simp only [map_mul, eval_C, eval_X, Ashift, pderiv_coefficientShift, eval_zero_coefficientShift,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, mul_one, zero_add]
    refine ⟨by rwa [hev], fun h0 => hne (by rw [← hev, h0, map_zero])⟩
  exact ⟨hy_eq, hκ₂_ne, hκ₃_ne, hA0, hC0, hA1_d0, hC1_left0, hC1_right_zero, hA1_tau, hsimple'⟩

set_option maxHeartbeats 600000 in
/-- **§13.3 Taylor & polar realization for `C₁ = 0`** (universal over factor multiplicity and
base-variable degree — covers BOTH simple pure-level-2 §13.3 and repeated `k = 0` in §14/§18.2!):
Given `PolyMA R`, moving exit `c₀₂`, pure-level-2 lower gradient `G = ![0, 0, 0, g4, g5, g6]` with
`g4 + g5 + g6 = κ₂ = ψ'(q)`, upper singularity `A(μ) = 0`, and `C₁ = 0`, proves:
1. `κ₃ ≠ 0`,
2. `C₂.degreeOf 0 = 0` (`hC2_d0`),
3. `∀ i : Fin 6, (drop0 C₂).degreeOf i ≤ 1` (`hC2_sqfree`),
4. `A₁(τold) = 0` (`hA1_tau`),
5. Tangent polar: `B_{C₂}(τold, v) = -(κ₂ * κ₃) * A₁(v)` (`hpolar_tau`),
6. Flat-level polar: `B_{C₂}(e_i, dir(s1, s2)) = -(κ₂ * κ₃) * s2 * A₁(e_i)` (`hpolar_flat`). -/
theorem d2_moving_pure_C1_zero_realization {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
    {g4 g5 g6 : LevelField K}
    (hκ₂_eq :
      let L := LevelField K
      let q : L := algebraMap (MvPolynomial (Fin 3) K) L (X 2)
      let γ₂ := pderiv (1 : Fin 2) c₀₂
      let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
      let y : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
      g4 + g5 + g6 = -(aeval (![q, y] : Fin 2 → L) (pderiv 0 c₀₂)) / (aeval (![q, 0] : Fin 2 → L) γ₂))
    (hG_left0 :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let γ₂ := pderiv (1 : Fin 2) c₀₂
      let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
      let y : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
      ∀ i : Fin 3,
        aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (pivot7Free R)) = 0)
    (hup_A :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let p : L := emb (X 1); let q : L := emb (X 2)
      let γ₂ := pderiv (1 : Fin 2) c₀₂
      let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
      let y : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
      aeval (upperLevel7 p q y) (pivot7Free R) = 0)
    (hC1_0 :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let p : L := emb (X 1); let q : L := emb (X 2)
      let γ₂ := pderiv (1 : Fin 2) c₀₂
      let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
      let y : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
      let a₄ : L := -(aeval (![y, 0] : Fin 2 → L) δ₂) / (aeval (![y, 0] : Fin 2 → L) γ₂)
      homogeneousComponent 1 (coefficientShift (upperLevel7 p q y) (const7Free R) +
        C a₄ * coefficientShift (upperLevel7 p q y) (pivot7Free R)) = 0) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    let y : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
    let a₄ : L := -(aeval (![y, 0] : Fin 2 → L) δ₂) / (aeval (![y, 0] : Fin 2 → L) γ₂)
    let κ₃ : L := -(aeval (![y, a₄] : Fin 2 → L) (pderiv 0 c₀₂)) / (aeval (![y, 0] : Fin 2 → L) γ₂)
    let μ : Fin 7 → L := upperLevel7 p q y
    let Ashift := coefficientShift μ (pivot7Free R)
    let Cshift := coefficientShift μ (const7Free R) + C a₄ * Ashift
    κ₃ ≠ 0 ∧
    (homogeneousComponent 2 Cshift).degreeOf 0 = 0 ∧
    (∀ i : Fin 6, (drop0 (homogeneousComponent 2 Cshift)).degreeOf i ≤ 1) ∧
    MvPolynomial.eval (![0, 1, 1, 1, g4 + g5 + g6, g4 + g5 + g6, g4 + g5 + g6]) (homogeneousComponent 1 Ashift) = 0 ∧
    (∀ v : Fin 6 → L,
      let C2 := drop0 (homogeneousComponent 2 Cshift)
      let A1 := drop0 (homogeneousComponent 1 Ashift)
      let τold : Fin 6 → L := ![1, 1, 1, g4 + g5 + g6, g4 + g5 + g6, g4 + g5 + g6]
      MvPolynomial.eval (fun i => v i + τold i) C2 - MvPolynomial.eval v C2 - MvPolynomial.eval τold C2 =
        -((g4 + g5 + g6) * κ₃) * MvPolynomial.eval v A1) ∧
    (∀ (i : Fin 3) (s1 s2 : L),
      let C2 := drop0 (homogeneousComponent 2 Cshift)
      let A1 := drop0 (homogeneousComponent 1 Ashift)
      let dir : Fin 6 → L := ![s1, s1, s1, (g4 + g5 + g6) * s2, (g4 + g5 + g6) * s2, (g4 + g5 + g6) * s2]
      MvPolynomial.eval (fun k => (Pi.single (M := fun _ => L) (Fin.castAdd 3 i) (1 : L) k) + dir k) C2 -
        MvPolynomial.eval (Pi.single (M := fun _ => L) (Fin.castAdd 3 i) (1 : L)) C2 - MvPolynomial.eval dir C2 =
        -((g4 + g5 + g6) * κ₃) * s2 * MvPolynomial.eval (Pi.single (M := fun _ => L) (Fin.castAdd 3 i) (1 : L)) A1) := by
  intro L emb p q γ₂ δ₂ y a₄ κ₃ μ Ashift Cshift
  set x : L := emb (X 0)
  set κ₂ : L := g4 + g5 + g6
  obtain ⟨hγ_q, hγ_y, hc_qy, hc_ya4, hκ₂_ne, hκ₃_ne, hdy0, hdy1, hdy2, hda0, hda1, hda2⟩ :=
    d2_exit_deriv_package hc₂ hdc0 hdc1
  rw [← hκ₂_eq] at hκ₂_ne hdy2 hda2
  have hCshift_ma : ∀ i : Fin 7, Cshift.degreeOf i ≤ 1 := fun i => by
    refine le_trans (degreeOf_add_le _ _ _) (max_le
      (degreeOf_coefficientShift_le μ (const7Free R) (const7Free_ma hR) i) ?_)
    refine le_trans (degreeOf_mul_le _ _ _) ?_
    rw [degreeOf_C, zero_add]
    exact degreeOf_coefficientShift_le μ (pivot7Free R) (pivot7Free_ma hR) i
  have hc_zero : ∀ j : Fin 7,
      aeval μ (pderiv j (const7Free R)) + a₄ * aeval μ (pderiv j (pivot7Free R)) = 0 := fun j => by
    have hc := congrArg (fun F : MvPolynomial (Fin 7) L => F.coeff (Finsupp.single j 1)) hC1_0
    change (homogeneousComponent 1 Cshift).coeff (Finsupp.single j 1) = 0 at hc
    rw [homogeneousComponent_one_eq_sum, coeff_sum, Finset.sum_eq_single j] at hc
    · rw [coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one] at hc
      simp only [Cshift, Ashift, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, add_zero,
        pderiv_coefficientShift, eval_C, eval_zero_coefficientShift, map_mul, mul_zero] at hc
      exact hc
    · intro k _ hkj
      rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := fun h =>
        hkj (by have := congrArg (fun f : Fin 7 →₀ ℕ => f k) h; simp [hkj] at this)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC_p2 : ∀ i j : Fin 7, MvPolynomial.eval (0 : Fin 7 → L) (pderiv i (pderiv j Cshift)) =
      aeval μ (pderiv i (pderiv j (const7Free R))) +
        a₄ * aeval μ (pderiv i (pderiv j (pivot7Free R))) := fun i j => by
    simp only [Cshift, Ashift, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, add_zero,
      pderiv_coefficientShift, eval_C, eval_zero_coefficientShift, map_mul, mul_zero]
  have hd1_μ : ∀ r : Fin 7, levelDeriv 1 (μ r) = if r = 0 then (1 : L) else 0 := fun r => by
    fin_cases r
    · change levelDeriv 1 p = 1; dsimp only [p]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 q = 0; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 q = 0; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 q = 0; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 1 y = 0; exact hdy1
    · change levelDeriv 1 y = 0; exact hdy1
    · change levelDeriv 1 y = 0; exact hdy1
  have hd1_aeval : ∀ Q : MvPolynomial (Fin 7) K, levelDeriv 1 (aeval μ Q) = aeval μ (pderiv 0 Q) := fun Q => by
    rw [levelDeriv_aeval, Finset.sum_eq_single (0 : Fin 7)]
    · simp [hd1_μ]
    · intro r _ hr; simp [hd1_μ, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC2_d0 : (homogeneousComponent 2 Cshift).degreeOf 0 = 0 := by
    refine homogeneousComponent_two_degreeOf_zero_eq_zero hCshift_ma fun j => ?_
    rw [hC_p2]
    have h := congrArg (levelDeriv 1) (hc_zero j.succ)
    rw [levelDeriv_add, levelDeriv_mul, hda1, zero_mul, zero_add, hd1_aeval, hd1_aeval, levelDeriv_zero] at h
    exact h
  have hC2_sqfree : ∀ i : Fin 6, (drop0 (homogeneousComponent 2 Cshift)).degreeOf i ≤ 1 := fun i =>
    (degreeOf_drop0_le _ i).trans ((degreeOf_homogeneousComponent_le 2 Cshift i.succ).trans (hCshift_ma i.succ))
  have hd2_μ : ∀ r : Fin 7, levelDeriv 2 (μ r) = (![0, 1, 1, 1, κ₂, κ₂, κ₂] : Fin 7 → L) r := fun r => by
    fin_cases r
    · change levelDeriv 2 p = 0; dsimp only [p]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 2 q = 1; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 2 q = 1; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 2 q = 1; dsimp only [q]; rw [levelDeriv_X_emb]; simp
    · change levelDeriv 2 y = κ₂; exact hdy2
    · change levelDeriv 2 y = κ₂; exact hdy2
    · change levelDeriv 2 y = κ₂; exact hdy2
  have hd2_aeval : ∀ Q : MvPolynomial (Fin 7) K,
      levelDeriv 2 (aeval μ Q) =
        ∑ k : Fin 6, (![1, 1, 1, κ₂, κ₂, κ₂] : Fin 6 → L) k * aeval μ (pderiv k.succ Q) := fun Q => by
    rw [levelDeriv_aeval, Fin.sum_univ_succ]
    simp only [hd2_μ, Matrix.cons_val_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ => by fin_cases k <;> rfl
  have hA1_tau : MvPolynomial.eval (![0, 1, 1, 1, κ₂, κ₂, κ₂]) (homogeneousComponent 1 Ashift) = 0 := by
    rw [homogeneousComponent_one_eq_sum, map_sum, Fin.sum_univ_succ]
    simp only [map_mul, eval_C, eval_X, Ashift, pderiv_coefficientShift, eval_zero_coefficientShift,
      Matrix.cons_val_zero, mul_zero, zero_add]
    have h := congrArg (levelDeriv 2) hup_A
    rw [hd2_aeval, levelDeriv_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> simp [mul_comm]
  have hA1_eval : ∀ v : Fin 6 → L,
      MvPolynomial.eval v (drop0 (homogeneousComponent 1 Ashift)) =
        ∑ j : Fin 6, v j * aeval μ (pderiv j.succ (pivot7Free R)) := fun v => by
    rw [homogeneousComponent_one_eq_sum, Fin.sum_univ_succ, map_add, map_add, map_sum, map_sum]
    simp only [drop0, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, eval_C, eval_X,
      Fin.cases_zero, Fin.cases_succ, map_zero, mul_zero, zero_add,
      Ashift, pderiv_coefficientShift, eval_zero_coefficientShift]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hpolar_tau : ∀ v : Fin 6 → L,
      let C2 := drop0 (homogeneousComponent 2 Cshift)
      let A1 := drop0 (homogeneousComponent 1 Ashift)
      let τold : Fin 6 → L := ![1, 1, 1, κ₂, κ₂, κ₂]
      MvPolynomial.eval (fun i => v i + τold i) C2 - MvPolynomial.eval v C2 - MvPolynomial.eval τold C2 =
        -(κ₂ * κ₃) * MvPolynomial.eval v A1 := by
    intro v C2 A1 τold
    rw [eval_polar_drop0_homog2 hCshift_ma v τold, hA1_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrArg (levelDeriv 2) (hc_zero j.succ)
    rw [levelDeriv_add, levelDeriv_mul, hda2, hd2_aeval, hd2_aeval, levelDeriv_zero] at h
    have hsum_j : ∑ k : Fin 6, τold k * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ Cshift)) =
        -(κ₂ * κ₃) * aeval μ (pderiv j.succ (pivot7Free R)) := by
      have h1 : ∑ k : Fin 6, τold k * MvPolynomial.eval (0 : Fin 7 → L) (pderiv j.succ (pderiv k.succ Cshift)) =
          (∑ k : Fin 6, τold k * aeval μ (pderiv k.succ (pderiv j.succ (const7Free R)))) +
          a₄ * (∑ k : Fin 6, τold k * aeval μ (pderiv k.succ (pderiv j.succ (pivot7Free R)))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hC_p2, pderiv_comm_fin j.succ k.succ (const7Free R), pderiv_comm_fin j.succ k.succ (pivot7Free R)]
        ring
      rw [h1]
      linear_combination h
    rw [hsum_j]; ring
  have hpolar_flat : ∀ (i : Fin 3) (s1 s2 : L),
      let C2 := drop0 (homogeneousComponent 2 Cshift)
      let A1 := drop0 (homogeneousComponent 1 Ashift)
      let dir : Fin 6 → L := ![s1, s1, s1, κ₂ * s2, κ₂ * s2, κ₂ * s2]
      MvPolynomial.eval (fun k => (Pi.single (M := fun _ => L) (Fin.castAdd 3 i) (1 : L) k) + dir k) C2 -
        MvPolynomial.eval (Pi.single (M := fun _ => L) (Fin.castAdd 3 i) (1 : L)) C2 - MvPolynomial.eval dir C2 =
        -(κ₂ * κ₃) * s2 * MvPolynomial.eval (Pi.single (M := fun _ => L) (Fin.castAdd 3 i) (1 : L)) A1 := by
    intro i s1 s2 C2 A1 dir
    rw [eval_polar_drop0_homog2 hCshift_ma (Pi.single (M := fun _ => L) (Fin.castAdd 3 i) 1) dir, hA1_eval]
    have hA1_single : ∑ j : Fin 6, Pi.single (M := fun _ => L) (Fin.castAdd 3 i) 1 j *
        aeval μ (pderiv j.succ (pivot7Free R)) = aeval μ (pderiv (Fin.castAdd 3 i).succ (pivot7Free R)) := by
      rw [Finset.sum_eq_single (Fin.castAdd 3 i)]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA1_single, Finset.sum_eq_single (Fin.castAdd 3 i)]
    · simp only [Pi.single_eq_same, one_mul]
      let lowMap : Fin 7 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 1, X 1, X 2, X 2, X 2]
      let γ₂_3 : MvPolynomial (Fin 3) K := aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) γ₂
      let δ₂_3 : MvPolynomial (Fin 3) K := aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) δ₂
      let Bi := pderiv (Fin.castAdd 3 i).succ (const7Free R)
      let Ai := pderiv (Fin.castAdd 3 i).succ (pivot7Free R)
      let P_i : MvPolynomial (Fin 3) K := γ₂_3 * aeval lowMap Bi - δ₂_3 * aeval lowMap Ai
      have hP_zero : P_i = 0 := by
        have hlow : ∀ Q : MvPolynomial (Fin 7) K,
            aeval (![x, p, q] : Fin 3 → L) (aeval lowMap Q) = aeval (lowerLevel7 x p q) Q := fun Q => by
          rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [lowMap, lowerLevel7]
        have hγ3 : aeval (![x, p, q] : Fin 3 → L) γ₂_3 = aeval (![q, 0] : Fin 2 → L) γ₂ := by
          rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [x, p, q]
        have hδ3 : aeval (![x, p, q] : Fin 3 → L) δ₂_3 = aeval (![q, 0] : Fin 2 → L) δ₂ := by
          rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [x, p, q]
        have hP_ev : aeval (![x, p, q] : Fin 3 → L) P_i = 0 := by
          simp only [P_i, map_sub, map_mul, hlow, hγ3, hδ3]
          have hmul := congrArg (aeval (![q, 0] : Fin 2 → L) γ₂ * ·) (hG_left0 i)
          rw [mul_zero, mul_add] at hmul
          have hyγ : aeval (![q, 0] : Fin 2 → L) γ₂ * y = -(aeval (![q, 0] : Fin 2 → L) δ₂) := by
            dsimp only [y]; rw [mul_div_cancel₀ _ hγ_q]
          linear_combination hmul - aeval (lowerLevel7 x p q) Ai * hyγ
        have hvec : (![x, p, q] : Fin 3 → L) = fun j : Fin 3 => emb (X j) := by
          funext j; fin_cases j <;> rfl
        rw [hvec, aeval_levelField_X] at hP_ev
        exact IsFractionRing.injective (MvPolynomial (Fin 3) K) L (hP_ev.trans (map_zero _).symm)
      have hpd1_low : ∀ Q : MvPolynomial (Fin 7) K,
          pderiv (1 : Fin 3) (aeval lowMap Q) =
            aeval lowMap (pderiv 1 Q) + aeval lowMap (pderiv 2 Q) + aeval lowMap (pderiv 3 Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]; ring
        | mul_X a j ha =>
          simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, ha, map_add]
          fin_cases j <;> simp [lowMap, pderiv_X] <;> ring
      have hpd2_low : ∀ Q : MvPolynomial (Fin 7) K,
          pderiv (2 : Fin 3) (aeval lowMap Q) =
            aeval lowMap (pderiv 4 Q) + aeval lowMap (pderiv 5 Q) + aeval lowMap (pderiv 6 Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]; ring
        | mul_X a j ha =>
          simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, ha, map_add]
          fin_cases j <;> simp [lowMap, pderiv_X] <;> ring
      have hpd1_2 : ∀ Q : MvPolynomial (Fin 2) K,
          pderiv (1 : Fin 3) (aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) Q) = 0 := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
        | mul_X a j ha =>
          rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, mul_zero, add_zero]
          fin_cases j <;> simp [pderiv_X]
      have hpd2_2 : ∀ Q : MvPolynomial (Fin 2) K,
          pderiv (2 : Fin 3) (aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) Q) =
            aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) (pderiv 0 Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
        | mul_X a j ha =>
          rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha,
            Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
          fin_cases j
          · simp [pderiv_X]
          · simp [pderiv_X]
      have hlow_pqy : ∀ Q : MvPolynomial (Fin 7) K,
          aeval (![p, q, y] : Fin 3 → L) (aeval lowMap Q) = aeval μ Q := fun Q => by
        rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [lowMap, μ, upperLevel7]
      have hev_2_y : ∀ Q : MvPolynomial (Fin 2) K,
          aeval (![p, q, y] : Fin 3 → L) (aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) Q) =
            aeval (![y, 0] : Fin 2 → L) Q := fun Q => by
        rw [aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp
      have ha4γ : aeval (![y, 0] : Fin 2 → L) γ₂ * a₄ = -(aeval (![y, 0] : Fin 2 → L) δ₂) := by
        dsimp only [a₄]; rw [mul_div_cancel₀ _ hγ_y]
      have hsum_L :
          MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 1 Cshift)) +
          MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 2 Cshift)) +
          MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 3 Cshift)) = 0 := by
        have h1 := congrArg (aeval (![p, q, y] : Fin 3 → L)) (congrArg (pderiv (1 : Fin 3)) hP_zero)
        rw [show P_i = γ₂_3 * aeval lowMap Bi - δ₂_3 * aeval lowMap Ai from rfl,
          map_sub, Derivation.leibniz, Derivation.leibniz,
          show pderiv (1 : Fin 3) γ₂_3 = 0 from hpd1_2 γ₂,
          show pderiv (1 : Fin 3) δ₂_3 = 0 from hpd1_2 δ₂,
          hpd1_low Bi, hpd1_low Ai] at h1
        simp only [smul_eq_mul, mul_zero, add_zero, map_zero, map_sub, map_mul,
          map_add, hlow_pqy] at h1
        rw [show aeval (![p, q, y] : Fin 3 → L) γ₂_3 = aeval (![y, 0] : Fin 2 → L) γ₂ from hev_2_y γ₂,
            show aeval (![p, q, y] : Fin 3 → L) δ₂_3 = aeval (![y, 0] : Fin 2 → L) δ₂ from hev_2_y δ₂] at h1
        simp only [hC_p2, pderiv_comm_fin (Fin.castAdd 3 i).succ]
        change (aeval μ (pderiv 1 Bi) + a₄ * aeval μ (pderiv 1 Ai)) +
               (aeval μ (pderiv 2 Bi) + a₄ * aeval μ (pderiv 2 Ai)) +
               (aeval μ (pderiv 3 Bi) + a₄ * aeval μ (pderiv 3 Ai)) = 0
        have hcancel : aeval (![y, 0] : Fin 2 → L) γ₂ *
            ((aeval μ (pderiv 1 Bi) + a₄ * aeval μ (pderiv 1 Ai)) +
             (aeval μ (pderiv 2 Bi) + a₄ * aeval μ (pderiv 2 Ai)) +
             (aeval μ (pderiv 3 Bi) + a₄ * aeval μ (pderiv 3 Ai))) = 0 := by
          linear_combination h1 + (aeval μ (pderiv 1 Ai) + aeval μ (pderiv 2 Ai) + aeval μ (pderiv 3 Ai)) * ha4γ
        exact (mul_eq_zero.mp hcancel).resolve_left hγ_y
      have hsum_R :
          MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 4 Cshift)) +
          MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 5 Cshift)) +
          MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 6 Cshift)) =
          -κ₃ * aeval μ Ai := by
        have h2 := congrArg (aeval (![p, q, y] : Fin 3 → L)) (congrArg (pderiv (2 : Fin 3)) hP_zero)
        rw [show P_i = γ₂_3 * aeval lowMap Bi - δ₂_3 * aeval lowMap Ai from rfl,
          map_sub, Derivation.leibniz, Derivation.leibniz,
          show pderiv (2 : Fin 3) γ₂_3 = aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) (pderiv 0 γ₂) from hpd2_2 γ₂,
          show pderiv (2 : Fin 3) δ₂_3 = aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) (pderiv 0 δ₂) from hpd2_2 δ₂,
          hpd2_low Bi, hpd2_low Ai] at h2
        simp only [smul_eq_mul, map_zero, map_sub, map_mul, map_add, hlow_pqy, hev_2_y] at h2
        rw [show aeval (![p, q, y] : Fin 3 → L) γ₂_3 = aeval (![y, 0] : Fin 2 → L) γ₂ from hev_2_y γ₂,
            show aeval (![p, q, y] : Fin 3 → L) δ₂_3 = aeval (![y, 0] : Fin 2 → L) δ₂ from hev_2_y δ₂] at h2
        obtain ⟨hdec, hγ1, hδ1⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
        have hpd0_c : aeval (![y, a₄] : Fin 2 → L) (pderiv 0 c₀₂) =
            a₄ * aeval (![y, 0] : Fin 2 → L) (pderiv 0 γ₂) + aeval (![y, 0] : Fin 2 → L) (pderiv 0 δ₂) := by
          have hpd0 : pderiv (0 : Fin 2) c₀₂ = X 1 * pderiv 0 γ₂ + pderiv 0 δ₂ := by
            conv_lhs => rw [hdec]
            rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X]
            simp [γ₂, δ₂]
          have hpd_d1 : ∀ Q : MvPolynomial (Fin 2) K, Q.degreeOf 1 = 0 → (pderiv 0 Q).degreeOf 1 = 0 := fun Q hQ1 => by
            apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro m hm
            rw [mem_support_iff, coeff_pderiv] at hm
            have hle := le_degreeOf_of_mem_support (1 : Fin 2) (mem_support_iff.mpr (left_ne_zero_of_mul hm))
            rw [hQ1] at hle; simp only [Finsupp.coe_add, Pi.add_apply] at hle; exact le_trans (Nat.le_add_right _ _) hle
          rw [hpd0, map_add, map_mul, aeval_X,
            aeval_eq_of_degreeOf_eq_zero (hpd_d1 γ₂ hγ1) (f := ![y, a₄]) (g := ![y, 0])
              (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj),
            aeval_eq_of_degreeOf_eq_zero (hpd_d1 δ₂ hδ1) (f := ![y, a₄]) (g := ![y, 0])
              (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)]
          rfl
        have hκ₃_mul : aeval (![y, 0] : Fin 2 → L) γ₂ * (-κ₃) =
            a₄ * aeval (![y, 0] : Fin 2 → L) (pderiv 0 γ₂) + aeval (![y, 0] : Fin 2 → L) (pderiv 0 δ₂) := by
          dsimp only [κ₃]; rw [mul_neg, mul_div_cancel₀ _ hγ_y, neg_neg, hpd0_c]
        have hBi_eq : aeval μ Bi = -(a₄ * aeval μ Ai) := by
          have := hc_zero (Fin.castAdd 3 i).succ
          linear_combination this
        simp only [hC_p2, pderiv_comm_fin (Fin.castAdd 3 i).succ]
        change (aeval μ (pderiv 4 Bi) + a₄ * aeval μ (pderiv 4 Ai)) +
               (aeval μ (pderiv 5 Bi) + a₄ * aeval μ (pderiv 5 Ai)) +
               (aeval μ (pderiv 6 Bi) + a₄ * aeval μ (pderiv 6 Ai)) = -κ₃ * aeval μ Ai
        have hcancel : aeval (![y, 0] : Fin 2 → L) γ₂ *
            (((aeval μ (pderiv 4 Bi) + a₄ * aeval μ (pderiv 4 Ai)) +
              (aeval μ (pderiv 5 Bi) + a₄ * aeval μ (pderiv 5 Ai)) +
              (aeval μ (pderiv 6 Bi) + a₄ * aeval μ (pderiv 6 Ai))) - (-κ₃ * aeval μ Ai)) = 0 := by
          linear_combination h2 +
            (aeval μ (pderiv 4 Ai) + aeval μ (pderiv 5 Ai) + aeval μ (pderiv 6 Ai)) * ha4γ -
            aeval (![y, 0] : Fin 2 → L) (pderiv 0 γ₂) * hBi_eq -
            aeval μ Ai * hκ₃_mul
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hγ_y)
      rw [Fin.sum_univ_six]
      change s1 * MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 1 Cshift)) +
        s1 * MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 2 Cshift)) +
        s1 * MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 3 Cshift)) +
        (κ₂ * s2) * MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 4 Cshift)) +
        (κ₂ * s2) * MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 5 Cshift)) +
        (κ₂ * s2) * MvPolynomial.eval (0 : Fin 7 → L) (pderiv (Fin.castAdd 3 i).succ (pderiv 6 Cshift)) =
        -(κ₂ * κ₃) * s2 * aeval μ Ai
      linear_combination s1 * hsum_L + (κ₂ * s2) * hsum_R
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨hκ₃_ne, hC2_d0, hC2_sqfree, hA1_tau, hpolar_tau, hpolar_flat⟩

end PureLevel2Simple

/-! ## Section 3: §14 & §18.2 — Repeated pure-level-2 realization -/

section PureLevel2Repeated

variable {K : Type*} [Field K] [CharZero K]

theorem Internal.coeff_add {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  (MvPolynomial.lcoeff R m).map_add p q

theorem Internal.eval_eq_of_degreeOf_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin n) R} {i : Fin n} (hP : P.degreeOf i = 0) {f g : Fin n → R}
    (hfg : ∀ j, j ≠ i → f j = g j) :
    MvPolynomial.eval f P = MvPolynomial.eval g P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    have h0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support j hm).trans hP.le)
    simp [h0]
  · rw [hfg j hji]

theorem Internal.eval_aeval {σ τ R : Type*} [CommSemiring R]
    (u : τ → R) (g : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.eval u (aeval g P) = MvPolynomial.eval (fun i => MvPolynomial.eval u (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, eval_X]

-- Keep the original implicit hypothesis for compatibility with existing callers.
set_option linter.unusedSectionVars false in
/-- Univariate Taylor extraction: the `d`-th coefficient of `P(z + t • v)` equals
`eval v (homogeneousComponent d (coefficientShift z P))`. -/
theorem coeff_aeval_add_mul_X {L : Type*} [Field L] [Algebra K L]
    (z v : Fin 7 → L) (P : MvPolynomial (Fin 7) K) (d : ℕ) :
    (aeval (fun i : Fin 7 => Polynomial.C (z i) + Polynomial.C (v i) * Polynomial.X) P).coeff d =
      MvPolynomial.eval v (homogeneousComponent d (coefficientShift z P)) := by
  have hshift : aeval (fun i : Fin 7 => Polynomial.C (z i) + Polynomial.C (v i) * Polynomial.X) P =
      aeval (fun i : Fin 7 => Polynomial.C (v i) * Polynomial.X) (coefficientShift z P) := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      have hC : coefficientShift z (C c : MvPolynomial (Fin 7) K) = C (algebraMap K L c) := by
        simp [coefficientShift, shiftHom]
      rw [hC, aeval_C, aeval_C]
      rfl
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      have hX : coefficientShift z (X j : MvPolynomial (Fin 7) K) = X j + C (z j) := by
        simp [coefficientShift, shiftHom]
      rw [map_mul, map_mul, map_mul, hX, hp, aeval_X, map_add, aeval_X, aeval_C]
      change _ * (Polynomial.C (z j) + Polynomial.C (v j) * Polynomial.X) =
        _ * (Polynomial.C (v j) * Polynomial.X + Polynomial.C (z j))
      ring
  rw [hshift]
  have hF : ∀ F : MvPolynomial (Fin 7) L,
      (aeval (fun i : Fin 7 => Polynomial.C (v i) * Polynomial.X) F).coeff d =
        MvPolynomial.eval v (homogeneousComponent d F) := by
    intro F
    induction F using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.coeff_add, map_add, map_add, hp, hq]
    | monomial m c =>
      have hpow : ∀ (i : Fin 7) (k : ℕ),
          (Polynomial.C (v i) * Polynomial.X) ^ k = Polynomial.C (v i ^ k) * Polynomial.X ^ k := fun i k => by
        rw [mul_pow, ← map_pow]
      have hprod : (∏ i ∈ m.support, (Polynomial.C (v i) * Polynomial.X) ^ m i) =
          Polynomial.C (∏ i ∈ m.support, v i ^ m i) * Polynomial.X ^ m.degree := by
        simp_rw [hpow]
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
        rfl
      have hlhs : aeval (fun i : Fin 7 => Polynomial.C (v i) * Polynomial.X) (monomial m c) =
          Polynomial.C (c * ∏ i ∈ m.support, v i ^ m i) * Polynomial.X ^ m.degree := by
        rw [aeval_monomial, Finsupp.prod, hprod]
        change Polynomial.C c * _ = _
        rw [map_mul]; ring
      rw [hlhs, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hmd : m.degree = d
      · rw [ite_eq_left hmd.symm, mul_one]
        have hhom : homogeneousComponent d (monomial m c) = monomial m c := by
          ext e; rw [coeff_homogeneousComponent, coeff_monomial]
          by_cases hme : m = e
          · subst hme; simp [hmd]
          · split_ifs <;> simp
        rw [hhom, eval_monomial, Finsupp.prod]
      · rw [ite_eq_right (Ne.symm hmd), mul_zero]
        have hhom : homogeneousComponent d (monomial m c) = 0 := by
          ext e; rw [coeff_homogeneousComponent, coeff_monomial]
          by_cases hme : m = e
          · subst hme; simp [hmd]
          · split_ifs <;> simp
        rw [hhom, map_zero]
  exact hF (coefficientShift z P)

/-- **Derivative transport under common invertible Möbius pullback (`cubePull`)**:
If `R` is multiaffine, `gdet g ≠ 0`, `u : Fin 8 → K` lies off the poles of `g`, and
`(cubePull R (fun _ ↦ g)) u = 0`, then for every slot `k : Fin 8`:
`(∂_k R')(u) = (∏ i, d u_i + e) · (gdet g / (d u_k + e)²) · (∂_k R)(g ∘ u)`. -/
theorem eval_pderiv_cubePull_const_of_eval_eq_zero {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {u : Fin 8 → K}
    (hu : ∀ i : Fin 8, g.2.2.1 * u i + g.2.2.2 ≠ 0)
    (hzero : MvPolynomial.eval u (cubePull R (fun _ ↦ g)) = 0) (k : Fin 8) :
    MvPolynomial.eval u (pderiv k (cubePull R (fun _ ↦ g))) =
      (∏ i : Fin 8, (g.2.2.1 * u i + g.2.2.2)) *
        (gdet g / (g.2.2.1 * u k + g.2.2.2) ^ 2) *
        MvPolynomial.eval (fun i => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) (pderiv k R) := by
  classical
  classical
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set R' := cubePull R (fun _ ↦ g)
  have hR' : PolyMA R' := polyMA_cubePull R _
  -- Pick `t : K` with `t ≠ u k` and `g.2.2.1 * t + g.2.2.2 ≠ 0`
  have hcd : g.2.2.1 ≠ 0 ∨ g.2.2.2 ≠ 0 := by
    by_contra h; push Not at h; exact hg (by simp [gdet, h.1, h.2])
  have hex_t : ∃ t : K, t ≠ u k ∧ g.2.2.1 * t + g.2.2.2 ≠ 0 := by
    by_cases hc : g.2.2.1 = 0
    · have hd : g.2.2.2 ≠ 0 := hcd.resolve_left (not_not.mpr hc)
      exact ⟨u k + 1, by intro h; exact one_ne_zero (by linear_combination h), by simp [hc, hd]⟩
    · obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({u k, -g.2.2.2 / g.2.2.1} : Finset K)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      refine ⟨t, ht.1, fun h0 => ht.2 ?_⟩
      exact (eq_div_iff hc).mpr (by linear_combination h0)
  obtain ⟨t, htu, ht_den⟩ := hex_t
  have hsub_ne : t - u k ≠ 0 := sub_ne_zero.mpr htu
  -- For any multiaffine `P`, `eval (update w k t) P - eval w P = (t - w k) * eval w (pderiv k P)`
  have haff : ∀ (P : MvPolynomial (Fin 8) K) (hP : PolyMA P) (w : Fin 8 → K) (s : K),
      MvPolynomial.eval (update w k s) P - MvPolynomial.eval w P =
        (s - w k) * MvPolynomial.eval w (pderiv k P) := by
    intro P hP w s
    obtain ⟨hdec, hA, hB⟩ := affine_decomp_var k (hP k)
    conv_lhs => rw [hdec]
    simp only [map_add, map_mul, eval_X, update_self]
    rw [eval_eq_of_degreeOf_eq_zero hA (f := update w k s) (g := w) (fun j hj => by simp [update, hj]),
        eval_eq_of_degreeOf_eq_zero hB (f := update w k s) (g := w) (fun j hj => by simp [update, hj])]
    ring
  -- `eval (g ∘ u) R = 0` from `hzero`
  have hzero_R : MvPolynomial.eval (fun i => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) R = 0 := by
    have h1 := eval_cubePull_const hR g u hu
    rw [show cubePull R (fun _ ↦ g) = R' from rfl, hzero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ => hu i)
  -- Evaluate `R'` at `update u k t` via `eval_cubePull_const`!
  have hu' : ∀ i : Fin 8, g.2.2.1 * update u k t i + g.2.2.2 ≠ 0 := fun i => by
    by_cases hik : i = k
    · subst hik; simpa [update] using ht_den
    · simpa [update, hik] using hu i
  have hev_t := eval_cubePull_const hR g (update u k t) hu'
  change MvPolynomial.eval (update u k t) R' = _ at hev_t
  have h1 := haff R' hR' u t
  rw [hzero, sub_zero] at h1
  have h2 := haff R hR (fun i => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2))
    ((g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2))
  rw [hzero_R, sub_zero] at h2
  have hupd_eq : (fun i : Fin 8 => (g.1 * update u k t i + g.2.1) / (g.2.2.1 * update u k t i + g.2.2.2)) =
      update (fun i => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) k
        ((g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2)) := by
    funext i; by_cases hik : i = k <;> simp [update, hik]
  rw [hupd_eq, h2] at hev_t
  rw [h1] at hev_t
  -- Factor out `∏_{i ≠ k} (d u_i + e)` from `∏ i, (d (update u k t i) + e)`!
  have hprod_rel : (∏ i : Fin 8, (g.2.2.1 * update u k t i + g.2.2.2)) * (g.2.2.1 * u k + g.2.2.2) =
      (∏ i : Fin 8, (g.2.2.1 * u i + g.2.2.2)) * (g.2.2.1 * t + g.2.2.2) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have herase : ∏ x ∈ Finset.univ.erase k, (g.2.2.1 * update u k t x + g.2.2.2) =
        ∏ x ∈ Finset.univ.erase k, (g.2.2.1 * u x + g.2.2.2) :=
      Finset.prod_congr rfl fun x hx => by simp [update, Finset.ne_of_mem_erase hx]
    rw [herase, update_self]; ring
  have hdiff : ((g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2) -
        (g.1 * u k + g.2.1) / (g.2.2.1 * u k + g.2.2.2)) *
      (g.2.2.1 * t + g.2.2.2) * (g.2.2.1 * u k + g.2.2.2) = gdet g * (t - u k) := by
    have huk := hu k
    have h1 := div_mul_cancel₀ (g.1 * t + g.2.1) ht_den
    have h2 := div_mul_cancel₀ (g.1 * u k + g.2.1) huk
    dsimp only [gdet]
    linear_combination (g.2.2.1 * u k + g.2.2.2) * h1 - (g.2.2.1 * t + g.2.2.2) * h2
  have huk := hu k
  have hmul : (t - u k) * (g.2.2.1 * u k + g.2.2.2) ^ 2 *
      (MvPolynomial.eval u (pderiv k R') -
        (∏ i : Fin 8, (g.2.2.1 * u i + g.2.2.2)) * (gdet g / (g.2.2.1 * u k + g.2.2.2) ^ 2) *
          MvPolynomial.eval (fun i => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) (pderiv k R)) = 0 := by
    have hmul_eq := congrArg (· * (g.2.2.1 * u k + g.2.2.2) ^ 2) hev_t
    have hRHS_eq : (∏ i : Fin 8, (g.2.2.1 * update u k t i + g.2.2.2)) *
        (((g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2) -
          (g.1 * u k + g.2.1) / (g.2.2.1 * u k + g.2.2.2)) *
          MvPolynomial.eval (fun i => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) (pderiv k R)) *
        (g.2.2.1 * u k + g.2.2.2) ^ 2 =
        (t - u k) * (∏ i : Fin 8, (g.2.2.1 * u i + g.2.2.2)) * gdet g *
          MvPolynomial.eval (fun i => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) (pderiv k R) := by
      calc _ = ((∏ i : Fin 8, (g.2.2.1 * update u k t i + g.2.2.2)) * (g.2.2.1 * u k + g.2.2.2)) *
            (((g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2) -
              (g.1 * u k + g.2.1) / (g.2.2.1 * u k + g.2.2.2)) * (g.2.2.1 * u k + g.2.2.2)) *
            MvPolynomial.eval (fun i => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) (pderiv k R) := by ring
        _ = (∏ i : Fin 8, (g.2.2.1 * u i + g.2.2.2)) *
            (((g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2) -
              (g.1 * u k + g.2.1) / (g.2.2.1 * u k + g.2.2.2)) *
              (g.2.2.1 * t + g.2.2.2) * (g.2.2.1 * u k + g.2.2.2)) *
            MvPolynomial.eval (fun i => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) (pderiv k R) := by
          rw [hprod_rel]; ring
        _ = _ := by rw [hdiff]; ring
    rw [hRHS_eq] at hmul_eq
    have hdiv : (g.2.2.1 * u k + g.2.2.2) ^ 2 * (gdet g / (g.2.2.1 * u k + g.2.2.2) ^ 2) = gdet g :=
      mul_div_cancel₀ _ (pow_ne_zero 2 huk)
    linear_combination hmul_eq -
      (t - u k) * (∏ i : Fin 8, (g.2.2.1 * u i + g.2.2.2)) *
        MvPolynomial.eval (fun i => (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2)) (pderiv k R) * hdiv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hsub_ne (pow_ne_zero 2 huk)))

set_option maxHeartbeats 800000 in
/-- **Generic repeated affine level datum (`docs/conjectures/o2-rds-astra.md` §14 & Lemma 18.2)**:
For any `PolyMA R'` with `levelPoly R' = rename embLeft (rename midToLeft M) * (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c)`
(`κ ≠ 0`, `M ≠ 0`), computes over `L = LevelField K` (with `y₀ = κ q + c`, `a₄ = κ y₀ + c`,
`μ = upperLevel7 p q y₀`):
1. Regular lower pivot `a₀ ≠ 0`, lower solve `B(lower) + y₀ A(lower) = 0`, and lower gradient sum
   `G 0 + G 1 + G 2 = 0`, `G 3 + G 4 + G 5 = κ ≠ 0`.
2. Vanishing upper values & base derivatives: `A₀ = C₀ = 0`, `(A₁)₀ = (C₁)₀ = 0`.
3. Directional Taylor evaluations along `e₄+e₅+e₆`:
   - `A₁(e₄+e₅+e₆) = 0`, `C₁(e₄+e₅+e₆) = 0`,
   - `A₂(e₄+e₅+e₆) = M(p, q) ≠ 0`,
   - `C₂(e₄+e₅+e₆) = 0`,
   - `C₃(e₄+e₅+e₆) = -κ * M(p, q) ≠ 0`,
   - For any `k : L`, `(B + (a₄ - k) A)₂(e₄+e₅+e₆) = -k * M(p, q)`. -/
theorem d2_repeated_affine_levelDatum {R' : MvPolynomial (Fin 8) K} (hR' : PolyMA R')
    {κ c : K} {M : MvPolynomial (Fin 2) K} (hκ : κ ≠ 0) (hM : M ≠ 0)
    (hfac' : levelPoly R' = rename embLeft (rename midToLeft M) *
      (X 2 - C κ * X 1 - C c) ^ 2 * (X 3 - C κ * X 2 - C c)) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let κL : L := algebraMap K L κ; let cL : L := algebraMap K L c
    let y₀ : L := κL * q + cL
    let a₄ : L := κL * y₀ + cL
    let a₀ : L := aeval (lowerLevel7 x p q) (pivot7Free R')
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R')) +
        y₀ * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R'))) / a₀
    let μ : Fin 7 → L := upperLevel7 p q y₀
    let Ashift := coefficientShift μ (pivot7Free R')
    let Cshift := coefficientShift μ (const7Free R') + C a₄ * Ashift
    a₀ ≠ 0 ∧
    aeval (lowerLevel7 x p q) (const7Free R') + y₀ * a₀ = 0 ∧
    (∀ k : Fin 6,
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R')) +
        y₀ * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R')) = -(a₀ * G k)) ∧
    G 0 + G 1 + G 2 = 0 ∧
    G 3 + G 4 + G 5 = κL ∧
    homogeneousComponent 0 Ashift = 0 ∧
    homogeneousComponent 0 Cshift = 0 ∧
    (homogeneousComponent 1 Ashift).degreeOf 0 = 0 ∧
    (homogeneousComponent 1 Cshift).degreeOf 0 = 0 ∧
    MvPolynomial.eval (![0, 0, 0, 0, 1, 1, 1]) (homogeneousComponent 1 Ashift) = 0 ∧
    MvPolynomial.eval (![0, 0, 0, 0, 1, 1, 1]) (homogeneousComponent 1 Cshift) = 0 ∧
    aeval (![p, q] : Fin 2 → L) M ≠ 0 ∧
    MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 Ashift)) =
      aeval (![p, q] : Fin 2 → L) M ∧
    MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 Cshift)) = 0 ∧
    MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 3 Cshift)) =
      -(κL * aeval (![p, q] : Fin 2 → L) M) ∧
    (∀ k : L,
      MvPolynomial.eval (![0, 0, 0, 1, 1, 1])
        (drop0 (homogeneousComponent 2 (coefficientShift μ (const7Free R') + C (a₄ - k) * Ashift))) =
        -(k * aeval (![p, q] : Fin 2 → L) M)) := by
  have _ := hκ
  intro L emb x p q κL cL y₀ a₄ a₀ G μ Ashift Cshift
  have hemb_inj : Function.Injective emb := IsFractionRing.injective (MvPolynomial (Fin 3) K) L
  have heval_xpq : ∀ Q : MvPolynomial (Fin 3) K, Q ≠ 0 → aeval (![x, p, q] : Fin 3 → L) Q ≠ 0 := by
    intro Q hQne
    have hvec : (![x, p, q] : Fin 3 → L) = fun i : Fin 3 => emb (X i) := by funext i; fin_cases i <;> rfl
    rw [hvec, aeval_levelField_X]
    exact fun h => hQne (hemb_inj (h.trans (map_zero _).symm))
  have heval_pq : ∀ Q : MvPolynomial (Fin 2) K, Q ≠ 0 → aeval (![p, q] : Fin 2 → L) Q ≠ 0 := by
    intro Q hQne
    have hren : aeval (![p, q] : Fin 2 → L) Q = aeval (![x, p, q] : Fin 3 → L) (rename (![1, 2] : Fin 2 → Fin 3) Q) := by
      rw [aeval_rename]; congr 2; funext i; fin_cases i <;> rfl
    rw [hren]
    exact heval_xpq _ fun h => hQne (rename_injective (![1, 2] : Fin 2 → Fin 3) (by decide) (h.trans (map_zero _).symm))
  have heval_xp : ∀ Q : MvPolynomial (Fin 2) K, Q ≠ 0 → aeval (![x, p] : Fin 2 → L) Q ≠ 0 := by
    intro Q hQne
    have hren : aeval (![x, p] : Fin 2 → L) Q = aeval (![x, p, q] : Fin 3 → L) (rename (![0, 1] : Fin 2 → Fin 3) Q) := by
      rw [aeval_rename]; congr 2; funext i; fin_cases i <;> rfl
    rw [hren]
    exact heval_xpq _ fun h => hQne (rename_injective (![0, 1] : Fin 2 → Fin 3) (by decide) (h.trans (map_zero _).symm))
  have hM_pq : aeval (![p, q] : Fin 2 → L) M ≠ 0 := heval_pq M hM
  have hM_xp : aeval (![x, p] : Fin 2 → L) M ≠ 0 := heval_xp M hM
  -- Compute `rename levelMap7 (pivot7Free R') = rename embLeft (rename midToLeft M) * (X 2 - C κ * X 1 - C c) ^ 2`
  have hpiv_fac : rename levelMap7 (pivot7Free R') =
      rename embLeft (rename midToLeft M) * (X 2 - C κ * X 1 - C c) ^ 2 := by
    rw [← pderiv_3_levelPoly hR', hfac']
    have hp3_L : pderiv (3 : Fin 4) (rename embLeft (rename midToLeft M)) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun hm => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename embLeft _ hm)
        fin_cases i <;> simp [embLeft] at hi
    have hp3_M : pderiv (3 : Fin 4) ((X 2 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) ^ 2) = 0 := by
      rw [pderiv_pow]; simp [pderiv_X]
    have hp3_R : pderiv (3 : Fin 4) (X 3 - C κ * X 2 - C c : MvPolynomial (Fin 4) K) = 1 := by
      simp [pderiv_X]
    simp only [Derivation.leibniz, smul_eq_mul, hp3_L, hp3_M, hp3_R, mul_zero,
      add_zero, mul_one]
  -- Lower pivot `a₀ = M(x, p) * (q - κ p - c)² ≠ 0`
  have hcomp_low : (![x, p, q, y₀] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 x p q := by
    funext i; fin_cases i <;> rfl
  have hq_lin_ne : q - κL * p - cL ≠ 0 := by
    have hpoly : aeval (![x, p, q] : Fin 3 → L) (X 2 - C κ * X 1 - C c : MvPolynomial (Fin 3) K) =
        q - κL * p - cL := by simp [x, p, q, κL, cL]
    rw [← hpoly]
    refine heval_xpq _ fun h0 => ?_
    have hc := congrArg (fun F : MvPolynomial (Fin 3) K => F.coeff (Finsupp.single 2 1)) h0
    change (X 2 - C κ * X 1 - C c : MvPolynomial (Fin 3) K).coeff (Finsupp.single 2 1) = 0 at hc
    rw [coeff_sub, coeff_sub, coeff_X, coeff_C_mul, coeff_X, coeff_C] at hc
    simp [Finsupp.ext_iff, Fin.forall_fin_succ] at hc
  have ha₀_val : a₀ = aeval (![x, p] : Fin 2 → L) M * (q - κL * p - cL) ^ 2 := by
    have h1 : a₀ = aeval (![x, p, q, y₀] : Fin 4 → L) (rename levelMap7 (pivot7Free R')) := by
      rw [aeval_rename, hcomp_low]
    rw [h1, hpiv_fac, map_mul, map_pow, aeval_rename, aeval_rename]
    have hv : ((![x, p, q, y₀] : Fin 4 → L) ∘ embLeft) ∘ midToLeft = ![x, p] := by
      funext i; fin_cases i <;> rfl
    rw [hv]; simp [κL, cL]
  have ha₀_ne : a₀ ≠ 0 := by rw [ha₀_val]; exact mul_ne_zero hM_xp (pow_ne_zero 2 hq_lin_ne)
  -- Lower solve
  have hsol : aeval (lowerLevel7 x p q) (const7Free R') + y₀ * a₀ = 0 := by
    have hev := congrArg (aeval (![x, p, q, y₀] : Fin 4 → L)) (levelPoly_eq_X3_mul_add hR')
    rw [hfac'] at hev
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, aeval_rename, hcomp_low] at hev
    change _ * (y₀ - κL * q - cL) = y₀ * a₀ + aeval (lowerLevel7 x p q) (const7Free R') at hev
    have hy0 : y₀ - κL * q - cL = 0 := by dsimp only [y₀]; ring
    rw [hy0, mul_zero] at hev; linear_combination -hev
  have hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R')) +
        y₀ * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R')) = -(a₀ * G k) := fun k => by
    dsimp only [G]; rw [mul_div_cancel₀ _ ha₀_ne]; ring
  -- `G 0 + G 1 + G 2 = 0` and `G 3 + G 4 + G 5 = κL`
  have hG123 : G 0 + G 1 + G 2 = 0 := by
    have hpoly := congrArg (pderiv (1 : Fin 4)) (levelPoly_eq_X3_mul_add hR')
    rw [hfac'] at hpoly
    have hp1X : pderiv (1 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    have hp1R : pderiv (1 : Fin 4) (X 3 - C κ * X 2 - C c : MvPolynomial (Fin 4) K) = 0 := by
      simp [pderiv_X]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hp1X, hp1R, pderiv_1_rename_levelMap7,
      mul_zero, add_zero, zero_add] at hpoly
    have h1 := congrArg (aeval (![x, p, q, y₀] : Fin 4 → L)) hpoly
    simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, aeval_rename, hcomp_low] at h1
    have hy0 : (![x, p, q, y₀] : Fin 4 → L) 3 - algebraMap K L κ * (![x, p, q, y₀] : Fin 4 → L) 2 - algebraMap K L c = 0 := by
      change y₀ - κL * q - cL = 0; dsimp only [y₀]; ring
    rw [hy0, zero_mul] at h1
    have hv3 : (![x, p, q, y₀] : Fin 4 → L) 3 = y₀ := rfl
    rw [hv3] at h1
    have hg0 : aeval (lowerLevel7 x p q) (pderiv 1 (const7Free R')) +
        y₀ * aeval (lowerLevel7 x p q) (pderiv 1 (pivot7Free R')) = -(a₀ * G 0) := hgrad 0
    have hg1 : aeval (lowerLevel7 x p q) (pderiv 2 (const7Free R')) +
        y₀ * aeval (lowerLevel7 x p q) (pderiv 2 (pivot7Free R')) = -(a₀ * G 1) := hgrad 1
    have hg2 : aeval (lowerLevel7 x p q) (pderiv 3 (const7Free R')) +
        y₀ * aeval (lowerLevel7 x p q) (pderiv 3 (pivot7Free R')) = -(a₀ * G 2) := hgrad 2
    have hsum : -(a₀ * (G 0 + G 1 + G 2)) = 0 := by
      linear_combination -(hg0 + hg1 + hg2 + h1)
    exact (mul_eq_zero.mp (neg_eq_zero.mp hsum)).resolve_left ha₀_ne
  have hG456 : G 3 + G 4 + G 5 = κL := by
    have hpoly := congrArg (pderiv (2 : Fin 4)) (levelPoly_eq_X3_mul_add hR')
    rw [hfac'] at hpoly
    have hp2X : pderiv (2 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    have hp2R : pderiv (2 : Fin 4) (X 3 - C κ * X 2 - C c : MvPolynomial (Fin 4) K) = -C κ := by
      simp [pderiv_X]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hp2X, hp2R, pderiv_2_rename_levelMap7,
      mul_zero, add_zero] at hpoly
    have h1 := congrArg (aeval (![x, p, q, y₀] : Fin 4 → L)) hpoly
    simp only [map_add, map_mul, map_sub, map_neg, map_pow, aeval_X, aeval_C, aeval_rename, hcomp_low] at h1
    have hv : ((![x, p, q, y₀] : Fin 4 → L) ∘ embLeft) ∘ midToLeft = ![x, p] := by
      funext i; fin_cases i <;> rfl
    rw [hv] at h1
    have hy0 : (![x, p, q, y₀] : Fin 4 → L) 3 - algebraMap K L κ * (![x, p, q, y₀] : Fin 4 → L) 2 - algebraMap K L c = 0 := by
      change y₀ - κL * q - cL = 0; dsimp only [y₀]; ring
    have hv1 : (![x, p, q, y₀] : Fin 4 → L) 1 = p := rfl
    have hv2 : (![x, p, q, y₀] : Fin 4 → L) 2 = q := rfl
    have hv3 : (![x, p, q, y₀] : Fin 4 → L) 3 = y₀ := rfl
    rw [hy0, zero_mul, add_zero, hv1, hv2, hv3] at h1
    change aeval (![x, p] : Fin 2 → L) M * (q - κL * p - cL) ^ 2 * (-κL) = _ at h1
    rw [← ha₀_val] at h1
    have hg3 : aeval (lowerLevel7 x p q) (pderiv 4 (const7Free R')) +
        y₀ * aeval (lowerLevel7 x p q) (pderiv 4 (pivot7Free R')) = -(a₀ * G 3) := hgrad 3
    have hg4 : aeval (lowerLevel7 x p q) (pderiv 5 (const7Free R')) +
        y₀ * aeval (lowerLevel7 x p q) (pderiv 5 (pivot7Free R')) = -(a₀ * G 4) := hgrad 4
    have hg5 : aeval (lowerLevel7 x p q) (pderiv 6 (const7Free R')) +
        y₀ * aeval (lowerLevel7 x p q) (pderiv 6 (pivot7Free R')) = -(a₀ * G 5) := hgrad 5
    have hsum : a₀ * (G 3 + G 4 + G 5 - κL) = 0 := by
      linear_combination hg3 + hg4 + hg5 + h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left ha₀_ne)
  -- Directional univariate Taylor polynomials along `v = ![0, 0, 0, 0, 1, 1, 1]`!
  let vR : Fin 7 → L := ![0, 0, 0, 0, 1, 1, 1]
  have hvec_t : (fun i : Fin 7 => Polynomial.C (μ i) + Polynomial.C (vR i) * Polynomial.X) =
      (![Polynomial.C p, Polynomial.C q, Polynomial.C y₀ + Polynomial.X, Polynomial.C a₄] : Fin 4 → Polynomial L) ∘
        levelMap7 := by
    funext i; fin_cases i <;> simp [μ, upperLevel7, vR, levelMap7]
  have hM_C : ∀ Q : MvPolynomial (Fin 2) K,
      aeval (![Polynomial.C p, Polynomial.C q] : Fin 2 → Polynomial L) Q =
        Polynomial.C (aeval (![p, q] : Fin 2 → L) Q) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a j ha => rw [map_mul, map_mul, map_mul, ha]; fin_cases j <;> simp
  have hlin1 : Polynomial.C y₀ + Polynomial.X - Polynomial.C κL * Polynomial.C q - Polynomial.C cL =
      Polynomial.X := by
    have h0 : Polynomial.C y₀ - Polynomial.C κL * Polynomial.C q - Polynomial.C cL = 0 := by
      rw [← map_mul, ← map_sub, ← map_sub]; simp [y₀]
    linear_combination h0
  have hA_poly : aeval (fun i : Fin 7 => Polynomial.C (μ i) + Polynomial.C (vR i) * Polynomial.X)
      (pivot7Free R') = Polynomial.C (aeval (![p, q] : Fin 2 → L) M) * Polynomial.X ^ 2 := by
    rw [hvec_t, ← aeval_rename, hpiv_fac, map_mul, map_pow, map_sub, map_sub, map_mul,
      aeval_rename, aeval_rename, aeval_X, aeval_X, aeval_C, aeval_C]
    have hvL : ((![Polynomial.C p, Polynomial.C q, Polynomial.C y₀ + Polynomial.X, Polynomial.C a₄] :
        Fin 4 → Polynomial L) ∘ embLeft) ∘ midToLeft = ![Polynomial.C p, Polynomial.C q] := by
      funext i; fin_cases i <;> rfl
    rw [hvL, hM_C M]
    change Polynomial.C (aeval (![p, q] : Fin 2 → L) M) *
      (Polynomial.C y₀ + Polynomial.X - Polynomial.C κL * Polynomial.C q - Polynomial.C cL) ^ 2 = _
    rw [hlin1]
  have hC_poly : aeval (fun i : Fin 7 => Polynomial.C (μ i) + Polynomial.C (vR i) * Polynomial.X)
        (const7Free R') + Polynomial.C a₄ *
      aeval (fun i : Fin 7 => Polynomial.C (μ i) + Polynomial.C (vR i) * Polynomial.X)
        (pivot7Free R') =
      Polynomial.C (-(κL * aeval (![p, q] : Fin 2 → L) M)) * Polynomial.X ^ 3 := by
    have h1 := congrArg (aeval (![Polynomial.C p, Polynomial.C q, Polynomial.C y₀ + Polynomial.X, Polynomial.C a₄] :
        Fin 4 → Polynomial L)) (levelPoly_eq_X3_mul_add hR')
    rw [hfac'] at h1
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, aeval_rename, ← hvec_t] at h1
    have hvL : ((![Polynomial.C p, Polynomial.C q, Polynomial.C y₀ + Polynomial.X, Polynomial.C a₄] :
        Fin 4 → Polynomial L) ∘ embLeft) ∘ midToLeft = ![Polynomial.C p, Polynomial.C q] := by
      funext i; fin_cases i <;> rfl
    rw [hvL, hM_C M] at h1
    have hlin2 : Polynomial.C a₄ - Polynomial.C κL * (Polynomial.C y₀ + Polynomial.X) - Polynomial.C cL =
        -(Polynomial.C κL * Polynomial.X) := by
      rw [mul_add, ← map_mul]
      have ha4_eq : Polynomial.C a₄ - Polynomial.C (κL * y₀) - Polynomial.C cL = 0 := by
        rw [← map_sub, ← map_sub]; simp [a₄]
      linear_combination ha4_eq
    change Polynomial.C (aeval (![p, q] : Fin 2 → L) M) *
      (Polynomial.C y₀ + Polynomial.X - Polynomial.C κL * Polynomial.C q - Polynomial.C cL) ^ 2 *
      (Polynomial.C a₄ - Polynomial.C κL * (Polynomial.C y₀ + Polynomial.X) - Polynomial.C cL) =
      Polynomial.C a₄ * _ + _ at h1
    rw [hlin1, hlin2] at h1
    rw [map_neg, map_mul]
    linear_combination -h1
  -- Extract directional evaluations at degrees `0, 1, 2, 3`!
  have hA_dir : ∀ d : ℕ, MvPolynomial.eval vR (homogeneousComponent d Ashift) =
      (Polynomial.C (aeval (![p, q] : Fin 2 → L) M) * Polynomial.X ^ 2).coeff d := fun d => by
    rw [← hA_poly, coeff_aeval_add_mul_X]
  have hC_dir : ∀ d : ℕ, MvPolynomial.eval vR (homogeneousComponent d Cshift) =
      (Polynomial.C (-(κL * aeval (![p, q] : Fin 2 → L) M)) * Polynomial.X ^ 3).coeff d := fun d => by
    have hhom_add : homogeneousComponent d Cshift =
        homogeneousComponent d (coefficientShift μ (const7Free R')) +
          C a₄ * homogeneousComponent d Ashift := by
      dsimp only [Cshift]; rw [map_add, homogeneousComponent_C_mul]
    rw [hhom_add, map_add, map_mul, eval_C, ← coeff_aeval_add_mul_X, ← coeff_aeval_add_mul_X,
      ← Polynomial.coeff_C_mul, ← Polynomial.coeff_add, hC_poly]
  have hdrop_eval : ∀ F : MvPolynomial (Fin 7) L,
      MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 F) = MvPolynomial.eval vR F := fun F => by
    induction F using MvPolynomial.induction_on with
    | C r => simp [drop0]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, map_mul, ha]
      congr 1
      refine Fin.cases (by simp [drop0, vR]) (fun k => by
        simp only [drop0, aeval_X, Fin.cases_succ, eval_X]
        fin_cases k <;> rfl) j
  have hA0 : homogeneousComponent 0 Ashift = 0 := by
    rw [homogeneousComponent_zero_eq_C_eval_zero]
    have h0 := hA_dir 0
    rw [homogeneousComponent_zero_eq_C_eval_zero, eval_C] at h0
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, mul_zero] at h0
    rw [h0, map_zero]
  have hC0 : homogeneousComponent 0 Cshift = 0 := by
    rw [homogeneousComponent_zero_eq_C_eval_zero]
    have h0 := hC_dir 0
    rw [homogeneousComponent_zero_eq_C_eval_zero, eval_C] at h0
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, mul_zero] at h0
    rw [h0, map_zero]
  -- `(A₁)₀ = 0` and `(C₁)₀ = 0` from `pderiv 0 (levelPoly R')` at `![p, q, y₀, a₄]`!
  have hup_d0A : aeval μ (pderiv 0 (pivot7Free R')) = 0 := by
    have h1 := congrArg (aeval (![p, q, y₀, a₄] : Fin 4 → L)) (congrArg (pderiv (0 : Fin 4)) hpiv_fac)
    rw [pderiv_0_rename_levelMap7, aeval_rename] at h1
    have hcomp4 : (![p, q, y₀, a₄] : Fin 4 → L) ∘ levelMap7 = μ := by funext i; fin_cases i <;> rfl
    rw [hcomp4] at h1
    have hp0_M : pderiv (0 : Fin 4) ((X 2 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) ^ 2) = 0 := by
      rw [pderiv_pow]; simp [pderiv_X]
    simp only [Derivation.leibniz, smul_eq_mul, hp0_M, mul_zero, zero_add, map_mul, map_pow,
      map_sub, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    have hy0 : y₀ - κL * q - cL = 0 := by dsimp only [y₀]; ring
    change _ = (y₀ - κL * q - cL) ^ 2 * _ at h1
    rw [hy0] at h1; simpa using h1
  have hup_d0B : aeval μ (pderiv 0 (const7Free R')) = 0 := by
    have hpoly := congrArg (pderiv (0 : Fin 4)) (levelPoly_eq_X3_mul_add hR')
    rw [hfac'] at hpoly
    have hp0X : pderiv (0 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    have hp0_M : pderiv (0 : Fin 4) ((X 2 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) ^ 2) = 0 := by
      rw [pderiv_pow]; simp [pderiv_X]
    have hp0_R : pderiv (0 : Fin 4) (X 3 - C κ * X 2 - C c : MvPolynomial (Fin 4) K) = 0 := by
      simp [pderiv_X]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hp0X, hp0_M, hp0_R, pderiv_0_rename_levelMap7,
      mul_zero, add_zero, zero_add] at hpoly
    have h1 := congrArg (aeval (![p, q, y₀, a₄] : Fin 4 → L)) hpoly
    have hcomp4 : (![p, q, y₀, a₄] : Fin 4 → L) ∘ levelMap7 = μ := by funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, aeval_rename, hcomp4, hup_d0A,
      mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    have hy0 : y₀ - κL * q - cL = 0 := by dsimp only [y₀]; ring
    change _ * ((y₀ - κL * q - cL) ^ 2 * _) = _ at h1
    rw [hy0] at h1; simpa using h1.symm
  have hA1_d0 : (homogeneousComponent 1 Ashift).degreeOf 0 = 0 := by
    rw [homogeneousComponent_one_eq_sum]
    apply Nat.eq_zero_of_le_zero
    refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun j _ => ?_)
    by_cases hj : j = 0
    · subst hj
      rw [show Ashift = coefficientShift μ (pivot7Free R') from rfl, pderiv_coefficientShift,
        eval_zero_coefficientShift, hup_d0A, map_zero, zero_mul, degreeOf_zero]
    · refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right (Ne.symm hj)]
  have hC1_d0 : (homogeneousComponent 1 Cshift).degreeOf 0 = 0 := by
    rw [homogeneousComponent_one_eq_sum]
    apply Nat.eq_zero_of_le_zero
    refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun j _ => ?_)
    by_cases hj : j = 0
    · subst hj
      have h0 : MvPolynomial.eval (0 : Fin 7 → L) (pderiv 0 Cshift) = 0 := by
        simp only [Cshift, Ashift, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero,
          add_zero, pderiv_coefficientShift, eval_C, eval_zero_coefficientShift, map_mul,
          hup_d0B, hup_d0A]
      rw [h0, map_zero, zero_mul, degreeOf_zero]
    · refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right (Ne.symm hj)]
  have hA1_R : MvPolynomial.eval vR (homogeneousComponent 1 Ashift) = 0 := by
    rw [hA_dir 1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
  have hC1_R : MvPolynomial.eval vR (homogeneousComponent 1 Cshift) = 0 := by
    rw [hC_dir 1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
  have hA2_R : MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 Ashift)) =
      aeval (![p, q] : Fin 2 → L) M := by
    rw [hdrop_eval, hA_dir 2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
  have hC2_R : MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 Cshift)) = 0 := by
    rw [hdrop_eval, hC_dir 2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
  have hC3_R : MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 3 Cshift)) =
      -(κL * aeval (![p, q] : Fin 2 → L) M) := by
    rw [hdrop_eval, hC_dir 3, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
  have hD2_R : ∀ k : L,
      MvPolynomial.eval (![0, 0, 0, 1, 1, 1])
        (drop0 (homogeneousComponent 2 (coefficientShift μ (const7Free R') + C (a₄ - k) * Ashift))) =
        -(k * aeval (![p, q] : Fin 2 → L) M) := fun k => by
    have hsplit : coefficientShift μ (const7Free R') + C (a₄ - k) * Ashift = Cshift - C k * Ashift := by
      dsimp only [Cshift]; rw [map_sub]; ring
    rw [hsplit, map_sub, homogeneousComponent_C_mul, map_sub, map_mul, drop0, aeval_C,
      MvPolynomial.algebraMap_eq, map_sub, map_mul, eval_C]
    change MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 Cshift)) -
      k * MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 Ashift)) = _
    rw [hC2_R, hA2_R]; ring
  exact ⟨ha₀_ne, hsol, hgrad, hG123, hG456, hA0, hC0, hA1_d0, hC1_d0, hA1_R, hC1_R,
    hM_pq, hA2_R, hC2_R, hC3_R, hD2_R⟩

end PureLevel2Repeated

end

end IntegrableSystems.CubeType.O2ResidualD2Realization
