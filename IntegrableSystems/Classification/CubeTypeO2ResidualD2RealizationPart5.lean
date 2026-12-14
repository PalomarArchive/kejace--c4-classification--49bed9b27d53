module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2RealizationPart4

/-!
# Middle-edge global affine realization

Part 5 of `CubeTypeO2ResidualD2Realization`. Transports the cleared middle-edge restrictions and
assembles the global affine realization.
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

section MiddleEdgeRealization

variable {K : Type*} [Field K]

private theorem middleEdge_L12H4_data [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K} (hdc1 : c₀₂.degreeOf 1 = 1)
    (hbl6 : aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 6 (const7Free R) - const7Free R * pderiv 6 (pivot7Free R)) = 0)
    (hA_M3 : evalM3 c₀₂ (pivot7Free R) ≠ 0)
    (hf_M3 : evalM3 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalM3 c₀₂ (pivot7Free R) * atVar 5 (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    evalL12H4 c₀₂ (pivot7Free R) ≠ 0 ∧
    evalL12H4 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalL12H4 c₀₂ (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hA_ma := pivot7Free_ma hGood.1
  have hB_ma := const7Free_ma hGood.1
  let L12 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 3, X 4, X 5, X 6]
  have hL12_H4_A_ne : evalL12H4 c₀₂ (pivot7Free R) ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (X 5))) h0
    have heq : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (X 5)) (evalL12H4 c₀₂ (pivot7Free R)) =
        evalM3 c₀₂ (pivot7Free R) := by
      dsimp only [evalL12H4, evalM3]
      rw [map_sub, map_mul, map_mul, aeval_comp_aeval, aeval_comp_aeval]
      have hat : ∀ Q : MvPolynomial (Fin 2) K,
          aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (X 5)) (atVar 1 Q) = atVar 1 Q := fun Q => by
        rw [atVar, aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [update]
      have hv : (fun i : Fin 7 => aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 (X 5))
          ((![X 0, X 1, X 1, X 3, 0, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) =
          ![X 0, X 1, X 1, X 3, 0, X 5, X 5] := by funext i; fin_cases i <;> simp [update]
      rw [hat, hat, hv]
    rw [heq, map_zero] at h1; exact hA_M3 h1
  refine ⟨hL12_H4_A_ne, ?_⟩
  have hstep := affine_blind_two_vals (hA_ma 6) (hB_ma 6) (σ := L12) rfl hbl6 (X 6) (X 5)
  have hupd1 : update L12 6 (X 6) = L12 := by funext i; fin_cases i <;> simp [L12, update]
  have hupd2 : update L12 6 (X 5) = ![X 0, X 1, X 1, X 3, X 4, X 5, X 5] := by
    funext i; fin_cases i <;> simp [L12, update]
  rw [hupd1, hupd2] at hstep
  have hγ_ne : pderiv (1 : Fin 2) c₀₂ ≠ 0 := by
    obtain ⟨hdec, _, _⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
    intro h0; rw [h0, mul_zero, zero_add] at hdec; rw [hdec] at hdc1; omega
  have hat1_γ_ne : atVar 1 (pderiv (1 : Fin 2) c₀₂) ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval (![0, X 0, 0, 0, 0, 0, 0] : Fin 7 → MvPolynomial (Fin 2) K)) h0
    rw [map_zero, atVar, aeval_comp_aeval] at h1
    have hv : (fun i : Fin 2 => aeval (![0, X 0, 0, 0, 0, 0, 0] : Fin 7 → MvPolynomial (Fin 2) K)
        ((![X 1, 0] : Fin 2 → MvPolynomial (Fin 7) K) i)) = ![X 0, 0] := by funext i; fin_cases i <;> simp
    rw [hv] at h1
    obtain ⟨_, hγ1, _⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
    have h2 := aeval_eq_of_degreeOf_eq_zero hγ1
        (f := (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K))
        (g := (X : Fin 2 → MvPolynomial (Fin 2) K)) fun j hj => by
      fin_cases j
      · simp
      · exact absurd rfl hj
    rw [h2, aeval_X_left_apply] at h1; exact hγ_ne h1
  have hcross : evalL12H4 c₀₂ (pivot7Free R) * evalM3 c₀₂ (const7Free R) =
      evalL12H4 c₀₂ (const7Free R) * evalM3 c₀₂ (pivot7Free R) := by
    have hzero : (atVar 1 (pderiv (1 : Fin 2) c₀₂)) ^ 2 *
        (evalL12H4 c₀₂ (pivot7Free R) * evalM3 c₀₂ (const7Free R) -
          evalL12H4 c₀₂ (const7Free R) * evalM3 c₀₂ (pivot7Free R)) = 0 := by
      refine MvPolynomial.funext fun u => ?_
      rw [map_mul, map_pow, map_sub, map_mul, map_mul, map_zero]
      by_cases hγu : MvPolynomial.eval u (atVar 1 (pderiv (1 : Fin 2) c₀₂)) = 0
      · rw [hγu, zero_pow (by decide), zero_mul]
      · refine mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
        let γu := MvPolynomial.eval u (atVar 1 (pderiv (1 : Fin 2) c₀₂))
        let δu := MvPolynomial.eval u (atVar 1 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂))
        let u4 : Fin 7 → K := update u 4 (-δu / γu)
        let u0L : Fin 7 → K := ![u 0, u 1, u 1, u 3, 0, u 5, u 6]
        let u0M : Fin 7 → K := ![u 0, u 1, u 1, u 3, 0, u 5, u 5]
        have hu0L : (fun i => MvPolynomial.eval u ((![X 0, X 1, X 1, X 3, 0, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) = u0L := by
          funext i; fin_cases i <;> simp [u0L]
        have hu0M : (fun i => MvPolynomial.eval u ((![X 0, X 1, X 1, X 3, 0, X 5, X 5] : Fin 7 → MvPolynomial (Fin 7) K) i)) = u0M := by
          funext i; fin_cases i <;> simp [u0M]
        have hu4L : (fun i => MvPolynomial.eval u4 (L12 i)) = update u0L 4 (-δu / γu) := by
          funext i; fin_cases i <;> simp [L12, u4, u0L, update]
        have hu4M : (fun i => MvPolynomial.eval u4 ((![X 0, X 1, X 1, X 3, X 4, X 5, X 5] : Fin 7 → MvPolynomial (Fin 7) K) i)) =
            update u0M 4 (-δu / γu) := by
          funext i; fin_cases i <;> simp [u4, u0M, update]
        have hev_h4 : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 4 ≤ 1 →
            MvPolynomial.eval u (evalL12H4 c₀₂ P) = γu * MvPolynomial.eval u4 (aeval L12 P) := fun P hP4 => by
          dsimp only [evalL12H4]
          rw [map_sub, map_mul, map_mul, eval_aeval, eval_aeval, hu0L, eval_aeval, hu4L]
          exact eval_cleared_affine_var hP4 rfl hγu
        have hev_m3 : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 4 ≤ 1 →
            MvPolynomial.eval u (evalM3 c₀₂ P) =
              γu * MvPolynomial.eval u4 (aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 5]) P) := fun P hP4 => by
          dsimp only [evalM3]
          rw [map_sub, map_mul, map_mul, eval_aeval, eval_aeval, hu0M, eval_aeval, hu4M]
          exact eval_cleared_affine_var hP4 rfl hγu
        rw [hev_h4 (pivot7Free R) (hA_ma 4), hev_m3 (const7Free R) (hB_ma 4),
            hev_h4 (const7Free R) (hB_ma 4), hev_m3 (pivot7Free R) (hA_ma 4)]
        have hs := congrArg (MvPolynomial.eval u4) hstep
        rw [map_mul, map_mul] at hs
        calc γu * MvPolynomial.eval u4 (aeval L12 (pivot7Free R)) *
              (γu * MvPolynomial.eval u4 (aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 5]) (const7Free R)))
            = γu * γu * (MvPolynomial.eval u4 (aeval L12 (pivot7Free R)) *
              MvPolynomial.eval u4 (aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 5]) (const7Free R))) := by ring
          _ = γu * γu * (MvPolynomial.eval u4 (aeval L12 (const7Free R)) *
              MvPolynomial.eval u4 (aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 5]) (pivot7Free R))) := by rw [hs]
          _ = γu * MvPolynomial.eval u4 (aeval L12 (const7Free R)) *
              (γu * MvPolynomial.eval u4 (aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 5]) (pivot7Free R))) := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hat1_γ_ne))
  have hmul : evalM3 c₀₂ (pivot7Free R) *
      (evalL12H4 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) -
        evalL12H4 c₀₂ (pivot7Free R) *
          atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) = 0 := by
    linear_combination -(atVar 5 (pderiv 1 c₀₂) * hcross) + evalL12H4 c₀₂ (pivot7Free R) * hf_M3
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA_M3)

private theorem middleEdge_L23H6_data [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K} (hdc1 : c₀₂.degreeOf 1 = 1)
    (hbl4 : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 4 (const7Free R) - const7Free R * pderiv 4 (pivot7Free R)) = 0)
    (hA_M1 : evalM1 c₀₂ (pivot7Free R) ≠ 0)
    (hf_M1 : evalM1 c₀₂ (const7Free R) * atVar 4 (pderiv 1 c₀₂) =
      evalM1 c₀₂ (pivot7Free R) * atVar 4 (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    evalL23H6 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalL23H6 c₀₂ (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hA_ma := pivot7Free_ma hGood.1
  have hB_ma := const7Free_ma hGood.1
  let L23 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 2, X 2, X 4, X 5, X 6]
  have hstep := affine_blind_two_vals (hA_ma 4) (hB_ma 4) (σ := L23) rfl hbl4 (X 4) (X 5)
  have hupd1 : update L23 4 (X 4) = L23 := by funext i; fin_cases i <;> simp [L23, update]
  have hupd2 : update L23 4 (X 5) = ![X 0, X 1, X 2, X 2, X 5, X 5, X 6] := by
    funext i; fin_cases i <;> simp [L23, update]
  rw [hupd1, hupd2] at hstep
  have hM1_5_eq : ∀ P : MvPolynomial (Fin 7) K,
      aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (X 5)) (evalM1 c₀₂ P) = evalM1_5 c₀₂ P := fun P => by
    dsimp only [evalM1, evalM1_5]; rw [map_sub, map_mul, map_mul, aeval_comp_aeval, aeval_comp_aeval]
    have hat : ∀ Q : MvPolynomial (Fin 2) K,
        aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (X 5)) (atVar 2 Q) = atVar 2 Q := fun Q => by
      rw [atVar, aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [update]
    have hv : (fun i : Fin 7 => aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (X 5))
        ((![X 0, X 1, X 2, X 2, X 4, X 4, 0] : Fin 7 → MvPolynomial (Fin 7) K) i)) =
        ![X 0, X 1, X 2, X 2, X 5, X 5, 0] := by funext i; fin_cases i <;> simp [update]
    rw [hat, hat, hv]
  have hA_M1_5 : evalM1_5 c₀₂ (pivot7Free R) ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 5 (X 4))) h0
    have hback : aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 5 (X 4)) (evalM1_5 c₀₂ (pivot7Free R)) =
        evalM1 c₀₂ (pivot7Free R) := by
      dsimp only [evalM1, evalM1_5]; rw [map_sub, map_mul, map_mul, aeval_comp_aeval, aeval_comp_aeval]
      have hat : ∀ Q : MvPolynomial (Fin 2) K,
          aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 5 (X 4)) (atVar 2 Q) = atVar 2 Q := fun Q => by
        rw [atVar, aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [update]
      have hv : (fun i : Fin 7 => aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 5 (X 4))
          ((![X 0, X 1, X 2, X 2, X 5, X 5, 0] : Fin 7 → MvPolynomial (Fin 7) K) i)) =
          ![X 0, X 1, X 2, X 2, X 4, X 4, 0] := by funext i; fin_cases i <;> simp [update]
      rw [hat, hat, hv]
    rw [hback, map_zero] at h1; exact hA_M1 h1
  have hf_M1_5 : evalM1_5 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalM1_5 c₀₂ (pivot7Free R) * atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) := by
    have h1 := congrArg (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (X 5))) hf_M1
    rw [map_mul, map_mul, hM1_5_eq, hM1_5_eq] at h1
    have hat : ∀ Q : MvPolynomial (Fin 2) K,
        aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 (X 5)) (atVar 4 Q) = atVar 5 Q := fun Q => by
      rw [atVar, atVar, aeval_comp_aeval]; congr 2; funext j; fin_cases j <;> simp [update]
    rwa [hat, hat] at h1
  have hγ_ne : pderiv (1 : Fin 2) c₀₂ ≠ 0 := by
    obtain ⟨hdec, _, _⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
    intro h0; rw [h0, mul_zero, zero_add] at hdec; rw [hdec] at hdc1; omega
  have hat2_γ_ne : atVar 2 (pderiv (1 : Fin 2) c₀₂) ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval (![0, 0, X 0, 0, 0, 0, 0] : Fin 7 → MvPolynomial (Fin 2) K)) h0
    rw [map_zero, atVar, aeval_comp_aeval] at h1
    have hv : (fun i : Fin 2 => aeval (![0, 0, X 0, 0, 0, 0, 0] : Fin 7 → MvPolynomial (Fin 2) K)
        ((![X 2, 0] : Fin 2 → MvPolynomial (Fin 7) K) i)) = ![X 0, 0] := by funext i; fin_cases i <;> simp
    rw [hv] at h1
    obtain ⟨_, hγ1, _⟩ := affine_decomp_var (1 : Fin 2) (le_of_eq hdc1)
    have h2 := aeval_eq_of_degreeOf_eq_zero hγ1
        (f := (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K))
        (g := (X : Fin 2 → MvPolynomial (Fin 2) K)) fun j hj => by
      fin_cases j
      · simp
      · exact absurd rfl hj
    rw [h2, aeval_X_left_apply] at h1; exact hγ_ne h1
  have hcross : evalL23H6 c₀₂ (pivot7Free R) * evalM1_5 c₀₂ (const7Free R) =
      evalL23H6 c₀₂ (const7Free R) * evalM1_5 c₀₂ (pivot7Free R) := by
    have hzero : (atVar 2 (pderiv (1 : Fin 2) c₀₂)) ^ 2 *
        (evalL23H6 c₀₂ (pivot7Free R) * evalM1_5 c₀₂ (const7Free R) -
          evalL23H6 c₀₂ (const7Free R) * evalM1_5 c₀₂ (pivot7Free R)) = 0 := by
      refine MvPolynomial.funext fun u => ?_
      rw [map_mul, map_pow, map_sub, map_mul, map_mul, map_zero]
      by_cases hγu : MvPolynomial.eval u (atVar 2 (pderiv (1 : Fin 2) c₀₂)) = 0
      · rw [hγu, zero_pow (by decide), zero_mul]
      · refine mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
        let γu := MvPolynomial.eval u (atVar 2 (pderiv (1 : Fin 2) c₀₂))
        let δu := MvPolynomial.eval u (atVar 2 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂))
        let u6 : Fin 7 → K := update u 6 (-δu / γu)
        let u0L : Fin 7 → K := ![u 0, u 1, u 2, u 2, u 4, u 5, 0]
        let u0M : Fin 7 → K := ![u 0, u 1, u 2, u 2, u 5, u 5, 0]
        have hu0L : (fun i => MvPolynomial.eval u ((![X 0, X 1, X 2, X 2, X 4, X 5, 0] : Fin 7 → MvPolynomial (Fin 7) K) i)) = u0L := by
          funext i; fin_cases i <;> simp [u0L]
        have hu0M : (fun i => MvPolynomial.eval u ((![X 0, X 1, X 2, X 2, X 5, X 5, 0] : Fin 7 → MvPolynomial (Fin 7) K) i)) = u0M := by
          funext i; fin_cases i <;> simp [u0M]
        have hu6L : (fun i => MvPolynomial.eval u6 (L23 i)) = update u0L 6 (-δu / γu) := by
          funext i; fin_cases i <;> simp [L23, u6, u0L, update]
        have hu6M : (fun i => MvPolynomial.eval u6 ((![X 0, X 1, X 2, X 2, X 5, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) =
            update u0M 6 (-δu / γu) := by
          funext i; fin_cases i <;> simp [u6, u0M, update]
        have hev_h6 : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 6 ≤ 1 →
            MvPolynomial.eval u (evalL23H6 c₀₂ P) = γu * MvPolynomial.eval u6 (aeval L23 P) := fun P hP6 => by
          dsimp only [evalL23H6]
          rw [map_sub, map_mul, map_mul, eval_aeval, eval_aeval, hu0L, eval_aeval, hu6L]
          exact eval_cleared_affine_var hP6 rfl hγu
        have hev_m1 : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 6 ≤ 1 →
            MvPolynomial.eval u (evalM1_5 c₀₂ P) =
              γu * MvPolynomial.eval u6 (aeval (![X 0, X 1, X 2, X 2, X 5, X 5, X 6]) P) := fun P hP6 => by
          dsimp only [evalM1_5]
          rw [map_sub, map_mul, map_mul, eval_aeval, eval_aeval, hu0M, eval_aeval, hu6M]
          exact eval_cleared_affine_var hP6 rfl hγu
        rw [hev_h6 (pivot7Free R) (hA_ma 6), hev_m1 (const7Free R) (hB_ma 6),
            hev_h6 (const7Free R) (hB_ma 6), hev_m1 (pivot7Free R) (hA_ma 6)]
        have hs := congrArg (MvPolynomial.eval u6) hstep
        rw [map_mul, map_mul] at hs
        calc γu * MvPolynomial.eval u6 (aeval L23 (pivot7Free R)) *
              (γu * MvPolynomial.eval u6 (aeval (![X 0, X 1, X 2, X 2, X 5, X 5, X 6]) (const7Free R)))
            = γu * γu * (MvPolynomial.eval u6 (aeval L23 (pivot7Free R)) *
              MvPolynomial.eval u6 (aeval (![X 0, X 1, X 2, X 2, X 5, X 5, X 6]) (const7Free R))) := by ring
          _ = γu * γu * (MvPolynomial.eval u6 (aeval L23 (const7Free R)) *
              MvPolynomial.eval u6 (aeval (![X 0, X 1, X 2, X 2, X 5, X 5, X 6]) (pivot7Free R))) := by rw [hs]
          _ = γu * MvPolynomial.eval u6 (aeval L23 (const7Free R)) *
              (γu * MvPolynomial.eval u6 (aeval (![X 0, X 1, X 2, X 2, X 5, X 5, X 6]) (pivot7Free R))) := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hat2_γ_ne))
  have hmul : evalM1_5 c₀₂ (pivot7Free R) *
      (evalL23H6 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) -
        evalL23H6 c₀₂ (pivot7Free R) *
          atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) = 0 := by
    linear_combination -(atVar 5 (pderiv 1 c₀₂) * hcross) + evalL23H6 c₀₂ (pivot7Free R) * hf_M1_5
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA_M1_5)

private theorem cubePull_inv_eval_pivot_const [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) (t₀ : K)
    {u : Fin 7 → K} (hu : ∀ i : Fin 7, u i ≠ 0) :
    let g : K × K × K × K := (t₀, 1, 1, 0)
    let R' := cubePull R (fun _ ↦ g)
    let v : Fin 7 → K := fun i => t₀ + (u i)⁻¹
    MvPolynomial.eval u (pivot7Free R') =
      (∏ i : Fin 7, u i) * (t₀ * MvPolynomial.eval v (pivot7Free R) + MvPolynomial.eval v (const7Free R)) ∧
    MvPolynomial.eval u (const7Free R') =
      (∏ i : Fin 7, u i) * MvPolynomial.eval v (pivot7Free R) := by
  intro g R' v
  have hg : gdet g ≠ 0 := by simp [g, gdet]
  have hGood' : GoodRule R' := goodRule_cubePull_const_of_gdet hGood hg
  have hev_y : ∀ y : K, y ≠ 0 →
      y * MvPolynomial.eval u (pivot7Free R') + MvPolynomial.eval u (const7Free R') =
        (∏ i : Fin 7, u i) *
          (y * (t₀ * MvPolynomial.eval v (pivot7Free R) + MvPolynomial.eval v (const7Free R)) +
            MvPolynomial.eval v (pivot7Free R)) := by
    intro y hy
    have hden : ∀ i : Fin 8, g.2.2.1 * Fin.snoc (α := fun _ => K) u y i + g.2.2.2 ≠ 0 := fun i =>
      Fin.lastCases (by simp only [g, one_mul, add_zero, Fin.snoc_last]; exact hy)
        (fun j => by simp only [g, one_mul, add_zero, Fin.snoc_castSucc]; exact hu j) i
    have h1 := eval_cubePull_const hGood.1 g (Fin.snoc (α := fun _ => K) u y) hden
    have h7 : Fin.snoc (α := fun _ => K) u y 7 = y := by simp [Fin.snoc]
    have hL : MvPolynomial.eval (Fin.snoc (α := fun _ => K) u y) R' =
        y * MvPolynomial.eval u (pivot7Free R') + MvPolynomial.eval u (const7Free R') := by
      conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hGood'.1]
      rw [map_add, map_mul, eval_X, eval_rename, eval_rename]
      have hcomp : Fin.snoc (α := fun _ => K) u y ∘ Fin.castSucc = u := funext (Fin.snoc_castSucc _ _)
      rw [hcomp, h7]
    have hR' : MvPolynomial.eval (fun k => (g.1 * Fin.snoc (α := fun _ => K) u y k + g.2.1) /
          (g.2.2.1 * Fin.snoc (α := fun _ => K) u y k + g.2.2.2)) R =
        (t₀ + y⁻¹) * MvPolynomial.eval v (pivot7Free R) + MvPolynomial.eval v (const7Free R) := by
      conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hGood.1]
      rw [map_add, map_mul, eval_X, eval_rename, eval_rename]
      have hmob : ∀ t : K, t ≠ 0 → (g.1 * t + g.2.1) / (g.2.2.1 * t + g.2.2.2) = t₀ + t⁻¹ := fun t ht => by
        simp only [g, one_mul, add_zero]; rw [add_div, mul_div_cancel_right₀ _ ht, one_div]
      have hcomp : (fun k : Fin 8 => (g.1 * Fin.snoc (α := fun _ => K) u y k + g.2.1) /
            (g.2.2.1 * Fin.snoc (α := fun _ => K) u y k + g.2.2.2)) ∘ Fin.castSucc = v := by
        funext i; simp [Fin.snoc_castSucc, hmob _ (hu i), v]
      rw [hcomp, h7, hmob y hy]
    have hprod : ∏ k : Fin 8, (g.2.2.1 * Fin.snoc (α := fun _ => K) u y k + g.2.2.2) =
        (∏ i : Fin 7, u i) * y := by
      rw [Fin.prod_univ_castSucc]
      simp only [g, one_mul, add_zero, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hL, hR', hprod] at h1
    have hyinv : y * (t₀ + y⁻¹) = y * t₀ + 1 := by rw [mul_add, mul_inv_cancel₀ hy]
    linear_combination h1 + (∏ i : Fin 7, u i) * MvPolynomial.eval v (pivot7Free R) * hyinv
  have h1 := hev_y 1 one_ne_zero
  have h2 := hev_y 2 (by norm_num)
  exact ⟨by linear_combination h2 - h1, by linear_combination 2 * h1 - h2⟩

private theorem aeval_update_var_eq_of_deg_le_one {k : Fin 7} {P : MvPolynomial (Fin 7) K}
    (hPk : P.degreeOf k ≤ 1) (f : Fin 7 → MvPolynomial (Fin 7) K) (hk : f k = 0)
    (v : MvPolynomial (Fin 7) K) :
    aeval (update f k v) P = v * aeval f (pderiv k P) + aeval f P := by
  obtain ⟨hdec, hA, hB⟩ := affine_decomp_var k hPk
  conv_lhs => rw [hdec]
  rw [map_add, map_mul, aeval_X, update_self,
      aeval_eq_of_degreeOf_eq_zero hA (fun j hj => update_of_ne hj _ _),
      aeval_eq_of_degreeOf_eq_zero hB (fun j hj => update_of_ne hj _ _)]
  congr 1; rw [aeval_comp_aeval]; congr 2; funext j
  by_cases hj : j = k
  · subst hj; simp [update, hk]
  · simp [update, hj]

private theorem middleEdge_case_a_zero
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K} {b d e : K} (hb : b ≠ 0) (hd : d ≠ 0)
    (hγ_eq : pderiv (1 : Fin 2) c₀₂ = C d)
    (hδ_eq : aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂ = C b * X 0 + C e)
    (hPi1_A_ne : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R) ≠ 0)
    (hPi1_f : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R) *
        atVar 5 (pderiv 1 c₀₂) =
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂))
    (hL12_H4_A_ne : evalL12H4 c₀₂ (pivot7Free R) ≠ 0)
    (hL12_H4_f : evalL12H4 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalL12H4 c₀₂ (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂))
    (hL23_H6_f : evalL23H6 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalL23H6 c₀₂ (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂))
    (hbl6 : aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 6 (const7Free R) - const7Free R * pderiv 6 (pivot7Free R)) = 0)
    (hbl4 : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 4 (const7Free R) - const7Free R * pderiv 4 (pivot7Free R)) = 0) :
    ∃ (R' : MvPolynomial (Fin 8) K) (κ c : K),
      GoodRule R' ∧ κ ≠ 0 ∧
      let A := pivot7Free R'
      let W := const7Free R' + (C κ * X 5 + C c) * A
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) W = 0 ∧
      aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) W = 0 ∧
      aeval (![X 0, X 1, X 2, X 2, X 4, X 5, C κ * X 2 + C c] : Fin 7 → MvPolynomial (Fin 7) K) W = 0 ∧
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A ≠ 0 ∧
      aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A ≠ 0 ∧
      (aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A *
         aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 6 (const7Free R')) =
       aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R') *
         aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 6 A)) ∧
      (aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A *
         aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 4 (const7Free R')) =
       aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R') *
         aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 4 A)) := by
  have hA_ma := pivot7Free_ma hGood.1
  have hB_ma := const7Free_ma hGood.1
  let κ : K := -b / d; let c : K := -e / d
  have hκ : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hd
  have hγ_at : ∀ i : Fin 7, atVar i (pderiv (1 : Fin 2) c₀₂) = C d := fun i => by simp [atVar, hγ_eq]
  have hδ_at : ∀ i : Fin 7, atVar i (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) =
      -C d * (C κ * X i + C c) := fun i => by
    simp only [atVar, hδ_eq, map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
      Matrix.cons_val_zero, κ, c]
    have h1 : (C d * C (-b / d) : MvPolynomial (Fin 7) K) = -C b := by
      rw [← map_mul, mul_div_cancel₀ _ hd, map_neg]
    have h2 : (C d * C (-e / d) : MvPolynomial (Fin 7) K) = -C e := by
      rw [← map_mul, mul_div_cancel₀ _ hd, map_neg]
    linear_combination X i * h1 + h2
  have hL12_H4_eq : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 4 ≤ 1 →
      evalL12H4 c₀₂ P =
        C d * aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) P := fun P hP4 => by
    have hvec : (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) =
        update (![X 0, X 1, X 1, X 3, 0, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) 4 (C κ * X 1 + C c) := by
      funext j; fin_cases j <;> simp [update]
    dsimp only [evalL12H4]
    rw [hγ_at 1, hδ_at 1, hvec, aeval_update_var_eq_of_deg_le_one hP4 _ (by simp) (C κ * X 1 + C c),
        neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← mul_add, add_comm]
  have hL23_H6_eq : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 6 ≤ 1 →
      evalL23H6 c₀₂ P =
        C d * aeval (![X 0, X 1, X 2, X 2, X 4, X 5, C κ * X 2 + C c] : Fin 7 → MvPolynomial (Fin 7) K) P := fun P hP6 => by
    have hvec : (![X 0, X 1, X 2, X 2, X 4, X 5, C κ * X 2 + C c] : Fin 7 → MvPolynomial (Fin 7) K) =
        update (![X 0, X 1, X 2, X 2, X 4, X 5, 0] : Fin 7 → MvPolynomial (Fin 7) K) 6 (C κ * X 2 + C c) := by
      funext j; fin_cases j <;> simp [update]
    dsimp only [evalL23H6]
    rw [hγ_at 2, hδ_at 2, hvec, aeval_update_var_eq_of_deg_le_one hP6 _ (by simp) (C κ * X 2 + C c),
        neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← mul_add, add_comm]
  refine ⟨R, κ, c, hGood, hκ, ?_, ?_, ?_, hPi1_A_ne, ?_, ?_, ?_⟩
  · rw [map_add, map_mul, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    simp only [Matrix.cons_val]
    rw [hγ_at 5, hδ_at 5] at hPi1_f
    have hmul : C d * (aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R) +
        (C κ * X 5 + C c) * aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R)) = 0 := by
      linear_combination hPi1_f
    exact (mul_eq_zero.mp hmul).resolve_left (C_ne_zero.mpr hd)
  · rw [map_add, map_mul, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    simp only [Matrix.cons_val]
    rw [hL12_H4_eq (const7Free R) (hB_ma 4), hL12_H4_eq (pivot7Free R) (hA_ma 4), hγ_at 5, hδ_at 5] at hL12_H4_f
    have hmul : C (d * d) * (aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R) +
        (C κ * X 5 + C c) * aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R)) = 0 := by
      rw [map_mul]; linear_combination hL12_H4_f
    exact (mul_eq_zero.mp hmul).resolve_left (C_ne_zero.mpr (mul_ne_zero hd hd))
  · rw [map_add, map_mul, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    simp only [Matrix.cons_val]
    rw [hL23_H6_eq (const7Free R) (hB_ma 6), hL23_H6_eq (pivot7Free R) (hA_ma 6), hγ_at 5, hδ_at 5] at hL23_H6_f
    have hmul : C (d * d) * (aeval (![X 0, X 1, X 2, X 2, X 4, X 5, C κ * X 2 + C c] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R) +
        (C κ * X 5 + C c) * aeval (![X 0, X 1, X 2, X 2, X 4, X 5, C κ * X 2 + C c] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R)) = 0 := by
      rw [map_mul]; linear_combination hL23_H6_f
    exact (mul_eq_zero.mp hmul).resolve_left (C_ne_zero.mpr (mul_ne_zero hd hd))
  · intro h0; apply hL12_H4_A_ne; rw [hL12_H4_eq (pivot7Free R) (hA_ma 4), h0, mul_zero]
  · rw [map_sub, map_mul, map_mul] at hbl6; exact sub_eq_zero.mp hbl6
  · rw [map_sub, map_mul, map_mul] at hbl4; exact sub_eq_zero.mp hbl4

private theorem middleEdge_a_ne_zero_W1 [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K} {a b d e t₀ : K}
    (hroot : a * t₀ ^ 2 + (b + d) * t₀ + e = 0)
    (hAt_ne : a * t₀ + d ≠ 0) (hBt_ne : a * t₀ + b ≠ 0)
    (hγ_eq : pderiv (1 : Fin 2) c₀₂ = C a * X 0 + C d)
    (hδ_eq : aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂ = C b * X 0 + C e)
    (hPi1_f : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R) *
        atVar 5 (pderiv 1 c₀₂) =
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    let R' := cubePull R (fun _ ↦ (t₀, (1 : K), (1 : K), (0 : K)))
    let κ : K := -(a * t₀ + d) / (a * t₀ + b)
    let c : K := -a / (a * t₀ + b)
    aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (const7Free R' + (C κ * X 5 + C c) * pivot7Free R') = 0 := by
  intro R' κ c
  refine eq_zero_of_eval_ne_zero (mul_ne_zero nzProd7_ne_zero (C_mul_X_add_C_ne_zero (β := a) hAt_ne 5)) fun u hgu => ?_
  rw [map_mul] at hgu
  have hu : ∀ i : Fin 7, u i ≠ 0 := eval_nzProd7_ne_zero (left_ne_zero_of_mul hgu)
  have hγ5 : MvPolynomial.eval u (C (a * t₀ + d) * X 5 + C a : MvPolynomial (Fin 7) K) ≠ 0 := right_ne_zero_of_mul hgu
  let u1 : Fin 7 → K := ![u 0, u 1, u 1, u 1, u 4, u 5, u 6]
  have hu1 : ∀ i : Fin 7, u1 i ≠ 0 := fun i => by fin_cases i <;> simp [u1, hu]
  obtain ⟨hA'1, hB'1⟩ := cubePull_inv_eval_pivot_const hGood t₀ hu1
  rw [eval_aeval]
  have hu1_eq : (fun i : Fin 7 => MvPolynomial.eval u ((![X 0, X 1, X 1, X 1, X 4, X 5, X 6] :
      Fin 7 → MvPolynomial (Fin 7) K) i)) = u1 := by funext i; fin_cases i <;> simp [u1]
  rw [hu1_eq, map_add, map_mul, map_add, map_mul, eval_C, eval_C, eval_X, hA'1, hB'1]
  change _ * MvPolynomial.eval (fun i => t₀ + (u1 i)⁻¹) (pivot7Free R) + (κ * u 5 + c) * (_ * _) = 0
  set v1 : Fin 7 → K := fun i => t₀ + (u1 i)⁻¹
  have hv1_Pi1 : (fun i : Fin 7 => MvPolynomial.eval v1 ((![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) = v1 := by
    funext i; fin_cases i <;> simp [v1, u1]
  have hPi1_ev := congrArg (MvPolynomial.eval v1) hPi1_f
  rw [map_mul, map_mul, eval_aeval, eval_aeval, hv1_Pi1] at hPi1_ev
  have hγ_v : MvPolynomial.eval v1 (atVar 5 (pderiv (1 : Fin 2) c₀₂)) = a * (t₀ + (u 5)⁻¹) + d := by
    simp [atVar, hγ_eq, v1, u1]
  have hδ_v : MvPolynomial.eval v1 (atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) =
      b * (t₀ + (u 5)⁻¹) + e := by
    rw [hδ_eq]; simp [atVar, v1, u1]
  rw [hγ_v, hδ_v] at hPi1_ev
  have hγ_v_ne : a * (t₀ + (u 5)⁻¹) + d ≠ 0 := by
    have hval : a * (t₀ + (u 5)⁻¹) + d =
        MvPolynomial.eval u (C (a * t₀ + d) * X 5 + C a : MvPolynomial (Fin 7) K) / u 5 := by
      simp only [map_add, map_mul, eval_C, eval_X]; field_simp [hu 5]; ring
    rw [hval]; exact div_ne_zero hγ5 (hu 5)
  have hW_id : (1 + (κ * u 5 + c) * t₀) * (a * (t₀ + (u 5)⁻¹) + d) + (κ * u 5 + c) * (b * (t₀ + (u 5)⁻¹) + e) = 0 := by
    dsimp only [κ, c]; field_simp [hu 5, hBt_ne]; linear_combination -((a * t₀ + d) * u 5 + a) * u 5 * hroot
  have hmul : (a * (t₀ + (u 5)⁻¹) + d) *
      ((∏ i : Fin 7, u1 i) * MvPolynomial.eval v1 (pivot7Free R) +
        (κ * u 5 + c) * ((∏ i : Fin 7, u1 i) *
          (t₀ * MvPolynomial.eval v1 (pivot7Free R) + MvPolynomial.eval v1 (const7Free R)))) = 0 := by
    linear_combination (∏ i : Fin 7, u1 i) * (κ * u 5 + c) * hPi1_ev +
      (∏ i : Fin 7, u1 i) * MvPolynomial.eval v1 (pivot7Free R) * hW_id
  exact (mul_eq_zero.mp hmul).resolve_left hγ_v_ne

private theorem middleEdge_a_ne_zero_W2 [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K} {a b d e t₀ : K}
    (hroot : a * t₀ ^ 2 + (b + d) * t₀ + e = 0)
    (hAt_ne : a * t₀ + d ≠ 0) (hBt_ne : a * t₀ + b ≠ 0)
    (hγ_eq : pderiv (1 : Fin 2) c₀₂ = C a * X 0 + C d)
    (hδ_eq : aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂ = C b * X 0 + C e)
    (hL12_H4_f : evalL12H4 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalL12H4 c₀₂ (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    let R' := cubePull R (fun _ ↦ (t₀, (1 : K), (1 : K), (0 : K)))
    let κ : K := -(a * t₀ + d) / (a * t₀ + b)
    let c : K := -a / (a * t₀ + b)
    aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (const7Free R' + (C κ * X 5 + C c) * pivot7Free R') = 0 := by
  intro R' κ c
  have hκ : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hAt_ne) hBt_ne
  have hA_ma := pivot7Free_ma hGood.1
  have hB_ma := const7Free_ma hGood.1
  refine eq_zero_of_eval_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero nzProd7_ne_zero (C_mul_X_add_C_ne_zero (β := a) hAt_ne 1))
      (C_mul_X_add_C_ne_zero (β := a) hAt_ne 5)) (C_mul_X_add_C_ne_zero (β := c) hκ 1)) fun u hgu => ?_
  simp only [map_mul] at hgu
  have hlin1 : κ * u 1 + c ≠ 0 := by
    have := right_ne_zero_of_mul hgu; simpa using this
  have hγ5 : MvPolynomial.eval u (C (a * t₀ + d) * X 5 + C a : MvPolynomial (Fin 7) K) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hgu)
  have hγ1 : MvPolynomial.eval u (C (a * t₀ + d) * X 1 + C a : MvPolynomial (Fin 7) K) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hgu))
  have hu : ∀ i : Fin 7, u i ≠ 0 := eval_nzProd7_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hgu)))
  let u1 : Fin 7 → K := ![u 0, u 1, u 1, u 3, κ * u 1 + c, u 5, u 6]
  have hu1 : ∀ i : Fin 7, u1 i ≠ 0 := fun i => by fin_cases i <;> simp [u1, hu, hlin1]
  obtain ⟨hA'1, hB'1⟩ := cubePull_inv_eval_pivot_const hGood t₀ hu1
  rw [eval_aeval]
  have hu1_eq : (fun i : Fin 7 => MvPolynomial.eval u ((![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] :
      Fin 7 → MvPolynomial (Fin 7) K) i)) = u1 := by funext i; fin_cases i <;> simp [u1]
  rw [hu1_eq, map_add, map_mul, map_add, map_mul, eval_C, eval_C, eval_X, hA'1, hB'1]
  set v1 : Fin 7 → K := fun i => t₀ + (u1 i)⁻¹
  have hγ1_ne : a * (t₀ + (u 1)⁻¹) + d ≠ 0 := by
    have hval : a * (t₀ + (u 1)⁻¹) + d =
        MvPolynomial.eval u (C (a * t₀ + d) * X 1 + C a : MvPolynomial (Fin 7) K) / u 1 := by
      simp only [map_add, map_mul, eval_C, eval_X]; field_simp [hu 1]; ring
    rw [hval]; exact div_ne_zero hγ1 (hu 1)
  have hγ5_ne : a * (t₀ + (u 5)⁻¹) + d ≠ 0 := by
    have hval : a * (t₀ + (u 5)⁻¹) + d =
        MvPolynomial.eval u (C (a * t₀ + d) * X 5 + C a : MvPolynomial (Fin 7) K) / u 5 := by
      simp only [map_add, map_mul, eval_C, eval_X]; field_simp [hu 5]; ring
    rw [hval]; exact div_ne_zero hγ5 (hu 5)
  have hW_id : ∀ s : K, s ≠ 0 →
      (1 + (κ * s + c) * t₀) * (a * (t₀ + s⁻¹) + d) + (κ * s + c) * (b * (t₀ + s⁻¹) + e) = 0 := fun s hs => by
    dsimp only [κ, c]; field_simp [hs, hBt_ne]; linear_combination -((a * t₀ + d) * s + a) * s * hroot
  have hv1_4 : v1 4 * (a * (t₀ + (u 1)⁻¹) + d) = -(b * (t₀ + (u 1)⁻¹) + e) := by
    have h1 := hW_id (u 1) (hu 1)
    have h2 := congrArg ((κ * u 1 + c)⁻¹ * ·) h1
    rw [mul_zero] at h2
    have hinv : (κ * u 1 + c)⁻¹ * (κ * u 1 + c) = 1 := inv_mul_cancel₀ hlin1
    change (t₀ + (κ * u 1 + c)⁻¹) * _ = _
    linear_combination h2 - (t₀ * (a * (t₀ + (u 1)⁻¹) + d) + (b * (t₀ + (u 1)⁻¹) + e)) * hinv
  have hev_L12H4 : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 4 ≤ 1 →
      MvPolynomial.eval v1 (evalL12H4 c₀₂ P) = (a * (t₀ + (u 1)⁻¹) + d) * MvPolynomial.eval v1 P := by
    intro P hP4
    obtain ⟨hdec4, hA4, hB4⟩ := affine_decomp_var (4 : Fin 7) hP4
    have hv0 : (fun i : Fin 7 => MvPolynomial.eval v1 ((![X 0, X 1, X 1, X 3, 0, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) =
        update v1 4 0 := by funext i; fin_cases i <;> simp [v1, u1, update]
    conv_rhs => rw [hdec4]
    simp only [map_add, map_mul, eval_X]
    rw [eval_eq_of_degreeOf_eq_zero hA4 (f := v1) (g := update v1 4 0) (fun j hj => by simp [update, hj]),
        eval_eq_of_degreeOf_eq_zero hB4 (f := v1) (g := update v1 4 0) (fun j hj => by simp [update, hj])]
    have h0B : MvPolynomial.eval (update v1 4 0) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) P) =
        MvPolynomial.eval (update v1 4 0) P := by
      rw [eval_aeval]; congr 2; funext j; fin_cases j <;> simp [update]
    rw [h0B]
    dsimp only [evalL12H4]
    rw [map_sub, map_mul, map_mul, eval_aeval, eval_aeval, hv0]
    have hγ1_v : MvPolynomial.eval v1 (atVar 1 (pderiv (1 : Fin 2) c₀₂)) = a * (t₀ + (u 1)⁻¹) + d := by simp [atVar, hγ_eq, v1, u1]
    have hδ1_v : MvPolynomial.eval v1 (atVar 1 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) =
        b * (t₀ + (u 1)⁻¹) + e := by rw [hδ_eq]; simp [atVar, v1, u1]
    rw [hγ1_v, hδ1_v]
    linear_combination -(MvPolynomial.eval (update v1 4 0) (pderiv 4 P) * hv1_4)
  have hf_ev := congrArg (MvPolynomial.eval v1) hL12_H4_f
  rw [map_mul, map_mul, hev_L12H4 (const7Free R) (hB_ma 4), hev_L12H4 (pivot7Free R) (hA_ma 4)] at hf_ev
  have hγ5_v : MvPolynomial.eval v1 (atVar 5 (pderiv (1 : Fin 2) c₀₂)) = a * (t₀ + (u 5)⁻¹) + d := by simp [atVar, hγ_eq, v1, u1]
  have hδ5_v : MvPolynomial.eval v1 (atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) =
      b * (t₀ + (u 5)⁻¹) + e := by rw [hδ_eq]; simp [atVar, v1, u1]
  rw [hγ5_v, hδ5_v] at hf_ev
  have hf_v : MvPolynomial.eval v1 (const7Free R) * (a * (t₀ + (u 5)⁻¹) + d) =
      MvPolynomial.eval v1 (pivot7Free R) * (b * (t₀ + (u 5)⁻¹) + e) :=
    mul_left_cancel₀ hγ1_ne (by linear_combination hf_ev)
  change (∏ i : Fin 7, u1 i) * MvPolynomial.eval v1 (pivot7Free R) +
      (κ * u 5 + c) * ((∏ i : Fin 7, u1 i) * (t₀ * MvPolynomial.eval v1 (pivot7Free R) + MvPolynomial.eval v1 (const7Free R))) = 0
  have hmul : (a * (t₀ + (u 5)⁻¹) + d) *
      ((∏ i : Fin 7, u1 i) * MvPolynomial.eval v1 (pivot7Free R) +
        (κ * u 5 + c) * ((∏ i : Fin 7, u1 i) * (t₀ * MvPolynomial.eval v1 (pivot7Free R) + MvPolynomial.eval v1 (const7Free R)))) = 0 := by
    linear_combination (∏ i : Fin 7, u1 i) * (κ * u 5 + c) * hf_v +
      (∏ i : Fin 7, u1 i) * MvPolynomial.eval v1 (pivot7Free R) * hW_id (u 5) (hu 5)
  exact (mul_eq_zero.mp hmul).resolve_left hγ5_ne

private theorem middleEdge_a_ne_zero_W3 [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K} {a b d e t₀ : K}
    (hroot : a * t₀ ^ 2 + (b + d) * t₀ + e = 0)
    (hAt_ne : a * t₀ + d ≠ 0) (hBt_ne : a * t₀ + b ≠ 0)
    (hγ_eq : pderiv (1 : Fin 2) c₀₂ = C a * X 0 + C d)
    (hδ_eq : aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂ = C b * X 0 + C e)
    (hL23_H6_f : evalL23H6 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalL23H6 c₀₂ (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    let R' := cubePull R (fun _ ↦ (t₀, (1 : K), (1 : K), (0 : K)))
    let κ : K := -(a * t₀ + d) / (a * t₀ + b)
    let c : K := -a / (a * t₀ + b)
    aeval (![X 0, X 1, X 2, X 2, X 4, X 5, C κ * X 2 + C c] : Fin 7 → MvPolynomial (Fin 7) K)
      (const7Free R' + (C κ * X 5 + C c) * pivot7Free R') = 0 := by
  intro R' κ c
  have hκ : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hAt_ne) hBt_ne
  have hA_ma := pivot7Free_ma hGood.1
  have hB_ma := const7Free_ma hGood.1
  refine eq_zero_of_eval_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero nzProd7_ne_zero (C_mul_X_add_C_ne_zero (β := a) hAt_ne 2))
      (C_mul_X_add_C_ne_zero (β := a) hAt_ne 5)) (C_mul_X_add_C_ne_zero (β := c) hκ 2)) fun u hgu => ?_
  simp only [map_mul] at hgu
  have hlin2 : κ * u 2 + c ≠ 0 := by
    have := right_ne_zero_of_mul hgu; simpa using this
  have hγ5 : MvPolynomial.eval u (C (a * t₀ + d) * X 5 + C a : MvPolynomial (Fin 7) K) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hgu)
  have hγ2 : MvPolynomial.eval u (C (a * t₀ + d) * X 2 + C a : MvPolynomial (Fin 7) K) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hgu))
  have hu : ∀ i : Fin 7, u i ≠ 0 := eval_nzProd7_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hgu)))
  let u1 : Fin 7 → K := ![u 0, u 1, u 2, u 2, u 4, u 5, κ * u 2 + c]
  have hu1 : ∀ i : Fin 7, u1 i ≠ 0 := fun i => by fin_cases i <;> simp [u1, hu, hlin2]
  obtain ⟨hA'1, hB'1⟩ := cubePull_inv_eval_pivot_const hGood t₀ hu1
  rw [eval_aeval]
  have hu1_eq : (fun i : Fin 7 => MvPolynomial.eval u ((![X 0, X 1, X 2, X 2, X 4, X 5, C κ * X 2 + C c] :
      Fin 7 → MvPolynomial (Fin 7) K) i)) = u1 := by funext i; fin_cases i <;> simp [u1]
  rw [hu1_eq, map_add, map_mul, map_add, map_mul, eval_C, eval_C, eval_X, hA'1, hB'1]
  set v1 : Fin 7 → K := fun i => t₀ + (u1 i)⁻¹
  have hγ2_ne : a * (t₀ + (u 2)⁻¹) + d ≠ 0 := by
    have hval : a * (t₀ + (u 2)⁻¹) + d =
        MvPolynomial.eval u (C (a * t₀ + d) * X 2 + C a : MvPolynomial (Fin 7) K) / u 2 := by
      simp only [map_add, map_mul, eval_C, eval_X]; field_simp [hu 2]; ring
    rw [hval]; exact div_ne_zero hγ2 (hu 2)
  have hγ5_ne : a * (t₀ + (u 5)⁻¹) + d ≠ 0 := by
    have hval : a * (t₀ + (u 5)⁻¹) + d =
        MvPolynomial.eval u (C (a * t₀ + d) * X 5 + C a : MvPolynomial (Fin 7) K) / u 5 := by
      simp only [map_add, map_mul, eval_C, eval_X]; field_simp [hu 5]; ring
    rw [hval]; exact div_ne_zero hγ5 (hu 5)
  have hW_id : ∀ s : K, s ≠ 0 →
      (1 + (κ * s + c) * t₀) * (a * (t₀ + s⁻¹) + d) + (κ * s + c) * (b * (t₀ + s⁻¹) + e) = 0 := fun s hs => by
    dsimp only [κ, c]; field_simp [hs, hBt_ne]; linear_combination -((a * t₀ + d) * s + a) * s * hroot
  have hv1_6 : v1 6 * (a * (t₀ + (u 2)⁻¹) + d) = -(b * (t₀ + (u 2)⁻¹) + e) := by
    have h1 := hW_id (u 2) (hu 2)
    have h2 := congrArg ((κ * u 2 + c)⁻¹ * ·) h1
    rw [mul_zero] at h2
    have hinv : (κ * u 2 + c)⁻¹ * (κ * u 2 + c) = 1 := inv_mul_cancel₀ hlin2
    change (t₀ + (κ * u 2 + c)⁻¹) * _ = _
    linear_combination h2 - (t₀ * (a * (t₀ + (u 2)⁻¹) + d) + (b * (t₀ + (u 2)⁻¹) + e)) * hinv
  have hev_L23H6 : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 6 ≤ 1 →
      MvPolynomial.eval v1 (evalL23H6 c₀₂ P) = (a * (t₀ + (u 2)⁻¹) + d) * MvPolynomial.eval v1 P := by
    intro P hP6
    obtain ⟨hdec6, hA6, hB6⟩ := affine_decomp_var (6 : Fin 7) hP6
    have hv0 : (fun i : Fin 7 => MvPolynomial.eval v1 ((![X 0, X 1, X 2, X 2, X 4, X 5, 0] : Fin 7 → MvPolynomial (Fin 7) K) i)) =
        update v1 6 0 := by funext i; fin_cases i <;> simp [v1, u1, update]
    conv_rhs => rw [hdec6]
    simp only [map_add, map_mul, eval_X]
    rw [eval_eq_of_degreeOf_eq_zero hA6 (f := v1) (g := update v1 6 0) (fun j hj => by simp [update, hj]),
        eval_eq_of_degreeOf_eq_zero hB6 (f := v1) (g := update v1 6 0) (fun j hj => by simp [update, hj])]
    have h0B : MvPolynomial.eval (update v1 6 0) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0) P) =
        MvPolynomial.eval (update v1 6 0) P := by
      rw [eval_aeval]; congr 2; funext j; fin_cases j <;> simp [update]
    rw [h0B]
    dsimp only [evalL23H6]
    rw [map_sub, map_mul, map_mul, eval_aeval, eval_aeval, hv0]
    have hγ2_v : MvPolynomial.eval v1 (atVar 2 (pderiv (1 : Fin 2) c₀₂)) = a * (t₀ + (u 2)⁻¹) + d := by simp [atVar, hγ_eq, v1, u1]
    have hδ2_v : MvPolynomial.eval v1 (atVar 2 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) =
        b * (t₀ + (u 2)⁻¹) + e := by rw [hδ_eq]; simp [atVar, v1, u1]
    rw [hγ2_v, hδ2_v]
    linear_combination -(MvPolynomial.eval (update v1 6 0) (pderiv 6 P) * hv1_6)
  have hf_ev := congrArg (MvPolynomial.eval v1) hL23_H6_f
  rw [map_mul, map_mul, hev_L23H6 (const7Free R) (hB_ma 6), hev_L23H6 (pivot7Free R) (hA_ma 6)] at hf_ev
  have hγ5_v : MvPolynomial.eval v1 (atVar 5 (pderiv (1 : Fin 2) c₀₂)) = a * (t₀ + (u 5)⁻¹) + d := by simp [atVar, hγ_eq, v1, u1]
  have hδ5_v : MvPolynomial.eval v1 (atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) =
      b * (t₀ + (u 5)⁻¹) + e := by rw [hδ_eq]; simp [atVar, v1, u1]
  rw [hγ5_v, hδ5_v] at hf_ev
  have hf_v : MvPolynomial.eval v1 (const7Free R) * (a * (t₀ + (u 5)⁻¹) + d) =
      MvPolynomial.eval v1 (pivot7Free R) * (b * (t₀ + (u 5)⁻¹) + e) :=
    mul_left_cancel₀ hγ2_ne (by linear_combination hf_ev)
  change (∏ i : Fin 7, u1 i) * MvPolynomial.eval v1 (pivot7Free R) +
      (κ * u 5 + c) * ((∏ i : Fin 7, u1 i) * (t₀ * MvPolynomial.eval v1 (pivot7Free R) + MvPolynomial.eval v1 (const7Free R))) = 0
  have hmul : (a * (t₀ + (u 5)⁻¹) + d) *
      ((∏ i : Fin 7, u1 i) * MvPolynomial.eval v1 (pivot7Free R) +
        (κ * u 5 + c) * ((∏ i : Fin 7, u1 i) * (t₀ * MvPolynomial.eval v1 (pivot7Free R) + MvPolynomial.eval v1 (const7Free R)))) = 0 := by
    linear_combination (∏ i : Fin 7, u1 i) * (κ * u 5 + c) * hf_v +
      (∏ i : Fin 7, u1 i) * MvPolynomial.eval v1 (pivot7Free R) * hW_id (u 5) (hu 5)
  exact (mul_eq_zero.mp hmul).resolve_left hγ5_ne

private theorem middleEdge_a_ne_zero_A1 [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K} {a b d e t₀ : K}
    (ha : a ≠ 0) (hroot : a * t₀ ^ 2 + (b + d) * t₀ + e = 0)
    (hBt_ne : a * t₀ + b ≠ 0)
    (hγ_eq : pderiv (1 : Fin 2) c₀₂ = C a * X 0 + C d)
    (hδ_eq : aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂ = C b * X 0 + C e)
    (hPi1_A_ne : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R) ≠ 0)
    (hPi1_f : aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R) *
        atVar 5 (pderiv 1 c₀₂) =
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free (cubePull R (fun _ ↦ (t₀, (1 : K), (1 : K), (0 : K))))) ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro h0
  let Pi1 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 1, X 4, X 5, X 6]
  have hat5_γ : atVar 5 (pderiv (1 : Fin 2) c₀₂) ≠ 0 := by
    have hγ5 : atVar 5 (pderiv (1 : Fin 2) c₀₂) = C a * X 5 + C d := by simp [atVar, hγ_eq]
    rw [hγ5]; exact C_mul_X_add_C_ne_zero ha 5
  let guardP : MvPolynomial (Fin 7) K :=
    aeval Pi1 (pivot7Free R) * (X 0 - C t₀) * (X 1 - C t₀) * (X 4 - C t₀) * (X 5 - C t₀) * (X 6 - C t₀) *
      atVar 5 (pderiv (1 : Fin 2) c₀₂)
  have hguardP : guardP ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hPi1_A_ne (X_sub_C_ne_zero t₀ 0)) (X_sub_C_ne_zero t₀ 1)) (X_sub_C_ne_zero t₀ 4))
      (X_sub_C_ne_zero t₀ 5)) (X_sub_C_ne_zero t₀ 6)) hat5_γ
  have hex : ∃ v : Fin 7 → K, MvPolynomial.eval v guardP ≠ 0 := by
    by_contra hall; push Not at hall; exact hguardP (MvPolynomial.funext fun v => by rw [hall v, map_zero])
  obtain ⟨v, hv⟩ := hex
  simp only [guardP, map_mul, map_sub, eval_X, eval_C] at hv
  have hA_v : MvPolynomial.eval v (aeval Pi1 (pivot7Free R)) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))))
  have hv0 : v 0 - t₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))))
  have hv1 : v 1 - t₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))))
  have hv4 : v 4 - t₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))
  have hv5 : v 5 - t₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))
  have hv6 : v 6 - t₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
  let u : Fin 7 → K := ![(v 0 - t₀)⁻¹, (v 1 - t₀)⁻¹, (v 1 - t₀)⁻¹, (v 1 - t₀)⁻¹, (v 4 - t₀)⁻¹, (v 5 - t₀)⁻¹, (v 6 - t₀)⁻¹]
  have hu : ∀ i : Fin 7, u i ≠ 0 := fun i => by fin_cases i <;> simp [u, hv0, hv1, hv4, hv5, hv6]
  have hA'u : MvPolynomial.eval u (pivot7Free (cubePull R (fun _ ↦ (t₀, (1 : K), (1 : K), (0 : K))))) = 0 := by
    have h1 := congrArg (MvPolynomial.eval u) h0
    rw [map_zero, eval_aeval] at h1
    have heq : (fun i : Fin 7 => MvPolynomial.eval u (Pi1 i)) = u := by funext i; fin_cases i <;> simp [Pi1, u]
    rwa [heq] at h1
  obtain ⟨hA'val, _⟩ := cubePull_inv_eval_pivot_const hGood t₀ hu
  rw [hA'u] at hA'val
  have hv_eq : (fun i : Fin 7 => t₀ + (u i)⁻¹) = (fun i : Fin 7 => MvPolynomial.eval v (Pi1 i)) := by
    funext i; fin_cases i <;> simp [u, Pi1]
  rw [hv_eq, ← eval_aeval, ← eval_aeval] at hA'val
  have hsum0 : t₀ * MvPolynomial.eval v (aeval Pi1 (pivot7Free R)) + MvPolynomial.eval v (aeval Pi1 (const7Free R)) = 0 :=
    (mul_eq_zero.mp hA'val.symm).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ => hu i)
  have hf_v := congrArg (MvPolynomial.eval v) hPi1_f
  rw [map_mul, map_mul] at hf_v
  have hγ_eq_v : MvPolynomial.eval v (atVar 5 (pderiv (1 : Fin 2) c₀₂)) = a * (t₀ + (u 5)⁻¹) + d := by simp [atVar, hγ_eq, u]
  have hδ_eq_v : MvPolynomial.eval v (atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) =
      b * (t₀ + (u 5)⁻¹) + e := by rw [hδ_eq]; simp [atVar, u]
  have hA_id : t₀ * (a * (t₀ + (u 5)⁻¹) + d) + (b * (t₀ + (u 5)⁻¹) + e) = (a * t₀ + b) * (u 5)⁻¹ := by
    field_simp [hu 5]; linear_combination u 5 * hroot
  have hprod0 : MvPolynomial.eval v (aeval Pi1 (pivot7Free R)) * ((a * t₀ + b) * (u 5)⁻¹) = 0 := by
    rw [← hA_id, ← hγ_eq_v, ← hδ_eq_v]
    linear_combination MvPolynomial.eval v (atVar 5 (pderiv (1 : Fin 2) c₀₂)) * hsum0 - hf_v
  exact mul_ne_zero hA_v (mul_ne_zero hBt_ne (inv_ne_zero (hu 5))) hprod0

private theorem middleEdge_a_ne_zero_A2 [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K} {a b d e t₀ : K}
    (ha : a ≠ 0) (hroot : a * t₀ ^ 2 + (b + d) * t₀ + e = 0)
    (hBt_ne : a * t₀ + b ≠ 0)
    (hγ_eq : pderiv (1 : Fin 2) c₀₂ = C a * X 0 + C d)
    (hδ_eq : aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂ = C b * X 0 + C e)
    (hL12_H4_A_ne : evalL12H4 c₀₂ (pivot7Free R) ≠ 0)
    (hL12_H4_f : evalL12H4 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalL12H4 c₀₂ (pivot7Free R) *
        atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    let R' := cubePull R (fun _ ↦ (t₀, (1 : K), (1 : K), (0 : K)))
    let κ : K := -(a * t₀ + d) / (a * t₀ + b)
    let c : K := -a / (a * t₀ + b)
    aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R') ≠ 0 := by
  intro R' κ c h0
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hA_ma := pivot7Free_ma hGood.1
  have hB_ma := const7Free_ma hGood.1
  have hat_γ : ∀ i : Fin 7, atVar i (pderiv (1 : Fin 2) c₀₂) ≠ 0 := fun i => by
    have hγi : atVar i (pderiv (1 : Fin 2) c₀₂) = C a * X i + C d := by simp [atVar, hγ_eq]
    rw [hγi]; exact C_mul_X_add_C_ne_zero ha i
  let guardP : MvPolynomial (Fin 7) K :=
    evalL12H4 c₀₂ (pivot7Free R) * (X 0 - C t₀) * (X 1 - C t₀) * (X 3 - C t₀) * (X 5 - C t₀) * (X 6 - C t₀) *
      atVar 1 (pderiv (1 : Fin 2) c₀₂) * atVar 5 (pderiv (1 : Fin 2) c₀₂)
  have hguardP : guardP ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hL12_H4_A_ne (X_sub_C_ne_zero t₀ 0)) (X_sub_C_ne_zero t₀ 1)) (X_sub_C_ne_zero t₀ 3))
      (X_sub_C_ne_zero t₀ 5)) (X_sub_C_ne_zero t₀ 6)) (hat_γ 1)) (hat_γ 5)
  have hex : ∃ v : Fin 7 → K, MvPolynomial.eval v guardP ≠ 0 := by
    by_contra hall; push Not at hall; exact hguardP (MvPolynomial.funext fun v => by rw [hall v, map_zero])
  obtain ⟨v, hv⟩ := hex
  simp only [guardP, map_mul, map_sub, eval_X, eval_C] at hv
  have hA_v : MvPolynomial.eval v (evalL12H4 c₀₂ (pivot7Free R)) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))))))
  have hv0 : v 0 - t₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))))))
  have hv1 : v 1 - t₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))))
  have hv3 : v 3 - t₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))))
  have hv5 : v 5 - t₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv)))
  have hv6 : v 6 - t₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hv))
  have hγ1_v : MvPolynomial.eval v (atVar 1 (pderiv (1 : Fin 2) c₀₂)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have hlin1 : κ * (v 1 - t₀)⁻¹ + c ≠ 0 := by
    have hid : (a * t₀ + b) * (v 1 - t₀) * (κ * (v 1 - t₀)⁻¹ + c) = -(a * v 1 + d) := by
      have hκm : (a * t₀ + b) * κ = -(a * t₀ + d) := mul_div_cancel₀ _ hBt_ne
      have hcm : (a * t₀ + b) * c = -a := mul_div_cancel₀ _ hBt_ne
      have hvm : (v 1 - t₀) * (v 1 - t₀)⁻¹ = 1 := mul_inv_cancel₀ hv1
      linear_combination ((v 1 - t₀) * (v 1 - t₀)⁻¹) * hκm + (-(a * t₀ + d)) * hvm + (v 1 - t₀) * hcm
    have hγ1_eq : a * v 1 + d = MvPolynomial.eval v (atVar 1 (pderiv (1 : Fin 2) c₀₂)) := by simp [atVar, hγ_eq]
    intro hlin0; rw [hlin0, mul_zero] at hid
    exact hγ1_v (by rw [← hγ1_eq]; linear_combination hid)
  let u : Fin 7 → K := ![(v 0 - t₀)⁻¹, (v 1 - t₀)⁻¹, (v 1 - t₀)⁻¹, (v 3 - t₀)⁻¹, κ * (v 1 - t₀)⁻¹ + c, (v 5 - t₀)⁻¹, (v 6 - t₀)⁻¹]
  have hu : ∀ i : Fin 7, u i ≠ 0 := fun i => by fin_cases i <;> simp [u, hv0, hv1, hv3, hv5, hv6, hlin1]
  have hA'u : MvPolynomial.eval u (pivot7Free R') = 0 := by
    have h1 := congrArg (MvPolynomial.eval u) h0
    rw [map_zero, eval_aeval] at h1
    have heq : (fun i : Fin 7 => MvPolynomial.eval u ((![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] :
        Fin 7 → MvPolynomial (Fin 7) K) i)) = u := by funext i; fin_cases i <;> simp [u]
    rwa [heq] at h1
  obtain ⟨hA'val, _⟩ := cubePull_inv_eval_pivot_const hGood t₀ hu
  rw [hA'u] at hA'val
  set w : Fin 7 → K := fun i => t₀ + (u i)⁻¹
  have hsum0 : t₀ * MvPolynomial.eval w (pivot7Free R) + MvPolynomial.eval w (const7Free R) = 0 :=
    (mul_eq_zero.mp hA'val.symm).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ => hu i)
  have hw_4 : w 4 * (a * v 1 + d) = -(b * v 1 + e) := by
    have hW_id : ∀ s : K, s ≠ 0 →
        (1 + (κ * s + c) * t₀) * (a * (t₀ + s⁻¹) + d) + (κ * s + c) * (b * (t₀ + s⁻¹) + e) = 0 := fun s hs => by
      dsimp only [κ, c]; field_simp [hs, hBt_ne]; linear_combination -((a * t₀ + d) * s + a) * s * hroot
    have hW1 := hW_id (v 1 - t₀)⁻¹ (inv_ne_zero hv1)
    have h2 := congrArg ((κ * (v 1 - t₀)⁻¹ + c)⁻¹ * ·) hW1
    rw [mul_zero] at h2
    have hinv : (κ * (v 1 - t₀)⁻¹ + c)⁻¹ * (κ * (v 1 - t₀)⁻¹ + c) = 1 := inv_mul_cancel₀ hlin1
    have hv1_eq : t₀ + ((v 1 - t₀)⁻¹)⁻¹ = v 1 := by simp
    rw [hv1_eq] at h2
    change (t₀ + (κ * (v 1 - t₀)⁻¹ + c)⁻¹) * _ = _
    linear_combination h2 - (t₀ * (a * v 1 + d) + (b * v 1 + e)) * hinv
  have hev_h4 : ∀ P : MvPolynomial (Fin 7) K, P.degreeOf 4 ≤ 1 →
      MvPolynomial.eval v (evalL12H4 c₀₂ P) = MvPolynomial.eval v (atVar 1 (pderiv (1 : Fin 2) c₀₂)) * MvPolynomial.eval w P := by
    intro P hP4
    obtain ⟨hdec4, hA4, hB4⟩ := affine_decomp_var (4 : Fin 7) hP4
    have hv0_w : (fun i : Fin 7 => MvPolynomial.eval v ((![X 0, X 1, X 1, X 3, 0, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) i)) =
        update w 4 0 := by funext i; fin_cases i <;> simp [w, u, update]
    conv_rhs => rw [hdec4]
    simp only [map_add, map_mul, eval_X]
    rw [eval_eq_of_degreeOf_eq_zero hA4 (f := w) (g := update w 4 0) (fun j hj => by simp [update, hj]),
        eval_eq_of_degreeOf_eq_zero hB4 (f := w) (g := update w 4 0) (fun j hj => by simp [update, hj])]
    have h0B : MvPolynomial.eval (update w 4 0) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) P) =
        MvPolynomial.eval (update w 4 0) P := by
      rw [eval_aeval]; congr 2; funext j; fin_cases j <;> simp [update]
    rw [h0B]
    dsimp only [evalL12H4]
    rw [map_sub, map_mul, map_mul, eval_aeval, eval_aeval, hv0_w]
    have hγ1_eq : MvPolynomial.eval v (atVar 1 (pderiv (1 : Fin 2) c₀₂)) = a * v 1 + d := by simp [atVar, hγ_eq]
    have hδ1_eq : MvPolynomial.eval v (atVar 1 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) =
        b * v 1 + e := by rw [hδ_eq]; simp [atVar]
    rw [hγ1_eq, hδ1_eq]
    linear_combination -(MvPolynomial.eval (update w 4 0) (pderiv 4 P) * hw_4)
  have hf_ev := congrArg (MvPolynomial.eval v) hL12_H4_f
  rw [map_mul, map_mul, hev_h4 (const7Free R) (hB_ma 4), hev_h4 (pivot7Free R) (hA_ma 4)] at hf_ev
  have hf_w : MvPolynomial.eval w (const7Free R) * MvPolynomial.eval v (atVar 5 (pderiv (1 : Fin 2) c₀₂)) =
      MvPolynomial.eval w (pivot7Free R) *
        MvPolynomial.eval v (atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :=
    mul_left_cancel₀ hγ1_v (by linear_combination hf_ev)
  have hγ_eq_v : MvPolynomial.eval v (atVar 5 (pderiv (1 : Fin 2) c₀₂)) = a * (t₀ + (u 5)⁻¹) + d := by simp [atVar, hγ_eq, u]
  have hδ_eq_v : MvPolynomial.eval v (atVar 5 (aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) =
      b * (t₀ + (u 5)⁻¹) + e := by rw [hδ_eq]; simp [atVar, u]
  have hA_id : t₀ * (a * (t₀ + (u 5)⁻¹) + d) + (b * (t₀ + (u 5)⁻¹) + e) = (a * t₀ + b) * (u 5)⁻¹ := by
    field_simp [hu 5]; linear_combination u 5 * hroot
  have hAw_ne : MvPolynomial.eval w (pivot7Free R) ≠ 0 := fun hAw0 => hA_v (by rw [hev_h4 (pivot7Free R) (hA_ma 4), hAw0, mul_zero])
  have hprod0 : MvPolynomial.eval w (pivot7Free R) * ((a * t₀ + b) * (u 5)⁻¹) = 0 := by
    rw [← hA_id, ← hγ_eq_v, ← hδ_eq_v]
    linear_combination MvPolynomial.eval v (atVar 5 (pderiv (1 : Fin 2) c₀₂)) * hsum0 - hf_w
  exact mul_ne_zero hAw_ne (mul_ne_zero hBt_ne (inv_ne_zero (hu 5))) hprod0

private theorem middleEdge_a_ne_zero_bl6 [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) (t₀ : K)
    (hbl6 : aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 6 (const7Free R) - const7Free R * pderiv 6 (pivot7Free R)) = 0) :
    let R' := cubePull R (fun _ ↦ (t₀, (1 : K), (1 : K), (0 : K)))
    aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R') *
      aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 6 (const7Free R')) =
    aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R') *
      aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 6 (pivot7Free R')) := by
  intro R'
  classical
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hGood' : GoodRule R' := goodRule_cubePull_const_of_gdet hGood (by simp [gdet])
  let L12 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 1, X 3, X 4, X 5, X 6]
  apply sub_eq_zero.mp
  refine eq_zero_of_eval_ne_zero nzProd7_ne_zero fun u hnz => ?_
  have hu : ∀ i : Fin 7, u i ≠ 0 := eval_nzProd7_ne_zero hnz
  let u1 : Fin 7 → K := ![u 0, u 1, u 1, u 3, u 4, u 5, u 6]
  have hu1 : ∀ i : Fin 7, u1 i ≠ 0 := fun i => by fin_cases i <;> simp [u1, hu]
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, u 6} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  let u2 : Fin 7 → K := update u1 6 t
  have hu2 : ∀ i : Fin 7, u2 i ≠ 0 := fun i => by
    by_cases hi : i = 6
    · subst hi; simp [u2, ht.1]
    · simp [u2, hi, hu1 i]
  have haff_bl : ∀ (P Q : MvPolynomial (Fin 7) K), P.degreeOf 6 ≤ 1 → Q.degreeOf 6 ≤ 1 →
      (t - u1 6) * (MvPolynomial.eval u1 P * MvPolynomial.eval u1 (pderiv 6 Q) -
        MvPolynomial.eval u1 Q * MvPolynomial.eval u1 (pderiv 6 P)) =
      MvPolynomial.eval u1 P * MvPolynomial.eval u2 Q - MvPolynomial.eval u1 Q * MvPolynomial.eval u2 P := by
    intro P Q hP6 hQ6
    have hlin : ∀ (F : MvPolynomial (Fin 7) K), F.degreeOf 6 ≤ 1 →
        MvPolynomial.eval u2 F = MvPolynomial.eval u1 F + (t - u1 6) * MvPolynomial.eval u1 (pderiv 6 F) := fun F hF6 => by
      obtain ⟨hd, hA, hB⟩ := affine_decomp_var (6 : Fin 7) hF6
      conv_lhs => rw [hd]
      conv_rhs => lhs; rw [hd]
      simp only [map_add, map_mul, eval_X, u2, update_self]
      rw [eval_eq_of_degreeOf_eq_zero hA (f := update u1 6 t) (g := u1) (fun j hj => by simp [update, hj]),
          eval_eq_of_degreeOf_eq_zero hB (f := update u1 6 t) (g := u1) (fun j hj => by simp [update, hj])]
      ring
    rw [hlin P hP6, hlin Q hQ6]; ring
  rw [map_sub, map_mul, map_mul, eval_aeval, eval_aeval, eval_aeval, eval_aeval]
  have hu1_eq : (fun i : Fin 7 => MvPolynomial.eval u (L12 i)) = u1 := by funext i; fin_cases i <;> simp [L12, u1]
  rw [hu1_eq]
  have hdiff_ne : t - u1 6 ≠ 0 := sub_ne_zero.mpr (by simpa [u1] using ht.2)
  refine (mul_eq_zero.mp ?_).resolve_left hdiff_ne
  rw [haff_bl (pivot7Free R') (const7Free R') (pivot7Free_ma hGood'.1 6) (const7Free_ma hGood'.1 6)]
  obtain ⟨hA'1, hB'1⟩ := cubePull_inv_eval_pivot_const hGood t₀ hu1
  obtain ⟨hA'2, hB'2⟩ := cubePull_inv_eval_pivot_const hGood t₀ hu2
  rw [hA'1, hB'1, hA'2, hB'2]
  have hbl_v := affine_blind_two_vals (pivot7Free_ma hGood.1 6) (const7Free_ma hGood.1 6) (σ := L12) rfl hbl6 (X 6) (C (t₀ + t⁻¹))
  have hev_bl := congrArg (MvPolynomial.eval (fun i => t₀ + (u1 i)⁻¹)) hbl_v
  rw [map_mul, map_mul, eval_aeval, eval_aeval, eval_aeval, eval_aeval] at hev_bl
  have hv1_eq : (fun i : Fin 7 => MvPolynomial.eval (fun j => t₀ + (u1 j)⁻¹) (update L12 6 (X 6) i)) =
      (fun i => t₀ + (u1 i)⁻¹) := by funext i; fin_cases i <;> simp [L12, update, u1]
  have hv2_eq : (fun i : Fin 7 => MvPolynomial.eval (fun j => t₀ + (u1 j)⁻¹) (update L12 6 (C (t₀ + t⁻¹)) i)) =
      (fun i => t₀ + (u2 i)⁻¹) := by funext i; fin_cases i <;> simp [L12, update, u2, u1]
  rw [hv1_eq, hv2_eq] at hev_bl
  linear_combination -((∏ i : Fin 7, u1 i) * (∏ i : Fin 7, u2 i) * hev_bl)

private theorem middleEdge_a_ne_zero_bl4 [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R) (t₀ : K)
    (hbl4 : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 4 (const7Free R) - const7Free R * pderiv 4 (pivot7Free R)) = 0) :
    let R' := cubePull R (fun _ ↦ (t₀, (1 : K), (1 : K), (0 : K)))
    aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pivot7Free R') *
      aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 4 (const7Free R')) =
    aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R') *
      aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 4 (pivot7Free R')) := by
  intro R'
  classical
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hGood' : GoodRule R' := goodRule_cubePull_const_of_gdet hGood (by simp [gdet])
  let L23 : Fin 7 → MvPolynomial (Fin 7) K := ![X 0, X 1, X 2, X 2, X 4, X 5, X 6]
  apply sub_eq_zero.mp
  refine eq_zero_of_eval_ne_zero nzProd7_ne_zero fun u hnz => ?_
  have hu : ∀ i : Fin 7, u i ≠ 0 := eval_nzProd7_ne_zero hnz
  let u1 : Fin 7 → K := ![u 0, u 1, u 2, u 2, u 4, u 5, u 6]
  have hu1 : ∀ i : Fin 7, u1 i ≠ 0 := fun i => by fin_cases i <;> simp [u1, hu]
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, u 4} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  let u2 : Fin 7 → K := update u1 4 t
  have hu2 : ∀ i : Fin 7, u2 i ≠ 0 := fun i => by
    by_cases hi : i = 4
    · subst hi; simp [u2, ht.1]
    · simp [u2, hi, hu1 i]
  have haff_bl : ∀ (P Q : MvPolynomial (Fin 7) K), P.degreeOf 4 ≤ 1 → Q.degreeOf 4 ≤ 1 →
      (t - u1 4) * (MvPolynomial.eval u1 P * MvPolynomial.eval u1 (pderiv 4 Q) -
        MvPolynomial.eval u1 Q * MvPolynomial.eval u1 (pderiv 4 P)) =
      MvPolynomial.eval u1 P * MvPolynomial.eval u2 Q - MvPolynomial.eval u1 Q * MvPolynomial.eval u2 P := by
    intro P Q hP4 hQ4
    have hlin : ∀ (F : MvPolynomial (Fin 7) K), F.degreeOf 4 ≤ 1 →
        MvPolynomial.eval u2 F = MvPolynomial.eval u1 F + (t - u1 4) * MvPolynomial.eval u1 (pderiv 4 F) := fun F hF4 => by
      obtain ⟨hd, hA, hB⟩ := affine_decomp_var (4 : Fin 7) hF4
      conv_lhs => rw [hd]
      conv_rhs => lhs; rw [hd]
      simp only [map_add, map_mul, eval_X, u2, update_self]
      rw [eval_eq_of_degreeOf_eq_zero hA (f := update u1 4 t) (g := u1) (fun j hj => by simp [update, hj]),
          eval_eq_of_degreeOf_eq_zero hB (f := update u1 4 t) (g := u1) (fun j hj => by simp [update, hj])]
      ring
    rw [hlin P hP4, hlin Q hQ4]; ring
  rw [map_sub, map_mul, map_mul, eval_aeval, eval_aeval, eval_aeval, eval_aeval]
  have hu1_eq : (fun i : Fin 7 => MvPolynomial.eval u (L23 i)) = u1 := by funext i; fin_cases i <;> simp [L23, u1]
  rw [hu1_eq]
  have hdiff_ne : t - u1 4 ≠ 0 := sub_ne_zero.mpr (by simpa [u1] using ht.2)
  refine (mul_eq_zero.mp ?_).resolve_left hdiff_ne
  rw [haff_bl (pivot7Free R') (const7Free R') (pivot7Free_ma hGood'.1 4) (const7Free_ma hGood'.1 4)]
  obtain ⟨hA'1, hB'1⟩ := cubePull_inv_eval_pivot_const hGood t₀ hu1
  obtain ⟨hA'2, hB'2⟩ := cubePull_inv_eval_pivot_const hGood t₀ hu2
  rw [hA'1, hB'1, hA'2, hB'2]
  have hbl_v := affine_blind_two_vals (pivot7Free_ma hGood.1 4) (const7Free_ma hGood.1 4) (σ := L23) rfl hbl4 (X 4) (C (t₀ + t⁻¹))
  have hev_bl := congrArg (MvPolynomial.eval (fun i => t₀ + (u1 i)⁻¹)) hbl_v
  rw [map_mul, map_mul, eval_aeval, eval_aeval, eval_aeval, eval_aeval] at hev_bl
  have hv1_eq : (fun i : Fin 7 => MvPolynomial.eval (fun j => t₀ + (u1 j)⁻¹) (update L23 4 (X 4) i)) =
      (fun i => t₀ + (u1 i)⁻¹) := by funext i; fin_cases i <;> simp [L23, update, u1]
  have hv2_eq : (fun i : Fin 7 => MvPolynomial.eval (fun j => t₀ + (u1 j)⁻¹) (update L23 4 (C (t₀ + t⁻¹)) i)) =
      (fun i => t₀ + (u2 i)⁻¹) := by funext i; fin_cases i <;> simp [L23, update, u2, u1]
  rw [hv1_eq, hv2_eq] at hev_bl
  linear_combination -((∏ i : Fin 7, u1 i) * (∏ i : Fin 7, u2 i) * hev_bl)

/-- **§10.1 Middle-edge global affine realization (produces ALL 9 hypotheses of Case 5 / `false_of_middle_edge_affine`)**:
Given a `GoodRule R` over `[IsAlgClosed K] [CharZero K]` with nonconstant exit `c₀₂`
(`Irreducible c₀₂`, `1 ≤ c₀₂.degreeOf 0`, `c₀₂.degreeOf 1 = 1`), regular lower-level solve
`f|_Λ = ψ(X₅)`, blindness of `f|_{L₁₂}` to `X₆`, blindness of `f|_{L₂₃}` to `X₄`, and `H3`/`H1`
(`evalM3 A ≠ 0`, `f|_{M₃^φ} = ψ(X₅)`, `evalM1 A ≠ 0`, `f|_{M₁^φ} = ψ(X₄) = ψ(X₅)`):
proves `c₀₂.degreeOf 0 = 1` (`ψ` is Möbius), conjugates via a fixed point to `R' = cubePull R (fun _ ↦ g)`
with affine exit `Y(t) = κ t + c` (`κ ≠ 0`), and establishes every single hypothesis of Case 5 in
`CubeTypeO2ResidualD2MovingAssembly` (and `false_of_middle_edge_affine` in `Edge`). -/
theorem middleEdge_affine_realization [IsAlgClosed K] [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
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
      (pivot7Free R * pderiv 4 (const7Free R) - const7Free R * pderiv 4 (pivot7Free R)) = 0)
    (hA_M3 : evalM3 c₀₂ (pivot7Free R) ≠ 0)
    (hf_M3 : evalM3 c₀₂ (const7Free R) * atVar 5 (pderiv 1 c₀₂) =
      evalM3 c₀₂ (pivot7Free R) * atVar 5 (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂))
    (hA_M1 : evalM1 c₀₂ (pivot7Free R) ≠ 0)
    (hf_M1 : evalM1 c₀₂ (const7Free R) * atVar 4 (pderiv 1 c₀₂) =
      evalM1 c₀₂ (pivot7Free R) * atVar 4 (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂)) :
    ∃ (R' : MvPolynomial (Fin 8) K) (κ c : K),
      GoodRule R' ∧ κ ≠ 0 ∧
      let A := pivot7Free R'
      let W := const7Free R' + (C κ * X 5 + C c) * A
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) W = 0 ∧
      aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) W = 0 ∧
      aeval (![X 0, X 1, X 2, X 2, X 4, X 5, C κ * X 2 + C c] : Fin 7 → MvPolynomial (Fin 7) K) W = 0 ∧
      aeval (![X 0, X 1, X 1, X 1, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A ≠ 0 ∧
      aeval (![X 0, X 1, X 1, X 3, C κ * X 1 + C c, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A ≠ 0 ∧
      (aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A *
         aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 6 (const7Free R')) =
       aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R') *
         aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 6 A)) ∧
      (aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) A *
         aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 4 (const7Free R')) =
       aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (const7Free R') *
         aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K) (pderiv 4 A)) := by
  obtain ⟨hPi1_A_ne, hPi1_f⟩ := middleEdge_pi1_data hGood hA_lev hf_lev hbl6 hbl4
  have hdc0_eq1 : c₀₂.degreeOf 0 = 1 := middleEdge_deg0_eq_one hGood hc₂ hdc0 hdc1 hA_lev hPi1_f
  obtain ⟨hL12_H4_A_ne, hL12_H4_f⟩ := middleEdge_L12H4_data hGood hdc1 hbl6 hA_M3 hf_M3
  have hL23_H6_f := middleEdge_L23H6_data hGood hdc1 hbl4 hA_M1 hf_M1
  obtain ⟨a, b, d, e, hc₂_eq⟩ := bilinear_decomp_fin2 (le_of_eq hdc0_eq1) (le_of_eq hdc1)
  have hdet : a * e - b * d ≠ 0 := bilinear_det_ne_zero' hc₂ hdc0_eq1 hdc1 hc₂_eq
  have hγ_eq : pderiv (1 : Fin 2) c₀₂ = C a * X 0 + C d := by
    rw [hc₂_eq]; simp [Derivation.leibniz, pderiv_X]
  have hδ_eq : aeval (![X 0, (0 : MvPolynomial (Fin 2) K)] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂ = C b * X 0 + C e := by
    rw [hc₂_eq]; simp
  by_cases ha : a = 0
  · have hbd : b * d ≠ 0 := fun h0 => hdet (by rw [ha, zero_mul, h0, sub_self])
    rw [ha, map_zero, zero_mul, zero_add] at hγ_eq
    exact middleEdge_case_a_zero hGood (left_ne_zero_of_mul hbd) (right_ne_zero_of_mul hbd)
      hγ_eq hδ_eq hPi1_A_ne hPi1_f hL12_H4_A_ne hL12_H4_f hL23_H6_f hbl6 hbl4
  · let qpoly : Polynomial K :=
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b + d) * Polynomial.X + Polynomial.C e
    have hdeg_q : qpoly.degree ≠ 0 := by
      have hnd : qpoly.natDegree = 2 := by
        have h1 : (Polynomial.C a * Polynomial.X ^ 2).natDegree = 2 := Polynomial.natDegree_C_mul_X_pow 2 a ha
        have h2 : (Polynomial.C (b + d) * Polynomial.X + Polynomial.C e).natDegree < 2 :=
          lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
            (max_lt (lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp)) (by simp))
        rw [show qpoly = Polynomial.C a * Polynomial.X ^ 2 + (Polynomial.C (b + d) * Polynomial.X + Polynomial.C e) by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hnd; omega), hnd]; decide
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root qpoly hdeg_q
    have hroot : a * t₀ ^ 2 + (b + d) * t₀ + e = 0 := by simpa [qpoly, Polynomial.IsRoot] using ht₀
    have hprod_ne : (a * t₀ + d) * (a * t₀ + b) ≠ 0 := by
      have hid : (a * t₀ + d) * (a * t₀ + b) = a * (a * t₀ ^ 2 + (b + d) * t₀ + e) - (a * e - b * d) := by ring
      rw [hid, hroot, mul_zero, zero_sub]; exact neg_ne_zero.mpr hdet
    have hAt_ne : a * t₀ + d ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hBt_ne : a * t₀ + b ≠ 0 := right_ne_zero_of_mul hprod_ne
    exact ⟨cubePull R (fun _ ↦ (t₀, (1 : K), (1 : K), (0 : K))),
      -(a * t₀ + d) / (a * t₀ + b), -a / (a * t₀ + b),
      goodRule_cubePull_const_of_gdet hGood (by simp [gdet]),
      div_ne_zero (neg_ne_zero.mpr hAt_ne) hBt_ne,
      middleEdge_a_ne_zero_W1 hGood hroot hAt_ne hBt_ne hγ_eq hδ_eq hPi1_f,
      middleEdge_a_ne_zero_W2 hGood hroot hAt_ne hBt_ne hγ_eq hδ_eq hL12_H4_f,
      middleEdge_a_ne_zero_W3 hGood hroot hAt_ne hBt_ne hγ_eq hδ_eq hL23_H6_f,
      middleEdge_a_ne_zero_A1 hGood ha hroot hBt_ne hγ_eq hδ_eq hPi1_A_ne hPi1_f,
      middleEdge_a_ne_zero_A2 hGood ha hroot hBt_ne hγ_eq hδ_eq hL12_H4_A_ne hL12_H4_f,
      middleEdge_a_ne_zero_bl6 hGood t₀ hbl6,
      middleEdge_a_ne_zero_bl4 hGood t₀ hbl4⟩

end MiddleEdgeRealization

end

end IntegrableSystems.CubeType.O2ResidualD2Realization
