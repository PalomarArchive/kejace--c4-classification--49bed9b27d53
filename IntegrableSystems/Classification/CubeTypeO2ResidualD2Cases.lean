module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingSetup
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingMixed
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingPureSimple
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingPureRepeated
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2MovingEdge
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2OuterEdge
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2Realization
public import IntegrableSystems.Classification.CubeTypeO2ResidualD2FirstOrderP45

/-!
# Master Case-Exclusion Bridge for Nonconstant-Exit D2 (`false_of_d2_firstOrder_cases`)

Wires the 6-case output of `d2_moving_firstOrder_table_of_factorization`
(Theorem 9.3 of `docs/conjectures/o2-rds-astra.md`) directly into the
already-verified exclusion theorems:

1. **Case 1 (Right mixed)**: `false_of_mixed_lowerGrad_right`.
2. **Case 2 (Left mixed)**: `false_of_mixed_lowerGrad_left`.
3. **Case 3 (Pure level-2)**:
   - Simple (`¬ c₀₂ ∣ ς_rem`): `d2_moving_pure_firstOrder_data` + `pure_C1_eq_zero_of_simple` +
     `d2_moving_pure_C1_zero_realization` + `false_of_pureLevel2_C1_zero_A1_ne_zero`.
   - Repeated (`c₀₂ ∣ ς_rem`): `exists_affine_d2_repeated` + Möbius transport of the lower
     gradient via `eval_pderiv_cubePull_const_of_eval_eq_zero` + `d2_repeated_affine_levelDatum`
     + Proposition 14.2 split (`A₁ = 0` → `pure_C1_eq_zero_of_A1_zero_repeated` +
     `d2_repeated_A1_C1_zero_realization` + `false_of_pureLevel2_repeated_A1_C1_zero_unconditional`;
     `A₁ ≠ 0` → `pure_leading_cross_of_upperInputSeries` + `pure_lin_proportional_of_cross`,
     then `k = 0` → `d2_moving_pure_C1_zero_realization` + `false_of_pureLevel2_C1_zero_A1_ne_zero`,
     and `k ≠ 0` → `d2_repeated_A1_ne_zero_k_ne_zero_bridge` + `right_diff_quad_eq_zero`).
4. **Case 4 (Middle edge)**: `evalM3PhiCleared`/`evalM1PhiCleared` → `evalM3`/`evalM1` +
   `middleEdge_affine_realization` + `false_of_middle_edge_affine`.
5. **Case 5 (Outer edge `e₄`)**: `outerEdge_e4_mobius_realization` +
   `mobius_of_rational_deg_le_one` + `false_of_goodRule_mobius_outerEdge`.
6. **Case 6 (Outer edge `e₆`)**: `outerEdge_e6_mobius_realization` +
   `mobius_of_rational_deg_le_one` + `false_of_goodRule_mobius_outerEdge`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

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
open IntegrableSystems.CubeType.O2ResidualD2Realization

noncomputable section

variable {K : Type*} [Field K]

/-! ## Section 1: Shared algebraic transport helpers -/

private lemma eval_map_eq_aeval {n : ℕ} {L : Type*} [CommSemiring L] [Algebra K L]
    (v : Fin n → L) (P : MvPolynomial (Fin n) K) :
    MvPolynomial.eval v (MvPolynomial.map (algebraMap K L) P) = aeval v P := by
  rw [aeval_def, eval₂_eq_eval_map]

private lemma coeff_add' {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  (MvPolynomial.lcoeff R m).map_add p q

private lemma degreeOf_eq_zero_iff' {n : ℕ} {R : Type*} [CommSemiring R]
    {i : Fin n} {P : MvPolynomial (Fin n) R} :
    P.degreeOf i = 0 ↔ ∀ m ∈ P.support, m i = 0 := by
  rw [← Nat.le_zero, degreeOf_le_iff]; simp

private lemma rename_aeval' {σ τ υ : Type*} (f : τ → υ) (g : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) :
    rename f (aeval g P) = aeval (fun i => rename f (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a j ha => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, ha]

private lemma update_X_fin2_one_zero :
    update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0 = ![X 0, (0 : MvPolynomial (Fin 2) K)] := by
  funext j; fin_cases j <;> simp [update]

private lemma rename_evalM3PhiCleared (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) :
    rename (![0, 1, 3, 5] : Fin 4 → Fin 7) (evalM3PhiCleared c₀₂ P) = evalM3 c₀₂ P := by
  dsimp only [evalM3PhiCleared, evalM3, atVar]
  rw [map_sub, map_mul, map_mul, rename_aeval', rename_aeval', rename_aeval', rename_aeval',
      aeval_comp_aeval, update_X_fin2_one_zero]
  have h1 : (fun i : Fin 2 => rename (![0, 1, 3, 5] : Fin 4 → Fin 7)
      ((![X 1, (0 : MvPolynomial (Fin 4) K)] : Fin 2 → MvPolynomial (Fin 4) K) i)) =
      ![X 1, 0] := by funext i; fin_cases i <;> simp
  have h2 : (fun i : Fin 7 => rename (![0, 1, 3, 5] : Fin 4 → Fin 7)
      ((![X 0, X 1, X 1, X 2, 0, X 3, X 3] : Fin 7 → MvPolynomial (Fin 4) K) i)) =
      ![X 0, X 1, X 1, X 3, 0, X 5, X 5] := by funext i; fin_cases i <;> simp
  have h3 : (fun i : Fin 7 =>
      aeval (![X 0, X 1, X 1, X 3, 0, X 5, X 5] : Fin 7 → MvPolynomial (Fin 7) K)
        (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0 i)) =
      ![X 0, X 1, X 1, X 3, 0, X 5, X 5] := by funext i; fin_cases i <;> simp [update]
  rw [h1, h2, h3]

private lemma rename_evalM1PhiCleared (c₀₂ : MvPolynomial (Fin 2) K) (P : MvPolynomial (Fin 7) K) :
    rename (![0, 2, 1, 4] : Fin 4 → Fin 7) (evalM1PhiCleared c₀₂ P) = evalM1 c₀₂ P := by
  dsimp only [evalM1PhiCleared, evalM1, atVar]
  rw [map_sub, map_mul, map_mul, rename_aeval', rename_aeval', rename_aeval', rename_aeval',
      aeval_comp_aeval, update_X_fin2_one_zero]
  have h1 : (fun i : Fin 2 => rename (![0, 2, 1, 4] : Fin 4 → Fin 7)
      ((![X 1, (0 : MvPolynomial (Fin 4) K)] : Fin 2 → MvPolynomial (Fin 4) K) i)) =
      ![X 2, 0] := by funext i; fin_cases i <;> simp
  have h2 : (fun i : Fin 7 => rename (![0, 2, 1, 4] : Fin 4 → Fin 7)
      ((![X 0, X 2, X 1, X 1, X 3, X 3, 0] : Fin 7 → MvPolynomial (Fin 4) K) i)) =
      ![X 0, X 1, X 2, X 2, X 4, X 4, 0] := by funext i; fin_cases i <;> simp
  have h3 : (fun i : Fin 7 =>
      aeval (![X 0, X 1, X 2, X 2, X 4, X 4, 0] : Fin 7 → MvPolynomial (Fin 7) K)
        (update (X : Fin 7 → MvPolynomial (Fin 7) K) 6 0 i)) =
      ![X 0, X 1, X 2, X 2, X 4, X 4, 0] := by funext i; fin_cases i <;> simp [update]
  rw [h1, h2, h3]

private lemma M3Phi_to_evalM3 {c₀₂ : MvPolynomial (Fin 2) K} {A B : MvPolynomial (Fin 7) K}
    (hA : evalM3PhiCleared c₀₂ A ≠ 0)
    (hf : aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) (pderiv (1 : Fin 2) c₀₂) *
          evalM3PhiCleared c₀₂ B -
        aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K)
          (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂) *
          evalM3PhiCleared c₀₂ A = 0) :
    evalM3 c₀₂ A ≠ 0 ∧
    evalM3 c₀₂ B * atVar 5 (pderiv 1 c₀₂) =
      evalM3 c₀₂ A * atVar 5 (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) := by
  have hinj : Function.Injective (![0, 1, 3, 5] : Fin 4 → Fin 7) := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢
  refine ⟨fun h0 => hA (rename_injective _ hinj (by rw [rename_evalM3PhiCleared, map_zero, h0])), ?_⟩
  have h1 := congrArg (rename (![0, 1, 3, 5] : Fin 4 → Fin 7)) hf
  rw [map_sub, map_mul, map_mul, map_zero, rename_evalM3PhiCleared, rename_evalM3PhiCleared,
      update_X_fin2_one_zero] at h1
  have hr : ∀ Q : MvPolynomial (Fin 2) K,
      rename (![0, 1, 3, 5] : Fin 4 → Fin 7) (aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) Q) =
        atVar 5 Q := fun Q => by
    rw [rename_aeval', atVar]; congr 2; funext i; fin_cases i <;> simp
  rw [hr, hr] at h1
  have h2 := sub_eq_zero.mp h1
  rw [mul_comm (atVar 5 _), mul_comm (atVar 5 _)] at h2
  exact h2

private lemma M1Phi_to_evalM1 {c₀₂ : MvPolynomial (Fin 2) K} {A B : MvPolynomial (Fin 7) K}
    (hA : evalM1PhiCleared c₀₂ A ≠ 0)
    (hf : aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) (pderiv (1 : Fin 2) c₀₂) *
          evalM1PhiCleared c₀₂ B -
        aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K)
          (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂) *
          evalM1PhiCleared c₀₂ A = 0) :
    evalM1 c₀₂ A ≠ 0 ∧
    evalM1 c₀₂ B * atVar 4 (pderiv 1 c₀₂) =
      evalM1 c₀₂ A * atVar 4 (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) := by
  have hinj : Function.Injective (![0, 2, 1, 4] : Fin 4 → Fin 7) := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢
  refine ⟨fun h0 => hA (rename_injective _ hinj (by rw [rename_evalM1PhiCleared, map_zero, h0])), ?_⟩
  have h1 := congrArg (rename (![0, 2, 1, 4] : Fin 4 → Fin 7)) hf
  rw [map_sub, map_mul, map_mul, map_zero, rename_evalM1PhiCleared, rename_evalM1PhiCleared,
      update_X_fin2_one_zero] at h1
  have hr : ∀ Q : MvPolynomial (Fin 2) K,
      rename (![0, 2, 1, 4] : Fin 4 → Fin 7) (aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) Q) =
        atVar 4 Q := fun Q => by
    rw [rename_aeval', atVar]; congr 2; funext i; fin_cases i <;> simp
  rw [hr, hr] at h1
  have h2 := sub_eq_zero.mp h1
  rw [mul_comm (atVar 4 _), mul_comm (atVar 4 _)] at h2
  exact h2

private lemma poly_map_toUni {L : Type*} [Field L] [Algebra K L] (Q : MvPolynomial (Fin 2) K) :
    Polynomial.map (algebraMap K L)
        (aeval (![Polynomial.X, (0 : Polynomial K)] : Fin 2 → Polynomial K) Q) =
      aeval (![Polynomial.X, (0 : Polynomial L)] : Fin 2 → Polynomial L) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.map_mul, map_mul, hp, aeval_X, aeval_X]
    fin_cases j <;> simp

private lemma c0_y_eq_c02_y {c₀ : MvPolynomial (Fin 3) K} {c₀₂ : MvPolynomial (Fin 2) K}
    (hc_eq : c₀ = rename midToRight c₀₂) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let γ₂ : MvPolynomial (Fin 2) K := pderiv 1 c₀₂
    let δ₂ : MvPolynomial (Fin 2) K := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    aeval (![p, q, 0] : Fin 3 → L) c₀A = aeval (![q, 0] : Fin 2 → L) γ₂ ∧
    aeval (![p, q, 0] : Fin 3 → L) c₀B = aeval (![q, 0] : Fin 2 → L) δ₂ := by
  intro L emb p q c₀A c₀B γ₂ δ₂
  have hmid : Function.Injective midToRight := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [midToRight] at h ⊢
  have hp2 : pderiv (2 : Fin 3) c₀ = rename midToRight (pderiv (1 : Fin 2) c₀₂) := by
    rw [hc_eq]
    have h := pderiv_rename (f := midToRight) hmid (1 : Fin 2) c₀₂
    simpa [midToRight] using h
  constructor
  · change aeval (![p, q, 0] : Fin 3 → L) (pderiv 2 c₀) = _
    rw [hp2, aeval_rename]
    congr 2; funext i; fin_cases i <;> simp [midToRight]
  · change aeval (![p, q, 0] : Fin 3 → L) (aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀) = _
    rw [hc_eq, aeval_comp_aeval, aeval_rename, aeval_comp_aeval]
    congr 2; funext i; fin_cases i <;> simp [midToRight, update]

private lemma lowerLevel_sum_G456_eq_kappa2 [CharZero K] [IsAlgClosed K] {R : MvPolynomial (Fin 8) K}
    {c₀ : MvPolynomial (Fin 3) K} {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
    (ha0 :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      aeval (lowerLevel7 (emb (X 0)) (emb (X 1)) (emb (X 2))) (pivot7Free R) ≠ 0)
    (hsol :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
      let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
      let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
      aeval (lowerLevel7 x p q) (const7Free R) + y * aeval (lowerLevel7 x p q) (pivot7Free R) = 0) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    let y₂ : L := -(aeval (![q, 0] : Fin 2 → L) δ₂) / (aeval (![q, 0] : Fin 2 → L) γ₂)
    y = y₂ ∧
    G 3 + G 4 + G 5 = -(aeval (![q, y₂] : Fin 2 → L) (pderiv 0 c₀₂)) / (aeval (![q, 0] : Fin 2 → L) γ₂) := by
  intro L emb x p q c₀A c₀B y a G γ₂ δ₂ y₂
  obtain ⟨hA_eq, hB_eq⟩ := c0_y_eq_c02_y hc_eq
  have hy_eq : y = y₂ := by dsimp only [y, y₂]; rw [hA_eq, hB_eq]
  refine ⟨hy_eq, ?_⟩
  have hpkg := d2_exit_deriv_package hc₂ hdc0 hdc1
  obtain ⟨_, _, _, _, _, _, _, _, hdy2, _, _, _⟩ := hpkg
  have hd_low : ∀ P : MvPolynomial (Fin 7) K,
      levelDeriv 2 (aeval (lowerLevel7 x p q) P) =
        aeval (lowerLevel7 x p q) (pderiv 4 P) +
        aeval (lowerLevel7 x p q) (pderiv 5 P) +
        aeval (lowerLevel7 x p q) (pderiv 6 P) := fun P => by
    rw [levelDeriv_aeval, Fin.sum_univ_seven]
    have h0 : levelDeriv 2 (lowerLevel7 x p q 0) = 0 := by simpa [lowerLevel7, x, emb] using levelDeriv_X_emb (K := K) 2 0
    have h1 : levelDeriv 2 (lowerLevel7 x p q 1) = 0 := by simpa [lowerLevel7, p, emb] using levelDeriv_X_emb (K := K) 2 1
    have h2 : levelDeriv 2 (lowerLevel7 x p q 2) = 0 := by simpa [lowerLevel7, p, emb] using levelDeriv_X_emb (K := K) 2 1
    have h3 : levelDeriv 2 (lowerLevel7 x p q 3) = 0 := by simpa [lowerLevel7, p, emb] using levelDeriv_X_emb (K := K) 2 1
    have h4 : levelDeriv 2 (lowerLevel7 x p q 4) = 1 := by simpa [lowerLevel7, q, emb] using levelDeriv_X_emb (K := K) 2 2
    have h5 : levelDeriv 2 (lowerLevel7 x p q 5) = 1 := by simpa [lowerLevel7, q, emb] using levelDeriv_X_emb (K := K) 2 2
    have h6 : levelDeriv 2 (lowerLevel7 x p q 6) = 1 := by simpa [lowerLevel7, q, emb] using levelDeriv_X_emb (K := K) 2 2
    rw [h0, h1, h2, h3, h4, h5, h6]; ring
  have hsol' : aeval (lowerLevel7 x p q) (const7Free R) + y₂ * a = 0 := by
    change aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 at hsol
    rwa [← hy_eq]
  have hder := congrArg (levelDeriv 2) hsol'
  rw [levelDeriv_add, levelDeriv_mul, levelDeriv_zero, hd_low, hd_low, hdy2] at hder
  have hG_mul : ∀ k : Fin 6,
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y₂ * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) := fun k => by
    dsimp only [G]; rw [← hy_eq, mul_div_cancel₀ _ ha0, neg_neg]
  have h3 : aeval (lowerLevel7 x p q) (pderiv 4 (const7Free R)) +
      y₂ * aeval (lowerLevel7 x p q) (pderiv 4 (pivot7Free R)) = -(a * G 3) := hG_mul 3
  have h4 : aeval (lowerLevel7 x p q) (pderiv 5 (const7Free R)) +
      y₂ * aeval (lowerLevel7 x p q) (pderiv 5 (pivot7Free R)) = -(a * G 4) := hG_mul 4
  have h5 : aeval (lowerLevel7 x p q) (pderiv 6 (const7Free R)) +
      y₂ * aeval (lowerLevel7 x p q) (pderiv 6 (pivot7Free R)) = -(a * G 5) := hG_mul 5
  have hmul : a * (-(aeval (![q, y₂] : Fin 2 → L) (pderiv 0 c₀₂)) / (aeval (![q, 0] : Fin 2 → L) γ₂) -
      (G 3 + G 4 + G 5)) = 0 := by
    dsimp only [a, x, p, q, y₂, γ₂, δ₂] at hder h3 h4 h5 ⊢
    linear_combination hder - h3 - h4 - h5
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha0)).symm

private lemma lowerLevel_poly_eq [CharZero K] [IsAlgClosed K] {R : MvPolynomial (Fin 8) K}
    {c₀ : MvPolynomial (Fin 3) K} {c₀₂ : MvPolynomial (Fin 2) K}
    (hc₂ : Irreducible c₀₂) (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1)
    (ha0 :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      aeval (lowerLevel7 (emb (X 0)) (emb (X 1)) (emb (X 2))) (pivot7Free R) ≠ 0)
    (hsol :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
      let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
      let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
      aeval (lowerLevel7 x p q) (const7Free R) + y * aeval (lowerLevel7 x p q) (pivot7Free R) = 0) :
    aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) (pivot7Free R) ≠ 0 ∧
    aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) (const7Free R) *
      aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) (pderiv 1 c₀₂) =
    aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) (pivot7Free R) *
      aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K)
        (aeval (![X 0, 0] : Fin 2 → MvPolynomial (Fin 2) K) c₀₂) := by
  let L := LevelField K
  let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  have hemb_low : ∀ P : MvPolynomial (Fin 7) K,
      emb (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) P) =
        aeval (lowerLevel7 x p q) P := fun P => by
    rw [← aeval_levelField_X, aeval_comp_aeval]
    congr 2; funext i; fin_cases i <;> (dsimp [lowerLevel7, x, p, q, emb]; rw [aeval_X])
  have hemb_q : ∀ Q : MvPolynomial (Fin 2) K,
      emb (aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) Q) = aeval (![q, 0] : Fin 2 → L) Q := fun Q => by
    rw [← aeval_levelField_X, aeval_comp_aeval]
    congr 2; funext i; fin_cases i
    · dsimp [q, emb]; rw [aeval_X]
    · simp
  constructor
  · intro h0; apply ha0; rw [← hemb_low, h0, map_zero]
  · apply IsFractionRing.injective (MvPolynomial (Fin 3) K) L
    rw [map_mul, map_mul, hemb_low, hemb_low, hemb_q, hemb_q]
    obtain ⟨hA_eq, hB_eq⟩ := c0_y_eq_c02_y hc_eq
    obtain ⟨hγ_ne, _, _, _, _, _, _, _, _, _, _, _⟩ := d2_exit_deriv_package hc₂ hdc0 hdc1
    dsimp only at hsol hγ_ne
    rw [hA_eq, hB_eq, update_X_fin2_one_zero] at hsol
    have hmul := congrArg (aeval (![q, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂) * ·) hsol
    rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hγ_ne, neg_mul] at hmul
    linear_combination hmul

private lemma irreducible_affine_fin2 {κ c : K} (hκ : κ ≠ 0) :
    Irreducible (X 1 - C κ * X 0 - C c : MvPolynomial (Fin 2) K) := by
  set f : MvPolynomial (Fin 2) K := X 1 - C κ * X 0 - C c
  have hf_deg : f.totalDegree = 1 := by
    apply le_antisymm
    · refine le_trans (totalDegree_sub _ _) (max_le ?_ (by simp))
      refine le_trans (totalDegree_sub _ _) (max_le (by simp) ?_)
      exact le_trans (totalDegree_mul _ _) (by simp)
    · have hc1 : f.coeff (Finsupp.single (1 : Fin 2) 1) = 1 := by
        simp only [f, coeff_sub, coeff_C_mul, coeff_X, coeff_C]
        have h10 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
          intro h; have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h; simp at this
        have h1z : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
          intro h; have := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h; simp at this
        simp [h10, h1z]
      have hmem : Finsupp.single (1 : Fin 2) 1 ∈ f.support := mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero)
      have hle := le_totalDegree hmem
      simpa using hle
  have hf_ne : f ≠ 0 := fun h0 => by rw [h0, totalDegree_zero] at hf_deg; omega
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨u, hu'⟩ := hu
    have hd := totalDegree_mul_of_isDomain hf_ne (Units.ne_zero u⁻¹)
    rw [← hu', Units.mul_inv, totalDegree_one, hu', hf_deg] at hd; omega
  · have ha : a ≠ 0 := fun h0 => hf_ne (by rw [hab, h0, zero_mul])
    have hb : b ≠ 0 := fun h0 => hf_ne (by rw [hab, h0, mul_zero])
    have hd := totalDegree_mul_of_isDomain ha hb
    rw [← hab, hf_deg] at hd
    have hunit : ∀ P : MvPolynomial (Fin 2) K, P ≠ 0 → P.totalDegree = 0 → IsUnit P := fun P hP0 hPd => by
      rw [totalDegree_eq_zero_iff_eq_C.mp hPd]
      exact (isUnit_iff_ne_zero.mpr fun hc => hP0 (by rw [totalDegree_eq_zero_iff_eq_C.mp hPd, hc, map_zero])).map C
    by_cases had : a.totalDegree = 0
    · exact Or.inl (hunit a ha had)
    · exact Or.inr (hunit b hb (by omega))

/-! ## Section 2: Möbius transport of lower gradient over `LevelField K` -/

private lemma map_cubePull_const {L : Type*} [Field L] [Algebra K L]
    (R : MvPolynomial (Fin 8) K) (g : K × K × K × K) :
    let e := algebraMap K L
    let gL : L × L × L × L := (e g.1, e g.2.1, e g.2.2.1, e g.2.2.2)
    MvPolynomial.map e (cubePull R (fun _ ↦ g)) =
      cubePull (MvPolynomial.map e R) (fun _ ↦ gL) := by
  intro e gL
  simp only [cubePull, gL, map_sum, map_mul, map_prod, map_add, map_C, map_X, coeff_map]

private lemma polyMA_map {L : Type*} [Field L] [Algebra K L]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) :
    PolyMA (MvPolynomial.map (algebraMap K L) R) := fun i => by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_map] at hm
  have hne : R.coeff m ≠ 0 := fun h0 => hm (by rw [h0, map_zero])
  exact le_trans (le_degreeOf_of_mem_support i (mem_support_iff.mpr hne)) (hR i)

private lemma mobius_denom_ne_zero_of_not_const {g : K × K × K × K} (hg : gdet g ≠ 0)
    {P : MvPolynomial (Fin 3) K} (hnc : ∀ c : K, P ≠ C c) :
    let L := LevelField K
    let e := algebraMap K L
    e g.2.2.1 * algebraMap (MvPolynomial (Fin 3) K) L P + e g.2.2.2 ≠ 0 := by
  intro L e h0
  by_cases hc : g.2.2.1 = 0
  · have hd : g.2.2.2 ≠ 0 := fun h => hg (by simp [gdet, hc, h])
    rw [hc, map_zero, zero_mul, zero_add] at h0
    exact hd (e.injective (h0.trans (map_zero e).symm))
  · have hP : algebraMap (MvPolynomial (Fin 3) K) L P =
        algebraMap (MvPolynomial (Fin 3) K) L (C (-g.2.2.2 / g.2.2.1)) := by
      have h1 : e g.2.2.1 * (algebraMap (MvPolynomial (Fin 3) K) L P - e (-g.2.2.2 / g.2.2.1)) = 0 := by
        rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hc, map_neg, sub_neg_eq_add]; exact h0
      have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by intro h; exact hc (e.injective (h.trans (map_zero e).symm))))
      exact h2
    exact hnc (-g.2.2.2 / g.2.2.1) (IsFractionRing.injective (MvPolynomial (Fin 3) K) L hP)

private theorem mobius_levelField_emb [CharZero K] (g : K × K × K × K) (hg : gdet g ≠ 0) :
    let L := LevelField K
    let e := algebraMap K L
    let mob : L → L := fun t => (e g.1 * t + e g.2.1) / (e g.2.2.1 * t + e g.2.2.2)
    ∃ Φ : L →+* L,
      (∀ c : K, Φ (e c) = e c) ∧
      Φ (algebraMap (MvPolynomial (Fin 3) K) L (X 0)) = mob (algebraMap (MvPolynomial (Fin 3) K) L (X 0)) ∧
      Φ (algebraMap (MvPolynomial (Fin 3) K) L (X 1)) = mob (algebraMap (MvPolynomial (Fin 3) K) L (X 1)) ∧
      Φ (algebraMap (MvPolynomial (Fin 3) K) L (X 2)) = mob (algebraMap (MvPolynomial (Fin 3) K) L (X 2)) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  let L := LevelField K
  let e := algebraMap K L
  let emb := algebraMap (MvPolynomial (Fin 3) K) L
  let mob : L → L := fun t => (e g.1 * t + e g.2.1) / (e g.2.2.1 * t + e g.2.2.2)
  let σ : Fin 3 → L := fun i => mob (emb (X i))
  let φ : MvPolynomial (Fin 3) K →+* L := (aeval σ).toRingHom
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    -- Clear denominators `(g.2.2.1 * X i + g.2.2.2)^d` and evaluate at generic points in `K^3`!
    let d := P.totalDegree
    let den (i : Fin 3) : MvPolynomial (Fin 3) K := C g.2.2.1 * X i + C g.2.2.2
    let num (i : Fin 3) : MvPolynomial (Fin 3) K := C g.1 * X i + C g.2.1
    let Q : MvPolynomial (Fin 3) K :=
      ∑ m ∈ P.support, C (P.coeff m) *
        ∏ i : Fin 3, (num i ^ m i * den i ^ (d - m i))
    have hden_ne : ∀ i : Fin 3, emb (den i) ≠ 0 := fun i => by
      have hnc : ∀ c : K, X i ≠ (C c : MvPolynomial (Fin 3) K) := fun c h => by
        have := congrArg (degreeOf i) h; simp at this
      have h := mobius_denom_ne_zero_of_not_const hg hnc
      dsimp only [den]
      rw [map_add, map_mul]
      exact h
    have hQ_emb : emb Q = (∏ i : Fin 3, emb (den i) ^ d) * φ P := by
      dsimp only [Q, φ]
      rw [map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [map_mul, aeval_monomial, map_prod]
      have hle : ∀ i : Fin 3, m i ≤ d := fun i => by
        have h1 : m i ≤ m.sum (fun _ k => k) := by
          rw [Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact le_trans h1 (le_totalDegree hm)
      have hprod : (∏ i : Fin 3, emb (den i) ^ d) *
          (Finsupp.prod m fun i k => (mob (emb (X i))) ^ k) =
          ∏ i : Fin 3, emb (num i ^ m i * den i ^ (d - m i)) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hmob : mob (emb (X i)) = emb (num i) / emb (den i) := by
          dsimp only [mob, num, den]; rw [map_add, map_mul, map_add, map_mul]; rfl
        rw [hmob, div_pow, map_mul, map_pow, map_pow, ← mul_div_assoc, mul_comm (emb (den i) ^ d),
            mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ _ (hden_ne i) (hle i), mul_comm]
      have hC : emb (C (P.coeff m)) = algebraMap K L (P.coeff m) := rfl
      rw [hC]; linear_combination (algebraMap K L (P.coeff m)) * (-hprod)
    have hQ0 : Q = 0 := IsFractionRing.injective (MvPolynomial (Fin 3) K) L
      (by rw [hQ_emb, hP, mul_zero, map_zero])
    -- Now show `P = 0` by evaluating `P` on all `v ∈ K^3` with `g.2.2.1 * v i - g.1 ≠ 0`!
    let guard : MvPolynomial (Fin 3) K :=
      (C g.2.2.1 * X 0 - C g.1) * (C g.2.2.1 * X 1 - C g.1) * (C g.2.2.1 * X 2 - C g.1)
    have hlin_ne : ∀ i : Fin 3, (C g.2.2.1 * X i - C g.1 : MvPolynomial (Fin 3) K) ≠ 0 := fun i h => by
      have hc0 := congrArg (fun F : MvPolynomial (Fin 3) K => F.coeff 0) h
      have hc1 := congrArg (fun F : MvPolynomial (Fin 3) K => F.coeff (Finsupp.single i 1)) h
      simp only [coeff_sub, coeff_C_mul, coeff_X, coeff_C] at hc0 hc1
      have hne : Finsupp.single i 1 ≠ (0 : Fin 3 →₀ ℕ) := fun h' => by
        have := congrArg (fun f : Fin 3 →₀ ℕ => f i) h'; simp at this
      simp [hne, hne.symm] at hc0 hc1
      exact hg (by simp [gdet, hc0, hc1])
    have hguard_ne : guard ≠ 0 := mul_ne_zero (mul_ne_zero (hlin_ne 0) (hlin_ne 1)) (hlin_ne 2)
    have hPQ0 : P * guard = 0 := MvPolynomial.funext fun v => by
      rw [map_mul, map_zero]
      by_cases hgv : MvPolynomial.eval v guard = 0
      · rw [hgv, mul_zero]
      · simp only [guard, map_mul, map_sub, eval_C, eval_X] at hgv
        have hv : ∀ i : Fin 3, g.2.2.1 * v i - g.1 ≠ 0 := fun i => by
          fin_cases i
          · exact left_ne_zero_of_mul (left_ne_zero_of_mul hgv)
          · exact right_ne_zero_of_mul (left_ne_zero_of_mul hgv)
          · exact right_ne_zero_of_mul hgv
        let u : Fin 3 → K := fun i => (g.2.1 - g.2.2.2 * v i) / (g.2.2.1 * v i - g.1)
        have hden_u : ∀ i : Fin 3, g.2.2.1 * u i + g.2.2.2 ≠ 0 := fun i => by
          have hid : g.2.2.1 * u i + g.2.2.2 = -gdet g / (g.2.2.1 * v i - g.1) := by
            dsimp only [u, gdet]; field_simp [hv i]; ring
          rw [hid]; exact div_ne_zero (neg_ne_zero.mpr hg) (hv i)
        have hmob_u : ∀ i : Fin 3, (g.1 * u i + g.2.1) / (g.2.2.1 * u i + g.2.2.2) = v i := fun i => by
          have h1 : g.2.2.1 * u i + g.2.2.2 = -gdet g / (g.2.2.1 * v i - g.1) := by
            dsimp only [u, gdet]; field_simp [hv i]; ring
          have h2 : g.1 * u i + g.2.1 = -(gdet g * v i) / (g.2.2.1 * v i - g.1) := by
            dsimp only [u, gdet]
            rw [mul_div_assoc', eq_div_iff (hv i), add_mul, div_mul_cancel₀ _ (hv i)]
            ring
          rw [h2, h1, div_div_div_cancel_right₀ (hv i), neg_div_neg_eq, mul_div_cancel_left₀ _ hg]
        have hQu := congrArg (MvPolynomial.eval u) hQ0
        rw [map_zero] at hQu
        have hQv : MvPolynomial.eval u Q = (∏ i : Fin 3, (g.2.2.1 * u i + g.2.2.2) ^ d) * MvPolynomial.eval v P := by
          dsimp only [Q]
          rw [map_sum]
          conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [map_mul, eval_C, eval_monomial, map_prod]
          have hle : ∀ i : Fin 3, m i ≤ d := fun i => by
            have h1 : m i ≤ m.sum (fun _ k => k) := by
              rw [Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)]
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            exact le_trans h1 (le_totalDegree hm)
          have hpr : (∏ i : Fin 3, (g.2.2.1 * u i + g.2.2.2) ^ d) * (Finsupp.prod m fun i k => v i ^ k) =
              ∏ i : Fin 3, MvPolynomial.eval u (num i ^ m i * den i ^ (d - m i)) := by
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← hmob_u i, div_pow, map_mul, map_pow, map_pow, ← mul_div_assoc,
                mul_comm ((g.2.2.1 * u i + g.2.2.2) ^ d), mul_div_assoc, div_eq_mul_inv,
                ← pow_sub₀ _ (hden_u i) (hle i)]
            simp [num, den]
          linear_combination P.coeff m * (-hpr)
        rw [hQv] at hQu
        have hPv : MvPolynomial.eval v P = 0 :=
          (mul_eq_zero.mp hQu).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero d (hden_u i))
        rw [hPv, zero_mul]
    exact (mul_eq_zero.mp hPQ0).resolve_right hguard_ne
  let Φ : L →+* L := IsFractionRing.lift hφ_inj
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro c
    have h1 : Φ (emb (C c)) = φ (C c) := IsFractionRing.lift_algebraMap hφ_inj (C c)
    change Φ (emb (C c)) = e c
    rw [h1]; simp [φ, e]
  · have h1 : Φ (emb (X 0)) = φ (X 0) := IsFractionRing.lift_algebraMap hφ_inj (X 0)
    simpa [φ, σ] using h1
  · have h1 : Φ (emb (X 1)) = φ (X 1) := IsFractionRing.lift_algebraMap hφ_inj (X 1)
    simpa [φ, σ] using h1
  · have h1 : Φ (emb (X 2)) = φ (X 2) := IsFractionRing.lift_algebraMap hφ_inj (X 2)
    simpa [φ, σ] using h1

private theorem cubePull_const_grad_zero_iff [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    {y y' : LevelField K} {κ c : K} (hκ : κ ≠ 0)
    (hy' : y' = algebraMap K (LevelField K) κ * algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 2) +
      algebraMap K (LevelField K) c)
    (ha0 :
      let L := LevelField K; let emb := algebraMap (MvPolynomial (Fin 3) K) L
      aeval (lowerLevel7 (emb (X 0)) (emb (X 1)) (emb (X 2))) (pivot7Free R) ≠ 0)
    (hsol :
      let L := LevelField K; let emb := algebraMap (MvPolynomial (Fin 3) K) L
      aeval (lowerLevel7 (emb (X 0)) (emb (X 1)) (emb (X 2))) (const7Free R) +
        y * aeval (lowerLevel7 (emb (X 0)) (emb (X 1)) (emb (X 2))) (pivot7Free R) = 0)
    (ha0' :
      let L := LevelField K; let emb := algebraMap (MvPolynomial (Fin 3) K) L
      aeval (lowerLevel7 (emb (X 0)) (emb (X 1)) (emb (X 2))) (pivot7Free (cubePull R (fun _ ↦ g))) ≠ 0)
    (hsol' :
      let L := LevelField K; let emb := algebraMap (MvPolynomial (Fin 3) K) L
      aeval (lowerLevel7 (emb (X 0)) (emb (X 1)) (emb (X 2))) (const7Free (cubePull R (fun _ ↦ g))) +
        y' * aeval (lowerLevel7 (emb (X 0)) (emb (X 1)) (emb (X 2))) (pivot7Free (cubePull R (fun _ ↦ g))) = 0)
    (hR' : PolyMA (cubePull R (fun _ ↦ g))) :
    let L := LevelField K; let emb := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let R' := cubePull R (fun _ ↦ g)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) /
        aeval (lowerLevel7 x p q) (pivot7Free R)
    let G' : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R')) +
        y' * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R'))) /
        aeval (lowerLevel7 x p q) (pivot7Free R')
    ∀ k : Fin 6, G' k = 0 ↔ G k = 0 := by
  intro L emb x p q R' G G' k
  let e := algebraMap K L
  let gL : L × L × L × L := (e g.1, e g.2.1, e g.2.2.1, e g.2.2.2)
  have hgL : gdet gL ≠ 0 := by
    have h : gdet gL = e (gdet g) := by simp [gdet, gL]
    rw [h]; exact fun h0 => hg (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨Φ, hΦc, hΦ0, hΦ1, hΦ2⟩ := mobius_levelField_emb g hg
  let mob : L → L := fun t => (e g.1 * t + e g.2.1) / (e g.2.2.1 * t + e g.2.2.2)
  let u : Fin 8 → L := Fin.snoc (α := fun _ => L) (lowerLevel7 x p q) y'
  have hnc_X : ∀ i : Fin 3, ∀ d : K, (X i : MvPolynomial (Fin 3) K) ≠ C d := fun i d h => by
    have := congrArg (degreeOf i) h; simp at this
  have hnc_y' : ∀ d : K, (C κ * X 2 + C c : MvPolynomial (Fin 3) K) ≠ C d := fun d h => by
    have := congrArg (degreeOf (2 : Fin 3)) h
    have hd2 : (C κ * X 2 + C c : MvPolynomial (Fin 3) K).degreeOf 2 = 1 := by
      have hc : (C κ * X 2 + C c : MvPolynomial (Fin 3) K).coeff (Finsupp.single 2 1) = κ := by
        rw [coeff_add', coeff_C_mul, coeff_X, coeff_C]
        have hne : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h0 => by
          have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h0; simp at this
        simp [hne]
      apply le_antisymm
      · refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by simp))
        exact le_trans (degreeOf_mul_le _ _ _) (by simp)
      · have hmem : Finsupp.single (2 : Fin 3) 1 ∈ (C κ * X 2 + C c : MvPolynomial (Fin 3) K).support :=
          mem_support_iff.mpr (by rw [hc]; exact hκ)
        simpa using le_degreeOf_of_mem_support 2 hmem
    rw [hd2, degreeOf_C] at this; omega
  have hu : ∀ i : Fin 8, gL.2.2.1 * u i + gL.2.2.2 ≠ 0 := fun i => by
    fin_cases i
    · simpa [u, Fin.snoc, lowerLevel7, x, emb, gL, e] using mobius_denom_ne_zero_of_not_const hg (hnc_X 0)
    · simpa [u, Fin.snoc, lowerLevel7, p, emb, gL, e] using mobius_denom_ne_zero_of_not_const hg (hnc_X 1)
    · simpa [u, Fin.snoc, lowerLevel7, p, emb, gL, e] using mobius_denom_ne_zero_of_not_const hg (hnc_X 1)
    · simpa [u, Fin.snoc, lowerLevel7, p, emb, gL, e] using mobius_denom_ne_zero_of_not_const hg (hnc_X 1)
    · simpa [u, Fin.snoc, lowerLevel7, q, emb, gL, e] using mobius_denom_ne_zero_of_not_const hg (hnc_X 2)
    · simpa [u, Fin.snoc, lowerLevel7, q, emb, gL, e] using mobius_denom_ne_zero_of_not_const hg (hnc_X 2)
    · simpa [u, Fin.snoc, lowerLevel7, q, emb, gL, e] using mobius_denom_ne_zero_of_not_const hg (hnc_X 2)
    · have h1 := mobius_denom_ne_zero_of_not_const hg hnc_y'
      dsimp only at h1
      have hy'eq : algebraMap (MvPolynomial (Fin 3) K) L (C κ * X 2 + C c) = y' := by
        rw [hy', map_add, map_mul]; rfl
      rw [hy'eq] at h1
      simpa [u, Fin.snoc, gL, e] using h1
  have hzero' : MvPolynomial.eval u (MvPolynomial.map e R') = 0 := by
    rw [eval_map_eq_aeval]
    conv_lhs => rw [show R' = cubePull R (fun _ ↦ g) from rfl, eq_X7_mul_pivot7Free_add_const7Free hR']
    rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename]
    have h7 : u 7 = y' := by simp [u, Fin.snoc]
    have hc : u ∘ Fin.castSucc = lowerLevel7 x p q := by
      funext j; simp [u, Fin.snoc_castSucc]
    rw [h7, hc, add_comm]; exact hsol'
  have hR_map_zero := eval_cubePull_const (polyMA_map (L := L) hR) gL u hu
  rw [← map_cubePull_const, hzero'] at hR_map_zero
  have hprod_ne : (∏ i : Fin 8, (gL.2.2.1 * u i + gL.2.2.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hv_zero : MvPolynomial.eval (fun i => mob (u i)) (MvPolynomial.map e R) = 0 :=
    (mul_eq_zero.mp hR_map_zero.symm).resolve_left hprod_ne
  -- Show `Φ (aeval (lowerLevel7 x p q) P) = aeval (lowerLevel7 (mob x) (mob p) (mob q)) P`!
  have hΦ_aeval : ∀ P : MvPolynomial (Fin 7) K,
      Φ (aeval (lowerLevel7 x p q) P) = aeval (lowerLevel7 (mob x) (mob p) (mob q)) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C r => rw [aeval_C, aeval_C, hΦc]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, ha]
      congr 1; fin_cases j
      · exact hΦ0
      · exact hΦ1
      · exact hΦ1
      · exact hΦ1
      · exact hΦ2
      · exact hΦ2
      · exact hΦ2
  -- Deduce `mob y' = Φ y`!
  have hmob_y' : mob y' = Φ y := by
    rw [eval_map_eq_aeval] at hv_zero
    conv_lhs at hv_zero => rw [eq_X7_mul_pivot7Free_add_const7Free hR]
    rw [map_add, map_mul, aeval_X, aeval_rename, aeval_rename] at hv_zero
    have h7 : mob (u 7) = mob y' := by simp [u, Fin.snoc]
    have hc : (fun i => mob (u i)) ∘ Fin.castSucc = lowerLevel7 (mob x) (mob p) (mob q) := by
      funext j; fin_cases j <;> simp [u, lowerLevel7]
    rw [h7, hc] at hv_zero
    have hΦ_sol := congrArg Φ hsol
    rw [map_add, map_mul, map_zero, hΦ_aeval, hΦ_aeval] at hΦ_sol
    have hΦ_a0 : aeval (lowerLevel7 (mob x) (mob p) (mob q)) (pivot7Free R) ≠ 0 := by
      rw [← hΦ_aeval]; exact fun h0 => ha0 (Φ.injective (h0.trans (map_zero Φ).symm))
    have hdiff : (mob y' - Φ y) * aeval (lowerLevel7 (mob x) (mob p) (mob q)) (pivot7Free R) = 0 := by
      linear_combination hv_zero - hΦ_sol
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hΦ_a0)
  -- Now apply `eval_pderiv_cubePull_const_of_eval_eq_zero` to `k.succ.castSucc`!
  have hpd := eval_pderiv_cubePull_const_of_eval_eq_zero (polyMA_map (L := L) hR) hgL hu
    (by rwa [← map_cubePull_const]) k.succ.castSucc
  rw [← map_cubePull_const] at hpd
  have hpd_map : ∀ (P : MvPolynomial (Fin 8) K) (i : Fin 8),
      pderiv i (MvPolynomial.map e P) = MvPolynomial.map e (pderiv i P) := fun P i => by
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_X, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_X, ha, pderiv_X, pderiv_X]
      by_cases hji : j = i <;> simp [hji]
  have hpd_split : ∀ (P : MvPolynomial (Fin 8) K), PolyMA P → ∀ (v : Fin 7 → L) (w : L),
      MvPolynomial.eval (Fin.snoc (α := fun _ => L) v w) (pderiv k.succ.castSucc (MvPolynomial.map e P)) =
        aeval v (pderiv k.succ (const7Free P)) + w * aeval v (pderiv k.succ (pivot7Free P)) := fun P hP v w => by
    rw [hpd_map, eval_map_eq_aeval]
    have hdp : pderiv k.succ.castSucc P =
        X 7 * rename Fin.castSucc (pderiv k.succ (pivot7Free P)) +
          rename Fin.castSucc (pderiv k.succ (const7Free P)) := by
      conv_lhs => rw [eq_X7_mul_pivot7Free_add_const7Free hP]
      rw [map_add, Derivation.leibniz, pderiv_X]
      have hne : (7 : Fin 8) ≠ k.succ.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [Pi.single_eq_of_ne hne, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      have hren : ∀ Q : MvPolynomial (Fin 7) K,
          pderiv k.succ.castSucc (rename Fin.castSucc Q) = rename Fin.castSucc (pderiv k.succ Q) := fun Q =>
        pderiv_rename (Fin.castSucc_injective 7) k.succ Q
      rw [hren, hren]
    rw [hdp, map_add, map_mul, aeval_X, aeval_rename, aeval_rename]
    have h7 : Fin.snoc (α := fun _ => L) v w 7 = w := by simp [Fin.snoc]
    have hc : Fin.snoc (α := fun _ => L) v w ∘ Fin.castSucc = v := by
      funext j; simp [Fin.snoc_castSucc]
    rw [h7, hc, add_comm]
  have hmob_snoc : (fun i : Fin 8 => (gL.1 * u i + gL.2.1) / (gL.2.2.1 * u i + gL.2.2.2)) =
      Fin.snoc (α := fun _ => L) (lowerLevel7 (mob x) (mob p) (mob q)) (mob y') := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [u, Fin.snoc_last, mob, gL]
    · simp only [u, Fin.snoc_castSucc, mob, gL]
      fin_cases j <;> rfl
  rw [hpd_split R' hR' (lowerLevel7 x p q) y', hmob_snoc,
      hpd_split R hR (lowerLevel7 (mob x) (mob p) (mob q)) (mob y'),
      hmob_y', ← hΦ_aeval, ← hΦ_aeval, ← map_mul, ← map_add] at hpd
  have hG'eq : aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R')) +
      y' * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R')) =
      -(aeval (lowerLevel7 x p q) (pivot7Free R') * G' k) := by
    dsimp only [G']; rw [mul_div_cancel₀ _ ha0', neg_neg]
  have hGeq : aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) =
      -(aeval (lowerLevel7 x p q) (pivot7Free R) * G k) := by
    dsimp only [G]; rw [mul_div_cancel₀ _ ha0, neg_neg]
  rw [hG'eq, hGeq] at hpd
  have hfac_ne : (∏ i : Fin 8, (gL.2.2.1 * u i + gL.2.2.2)) *
      (gdet gL / (gL.2.2.1 * u k.succ.castSucc + gL.2.2.2) ^ 2) ≠ 0 :=
    mul_ne_zero hprod_ne (div_ne_zero hgL (pow_ne_zero 2 (hu _)))
  constructor
  · intro h0
    rw [h0, mul_zero, neg_zero] at hpd
    have h1 := (mul_eq_zero.mp hpd.symm).resolve_left hfac_ne
    have h2 := Φ.injective (h1.trans (map_zero Φ).symm)
    exact (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left ha0
  · intro h0
    rw [h0, mul_zero, neg_zero, map_zero, mul_zero] at hpd
    exact (mul_eq_zero.mp (neg_eq_zero.mp hpd)).resolve_left ha0'

/-! ## Section 3: Pure level-2 exclusion (Case 3: simple and repeated) -/

private theorem false_of_d2_pure_simple [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hndvd : ¬ c₀₂ ∣ ς_rem)
    (hG :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
      let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
      let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      let G : Fin 6 → L := fun k =>
        -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
      G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 ≠ 0 ∧ G 5 ≠ 0) :
    False := by
  let L := LevelField K
  let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
  let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
  let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
  let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  let G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  obtain ⟨hG0, hG1, hG2, hG3, hG5⟩ : G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 ≠ 0 ∧ G 5 ≠ 0 := hG
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha0, hsol, hgrad_aeval, _, hG456_ne, hup_A, _, _, _, _⟩ := hdat
  obtain ⟨hy_eq, hκ₂_eq⟩ := lowerLevel_sum_G456_eq_kappa2 hc₂ hc_eq hdc0 hdc1 ha0 hsol
  have hG_left0 : ∀ i : Fin 3,
      aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (pivot7Free R)) = 0 := fun i => by
    rw [hgrad_aeval (Fin.castAdd 3 i)]
    fin_cases i
    · change -(a * G 0) = 0; rw [hG0, mul_zero, neg_zero]
    · change -(a * G 1) = 0; rw [hG1, mul_zero, neg_zero]
    · change -(a * G 2) = 0; rw [hG2, mul_zero, neg_zero]
  have hfo := d2_moving_pure_firstOrder_data hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hG_left0
  obtain ⟨hy_eq', hκ₂_ne, hκ₃_ne, hA0, hC0, hA1_d0, hC1_left0, hC1_right_zero, hA1_tau, hsimp⟩ := hfo
  obtain ⟨hA1_right_ne, hA1_ne⟩ := hsimp hndvd
  have ha0_m : MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0 := by
    rwa [eval_map_eq_aeval]
  have hsol_m : MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
      (-(aeval (![q, 0] : Fin 2 → L) (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂)) /
        (aeval (![q, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂))) *
      MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0 := by
    rw [eval_map_eq_aeval, eval_map_eq_aeval, ← hy_eq]; exact hsol
  have hgrad_m : ∀ k : Fin 6,
      MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R))) +
      (-(aeval (![q, 0] : Fin 2 → L) (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂)) /
        (aeval (![q, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂))) *
      MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R))) =
      -(MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) *
        (![0, 0, 0, G 3, G 4, G 5] : Fin 6 → L) k) := fun k => by
    rw [eval_map_eq_aeval, eval_map_eq_aeval, eval_map_eq_aeval, ← hy_eq, hgrad_aeval k]
    have hGk : G k = (![0, 0, 0, G 3, G 4, G 5] : Fin 6 → L) k := by
      fin_cases k
      · exact hG0
      · exact hG1
      · exact hG2
      · rfl
      · rfl
      · rfl
    change -(a * G k) = -(a * (![0, 0, 0, G 3, G 4, G 5] : Fin 6 → L) k)
    rw [hGk]
  have hC1_0 := pure_C1_eq_zero_of_simple hGood.1 hGood.2.2.2 hG3 hG5 hG456_ne ha0_m hsol_m hgrad_m
    hA0 hC0 hA1_d0 (hC1_left0 0) hA1_right_ne hC1_right_zero
  have hG_left0' : ∀ i : Fin 3,
      aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (const7Free R)) +
        (-(aeval (![q, 0] : Fin 2 → L) (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂)) /
          (aeval (![q, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂))) *
        aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (pivot7Free R)) = 0 := fun i => by
    rw [← hy_eq]; exact hG_left0 i
  have hup_A' : aeval (upperLevel7 p q
      (-(aeval (![q, 0] : Fin 2 → L) (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂)) /
        (aeval (![q, 0] : Fin 2 → L) (pderiv (1 : Fin 2) c₀₂)))) (pivot7Free R) = 0 := by
    rw [← hy_eq]; exact hup_A
  have hreal := d2_moving_pure_C1_zero_realization hGood.1 hc₂ hdc0 hdc1 hκ₂_eq hG_left0' hup_A' hC1_0
  obtain ⟨hκ₃_ne', hC2_d0, hC2_sq, hA1_tau', hpol_tau, hpol_flat⟩ := hreal
  exact false_of_pureLevel2_C1_zero_A1_ne_zero hGood.1 hGood.2.2.2 hG3 hG5 hG456_ne hκ₃_ne'
    ha0_m hsol_m hgrad_m hA0 hC0 hA1_ne hA1_d0 hC1_0 hC2_d0 hC2_sq hA1_tau' hpol_tau hpol_flat

private lemma repeated_affine_C1_left0 {R' : MvPolynomial (Fin 8) K}
    {κ c : K}
    (hG_left0 :
      let L := LevelField K; let emb := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let y₀ : L := algebraMap K L κ * q + algebraMap K L c
      ∀ i : Fin 3,
        aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (const7Free R')) +
          y₀ * aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (pivot7Free R')) = 0)
    (hC1_d0 :
      let L := LevelField K; let emb := algebraMap (MvPolynomial (Fin 3) K) L
      let p : L := emb (X 1); let q : L := emb (X 2)
      let y₀ : L := algebraMap K L κ * q + algebraMap K L c
      let a₄ : L := algebraMap K L κ * y₀ + algebraMap K L c
      (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R') +
        C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R'))).degreeOf 0 = 0) :
    let L := LevelField K; let emb := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let y₀ : L := algebraMap K L κ * q + algebraMap K L c
    let a₄ : L := algebraMap K L κ * y₀ + algebraMap K L c
    ∀ i : Fin 4, (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R') +
      C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R'))).degreeOf (Fin.castAdd 3 i) = 0 := by
  intro L emb p q y₀ a₄ i
  refine Fin.cases hC1_d0 (fun j => ?_) i
  let idx : Fin 7 := (Fin.castAdd 3 j).succ
  change (homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (const7Free R') +
    C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R'))).degreeOf idx = 0
  have hpoly0 :
      aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) (pderiv idx (const7Free R')) +
      (C κ * X 2 + C c) *
        aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) (pderiv idx (pivot7Free R')) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 3) K) L
    rw [map_add, map_mul, map_add, map_mul, map_zero]
    have hemb : ∀ P : MvPolynomial (Fin 7) K,
        emb (aeval (![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) P) =
          aeval (lowerLevel7 (emb (X 0)) p q) P := fun P => by
      rw [← aeval_levelField_X, aeval_comp_aeval]
      congr 2; funext r; fin_cases r <;> (dsimp [lowerLevel7, p, q, emb]; rw [aeval_X])
    rw [hemb, hemb]
    have hy0 : emb (C κ) * emb (X 2) + emb (C c) = y₀ := rfl
    rw [hy0]; exact hG_left0 j
  have hup0 :
      aeval (upperLevel7 p q y₀) (pderiv idx (const7Free R')) +
        a₄ * aeval (upperLevel7 p q y₀) (pderiv idx (pivot7Free R')) = 0 := by
    have h1 := congrArg (aeval (![p, q, y₀] : Fin 3 → L)) hpoly0
    rw [map_add, map_mul, map_add, map_mul, aeval_C, aeval_C, aeval_X, map_zero,
        aeval_comp_aeval, aeval_comp_aeval] at h1
    have hv : (fun r : Fin 7 => aeval (![p, q, y₀] : Fin 3 → L)
        ((![X 0, X 1, X 1, X 1, X 2, X 2, X 2] : Fin 7 → MvPolynomial (Fin 3) K) r)) =
        upperLevel7 p q y₀ := by funext r; fin_cases r <;> simp [upperLevel7]
    rw [hv] at h1; exact h1
  let Cshift := coefficientShift (upperLevel7 p q y₀) (const7Free R') +
    C a₄ * coefficientShift (upperLevel7 p q y₀) (pivot7Free R')
  have hcoeff0 : (homogeneousComponent 1 Cshift).coeff (Finsupp.single idx 1) = 0 := by
    rw [coeff_homogeneousComponent, if_pos (by simp), ← eval_zero_pderiv idx Cshift]
    dsimp only [Cshift]
    rw [map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        map_add, map_mul, eval_C, pderiv_coefficientShift, pderiv_coefficientShift,
        eval_zero_coefficientShift, eval_zero_coefficientShift]
    exact hup0
  rw [degreeOf_eq_zero_iff']
  intro m hm
  have hhom := homogeneousComponent_isHomogeneous 1 Cshift (mem_support_iff.mp hm)
  have hsum : ∑ r : Fin 7, m r = 1 := by
    rw [← Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)]
    simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hhom
  by_contra hmi
  have hge1 : 1 ≤ m idx := Nat.pos_of_ne_zero hmi
  have hm_eq : m = Finsupp.single idx 1 := by
    ext r
    by_cases hr : r = idx
    · subst hr
      have hle : m idx ≤ ∑ s : Fin 7, m s := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
      simp; omega
    · have hle : m idx + m r ≤ ∑ s : Fin 7, m s := by
        rw [← Finset.sum_pair (Ne.symm hr)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _) (fun _ _ _ => Nat.zero_le _)
      simp [Finsupp.single_eq_of_ne hr]; omega
  rw [mem_support_iff, hm_eq] at hm
  exact hm hcoeff0

private lemma repeated_affine_A2_d0_of_A1_zero {R' : MvPolynomial (Fin 8) K} (hR' : PolyMA R')
    {κ c : K}
    (hA1 :
      let L := LevelField K; let emb := algebraMap (MvPolynomial (Fin 3) K) L
      let p : L := emb (X 1); let q : L := emb (X 2)
      let y₀ : L := algebraMap K L κ * q + algebraMap K L c
      homogeneousComponent 1 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R')) = 0) :
    let L := LevelField K; let emb := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let y₀ : L := algebraMap K L κ * q + algebraMap K L c
    (homogeneousComponent 2 (coefficientShift (upperLevel7 p q y₀) (pivot7Free R'))).degreeOf 0 = 0 := by
  intro L emb p q y₀
  let μ := upperLevel7 p q y₀
  let Ashift := coefficientShift μ (pivot7Free R')
  have hAshift_ma : ∀ i : Fin 7, Ashift.degreeOf i ≤ 1 := fun i =>
    degreeOf_coefficientShift_le μ (pivot7Free R') (pivot7Free_ma hR') i
  refine homogeneousComponent_two_degreeOf_zero_eq_zero (F := Ashift) hAshift_ma fun j => ?_
  rw [pderiv_coefficientShift, pderiv_coefficientShift, eval_zero_coefficientShift]
  have hd1 : levelDeriv 1 (aeval μ (pderiv j.succ (pivot7Free R'))) =
      aeval μ (pderiv 0 (pderiv j.succ (pivot7Free R'))) := by
    rw [levelDeriv_aeval, Fin.sum_univ_seven]
    have h0 : levelDeriv 1 (μ 0) = 1 := by simpa [μ, upperLevel7, p, emb] using levelDeriv_X_emb (K := K) 1 1
    have hq : levelDeriv 1 q = 0 := by simpa [q, emb] using levelDeriv_X_emb (K := K) 1 2
    have hy : levelDeriv 1 y₀ = 0 := by
      dsimp only [y₀]; rw [levelDeriv_add, levelDeriv_mul, levelDeriv_algebraMap, levelDeriv_algebraMap, hq]; ring
    have h1 : levelDeriv 1 (μ 1) = 0 := hq
    have h2 : levelDeriv 1 (μ 2) = 0 := hq
    have h3 : levelDeriv 1 (μ 3) = 0 := hq
    have h4 : levelDeriv 1 (μ 4) = 0 := hy
    have h5 : levelDeriv 1 (μ 5) = 0 := hy
    have h6 : levelDeriv 1 (μ 6) = 0 := hy
    rw [h0, h1, h2, h3, h4, h5, h6]; ring
  rw [← hd1]
  have hval0 : aeval μ (pderiv j.succ (pivot7Free R')) = 0 := by
    rw [← eval_zero_coefficientShift μ, ← pderiv_coefficientShift, eval_zero_pderiv]
    have hc := congrArg (fun F : MvPolynomial (Fin 7) L => F.coeff (Finsupp.single j.succ 1)) hA1
    rw [coeff_homogeneousComponent, if_pos (by simp)] at hc
    simpa using hc
  rw [hval0, levelDeriv_zero]

private lemma drop0_homog1_injective {L : Type*} [Field L]
    {F G : MvPolynomial (Fin 7) L}
    (hF0 : F.degreeOf 0 = 0) (hG0 : G.degreeOf 0 = 0)
    (h : drop0 F = drop0 G) : F = G := by
  ext m
  by_cases hm0 : m 0 = 0
  · let m' : Fin 6 →₀ ℕ := Finsupp.onFinset Finset.univ (fun i => m i.succ) (fun _ _ => Finset.mem_univ _)
    have hcoeff : ∀ P : MvPolynomial (Fin 7) L, P.degreeOf 0 = 0 →
        (drop0 P).coeff m' = P.coeff m := fun P hP0 => by
      have h1 : drop0 P = ∑ n ∈ P.support, (monomial (Finsupp.onFinset Finset.univ (fun i : Fin 6 => n i.succ)
          (fun _ _ => Finset.mem_univ _))) (P.coeff n) := by
        conv_lhs => rw [P.as_sum, map_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n 0 = 0 := degreeOf_eq_zero_iff'.mp hP0 n hn
        rw [drop0, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_succ, hn0, pow_zero, one_mul, monomial_eq]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        refine Finset.prod_congr rfl fun i _ => by simp [Fin.cases]
      rw [h1, coeff_sum]
      by_cases hm : m ∈ P.support
      · rw [Finset.sum_eq_single m]
        · rw [coeff_monomial, if_pos rfl]
        · intro n hn hnm
          rw [coeff_monomial, if_neg]
          intro heq; apply hnm; ext r
          refine Fin.cases ?_ (fun i => ?_) r
          · rw [degreeOf_eq_zero_iff'.mp hP0 n hn, hm0]
          · have := congrArg (fun f : Fin 6 →₀ ℕ => f i) heq; simpa [m'] using this
        · intro hnot; exact absurd hm hnot
      · rw [notMem_support_iff.mp hm]
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [coeff_monomial, if_neg]
        intro heq; apply hm
        have hnm : n = m := by
          ext r; refine Fin.cases ?_ (fun i => ?_) r
          · rw [degreeOf_eq_zero_iff'.mp hP0 n hn, hm0]
          · have := congrArg (fun f : Fin 6 →₀ ℕ => f i) heq; simpa [m'] using this
        rwa [← hnm]
    have hc := congrArg (fun P : MvPolynomial (Fin 6) L => P.coeff m') h
    rw [hcoeff F hF0, hcoeff G hG0] at hc; exact hc
  · have hF_m : F.coeff m = 0 := by
      by_contra hne
      exact hm0 (degreeOf_eq_zero_iff'.mp hF0 m (mem_support_iff.mpr hne))
    have hG_m : G.coeff m = 0 := by
      by_contra hne
      exact hm0 (degreeOf_eq_zero_iff'.mp hG0 m (mem_support_iff.mpr hne))
    rw [hF_m, hG_m]

private lemma scaleRight6_inv {L : Type*} [Field L] {κ : L} (hκ : κ ≠ 0) (P : MvPolynomial (Fin 6) L) :
    aeval (scaleRight6 κ⁻¹) (aeval (scaleRight6 κ) P) = P := by
  rw [aeval_comp_aeval]
  have hv : (fun i : Fin 6 => aeval (scaleRight6 κ⁻¹) (scaleRight6 κ i)) = X := by
    funext i
    have hk : (C κ * C κ⁻¹ : MvPolynomial (Fin 6) L) = 1 := by rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
    fin_cases i <;> simp [scaleRight6]
    all_goals rw [← mul_assoc, hk, one_mul]
  rw [hv, aeval_X_left_apply]

private lemma isHomogeneous_aeval_scaleRight6 {L : Type*} [Field L] {d : ℕ} (κ : L)
    {P : MvPolynomial (Fin 6) L} (hP : P.IsHomogeneous d) :
    (aeval (scaleRight6 κ) P).IsHomogeneous d := by
  have h1 : ∀ i : Fin 6, (scaleRight6 κ i).IsHomogeneous 1 := fun i => by
    fin_cases i
    · exact isHomogeneous_X L (0 : Fin 6)
    · exact isHomogeneous_X L (1 : Fin 6)
    · exact isHomogeneous_X L (2 : Fin 6)
    · simpa [scaleRight6] using (isHomogeneous_C (Fin 6) κ).mul (isHomogeneous_X L (3 : Fin 6))
    · simpa [scaleRight6] using (isHomogeneous_C (Fin 6) κ).mul (isHomogeneous_X L (4 : Fin 6))
    · simpa [scaleRight6] using (isHomogeneous_C (Fin 6) κ).mul (isHomogeneous_X L (5 : Fin 6))
  conv_lhs => rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hm_deg : m.sum (fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hP (mem_support_iff.mp hm)
  have hprod : (Finsupp.prod m fun i k => (scaleRight6 κ i) ^ k).IsHomogeneous d := by
    rw [Finsupp.prod, ← hm_deg, Finsupp.sum]
    have : (∏ x ∈ m.support, (scaleRight6 κ x) ^ m x).IsHomogeneous (∑ x ∈ m.support, m x) := by
      have hmul : ∀ s : Finset (Fin 6),
          (∏ x ∈ s, (scaleRight6 κ x) ^ m x).IsHomogeneous (∑ x ∈ s, m x) := fun s => by
        classical
        induction s using Finset.induction with
        | empty => simp [isHomogeneous_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have hpow : ((scaleRight6 κ a) ^ m a).IsHomogeneous (m a) := by
            simpa using (h1 a).pow (m a)
          exact hpow.mul ih
      exact hmul m.support
    exact this
  simpa using (isHomogeneous_C (Fin 6) (P.coeff m)).mul hprod

private lemma isHomogeneous_drop0 {L : Type*} [Field L] {d : ℕ}
    {P : MvPolynomial (Fin 7) L} (hP : P.IsHomogeneous d) (hP0 : P.degreeOf 0 = 0) :
    (drop0 P).IsHomogeneous d := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hm0 : m 0 = 0 := degreeOf_eq_zero_iff'.mp hP0 m hm
  have hm_deg : ∑ i : Fin 6, m i.succ = d := by
    have hsum : ∑ r : Fin 7, m r = d := by
      rw [← Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)]
      simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hP (mem_support_iff.mp hm)
    rw [Fin.sum_univ_succ, hm0, zero_add] at hsum; exact hsum
  rw [drop0, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succ, hm0, pow_zero, one_mul]
  have hprod : (∏ i : Fin 6, (X i : MvPolynomial (Fin 6) L) ^ m i.succ).IsHomogeneous d := by
    rw [← hm_deg]
    have hmul : ∀ s : Finset (Fin 6),
        (∏ x ∈ s, (X x : MvPolynomial (Fin 6) L) ^ m x.succ).IsHomogeneous (∑ x ∈ s, m x.succ) := fun s => by
      classical
      induction s using Finset.induction with
      | empty => simp [isHomogeneous_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpow : ((X a : MvPolynomial (Fin 6) L) ^ m a.succ).IsHomogeneous (m a.succ) := by
          simpa using (isHomogeneous_X L a).pow (m a.succ)
        exact hpow.mul ih
    exact hmul Finset.univ
  simpa [Fin.cases] using (isHomogeneous_C (Fin 6) (P.coeff m)).mul hprod

private lemma homog1_right_form {L : Type*} [Field L] {F : MvPolynomial (Fin 7) L}
    (hF : F.IsHomogeneous 1) (hleft : ∀ i : Fin 4, F.degreeOf (Fin.castAdd 3 i) = 0) :
    F = C (F.coeff (Finsupp.single 4 1)) * X 4 +
        C (F.coeff (Finsupp.single 5 1)) * X 5 +
        C (F.coeff (Finsupp.single 6 1)) * X 6 := by
  have hsame : homogeneousComponent 1 F = F := by
    ext m; rw [coeff_homogeneousComponent]
    by_cases h : F.coeff m = 0
    · simp [h]
    · have hdeg : Finsupp.degree m = 1 := by
        change m.sum (fun _ c => c) = 1
        simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hF h
      rw [if_pos hdeg]
  have hsum := homogeneousComponent_one_eq_sum F
  rw [hsame] at hsum
  conv_lhs => rw [hsum]
  rw [Fin.sum_univ_seven]
  have hc0 : ∀ i : Fin 4, MvPolynomial.eval 0 (pderiv (Fin.castAdd 3 i) F) = 0 := fun i => by
    rw [eval_zero_pderiv]
    by_contra hne
    have hle := le_degreeOf_of_mem_support (Fin.castAdd 3 i) (mem_support_iff.mpr hne)
    rw [hleft i, Finsupp.single_eq_same] at hle; omega
  have h0 : MvPolynomial.eval 0 (pderiv (0 : Fin 7) F) = 0 := hc0 0
  have h1 : MvPolynomial.eval 0 (pderiv (1 : Fin 7) F) = 0 := hc0 1
  have h2 : MvPolynomial.eval 0 (pderiv (2 : Fin 7) F) = 0 := hc0 2
  have h3 : MvPolynomial.eval 0 (pderiv (3 : Fin 7) F) = 0 := hc0 3
  rw [h0, h1, h2, h3, eval_zero_pderiv, eval_zero_pderiv, eval_zero_pderiv]
  simp only [map_zero, zero_mul, zero_add]

private theorem false_of_d2_pure_repeated [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hdc0_eq1 : c₀₂.degreeOf 0 = 1)
    {M₂ : MvPolynomial (Fin 2) K} (hM₂_ne : M₂ ≠ 0) (hM₂_d0 : M₂.degreeOf 0 ≤ 1) (hM₂_d1 : M₂.degreeOf 1 ≤ 1)
    (hfac_rep : levelPoly R = rename embLeft (rename midToLeft M₂) *
      (rename embMid c₀₂) ^ 2 * rename embRight (rename midToRight c₀₂))
    (hG :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
      let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
      let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      let G : Fin 6 → L := fun k =>
        -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
      G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 ≠ 0 ∧ G 5 ≠ 0) :
    False := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨g, κ, c, M, hg, hκ, hM, hGood', _, hfac'⟩ :=
    exists_affine_d2_repeated hGood hM₂_ne hM₂_d0 hM₂_d1 hc₂ hdc0_eq1 hdc1 hfac_rep
  let R' := cubePull R (fun _ ↦ g)
  let L := LevelField K
  let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  let κL : L := algebraMap K L κ; let cL : L := algebraMap K L c
  let y₀ : L := κL * q + cL
  let a₄ : L := κL * y₀ + cL
  let μ : Fin 7 → L := upperLevel7 p q y₀
  let Ashift := coefficientShift μ (pivot7Free R')
  let Cshift := coefficientShift μ (const7Free R') + C a₄ * Ashift
  have hκL_ne : κL ≠ 0 := fun h0 => hκ ((algebraMap K L).injective (h0.trans (map_zero _).symm))
  -- Transport `G 0 = G 1 = G 2 = 0 ∧ G 3 ≠ 0 ∧ G 5 ≠ 0` from `R` to `R'`!
  have hdatR := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha0R, hsolR, _, _, _, _, _, _, _, _⟩ := hdatR
  have hdat' := d2_repeated_affine_levelDatum hGood'.1 hκ hM hfac'
  obtain ⟨ha0', hsol', hgrad', _, hG'456_sum, hA0, hC0, hA1_d0, hC1_d0,
      hA1_right0, hC1_right0, hM_ne_eval, hA2_right_eq, hC2_right0, _, _⟩ := hdat'
  have hiff := cubePull_const_grad_zero_iff hGood.1 hg hκ rfl ha0R hsolR ha0' hsol' hGood'.1
  obtain ⟨hG0, hG1, hG2, hG3, hG5⟩ := hG
  let G' : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R')) +
      y₀ * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R'))) /
      aeval (lowerLevel7 x p q) (pivot7Free R')
  have hG'0 : G' 0 = 0 := (hiff 0).mpr hG0
  have hG'1 : G' 1 = 0 := (hiff 1).mpr hG1
  have hG'2 : G' 2 = 0 := (hiff 2).mpr hG2
  have hG'3 : G' 3 ≠ 0 := fun h => hG3 ((hiff 3).mp h)
  have hG'5 : G' 5 ≠ 0 := fun h => hG5 ((hiff 5).mp h)
  have hG'456_ne : G' 3 + G' 4 + G' 5 ≠ 0 := by rw [hG'456_sum]; exact hκL_ne
  have ha0'_m : MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R')) ≠ 0 := by
    rwa [eval_map_eq_aeval]
  have hsol'_m : MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R')) +
      y₀ * MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R')) = 0 := by
    rw [eval_map_eq_aeval, eval_map_eq_aeval]; exact hsol'
  have hgrad'_m : ∀ k : Fin 6,
      MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (const7Free R'))) +
      y₀ * MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pderiv k.succ (pivot7Free R'))) =
      -(MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R')) *
        (![0, 0, 0, G' 3, G' 4, G' 5] : Fin 6 → L) k) := fun k => by
    rw [eval_map_eq_aeval, eval_map_eq_aeval, eval_map_eq_aeval, hgrad' k]
    have hGk : G' k = (![0, 0, 0, G' 3, G' 4, G' 5] : Fin 6 → L) k := by
      fin_cases k
      · exact hG'0
      · exact hG'1
      · exact hG'2
      · rfl
      · rfl
      · rfl
    change -(aeval (lowerLevel7 x p q) (pivot7Free R') * G' k) =
      -(aeval (lowerLevel7 x p q) (pivot7Free R') * (![0, 0, 0, G' 3, G' 4, G' 5] : Fin 6 → L) k)
    rw [hGk]
  have hG'_left0 : ∀ i : Fin 3,
      aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (const7Free R')) +
        y₀ * aeval (lowerLevel7 x p q) (pderiv (Fin.castAdd 3 i).succ (pivot7Free R')) = 0 := fun i => by
    rw [hgrad' (Fin.castAdd 3 i)]
    fin_cases i
    · change -(aeval (lowerLevel7 x p q) (pivot7Free R') * G' 0) = 0; rw [hG'0, mul_zero, neg_zero]
    · change -(aeval (lowerLevel7 x p q) (pivot7Free R') * G' 1) = 0; rw [hG'1, mul_zero, neg_zero]
    · change -(aeval (lowerLevel7 x p q) (pivot7Free R') * G' 2) = 0; rw [hG'2, mul_zero, neg_zero]
  have hC1_left0 : ∀ i : Fin 4, (homogeneousComponent 1 Cshift).degreeOf (Fin.castAdd 3 i) = 0 :=
    repeated_affine_C1_left0 hG'_left0 hC1_d0
  by_cases hA1 : homogeneousComponent 1 Ashift = 0
  · -- Subcase `A₁ = 0`: deduce `C₁ = 0` via `pure_C1_eq_zero_of_A1_zero_repeated`, then apply `Theorem 15.4`!
    have hA2_d0 : (homogeneousComponent 2 Ashift).degreeOf 0 = 0 :=
      repeated_affine_A2_d0_of_A1_zero hGood'.1 hA1
    have hA2_sq : ∀ i : Fin 6, (drop0 (homogeneousComponent 2 Ashift)).degreeOf i ≤ 1 := fun i =>
      le_trans (degreeOf_drop0_le _ i)
        (le_trans (degreeOf_homogeneousComponent_le 2 _ i.succ)
          (degreeOf_coefficientShift_le _ _ (pivot7Free_ma hGood'.1) i.succ))
    have hA2_right_ne : MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (drop0 (homogeneousComponent 2 Ashift)) ≠ 0 := by
      change MvPolynomial.eval (![0, 0, 0, 1, 1, 1]) (O2ResidualD2Realization.drop0 (homogeneousComponent 2 Ashift)) ≠ 0
      rw [hA2_right_eq]; exact hM_ne_eval
    have hC1 : homogeneousComponent 1 Cshift = 0 :=
      pure_C1_eq_zero_of_A1_zero_repeated hGood'.1 hGood'.2.2.2 hG'3 hG'5 hG'456_ne
        ha0'_m hsol'_m hgrad'_m hA0 hA1 hC0 hA2_d0 hA2_sq hA2_right_ne hC1_left0 hC1_right0
    have hreal := d2_repeated_A1_C1_zero_realization hGood'.1 hκ hM hfac' hG'456_sum hA1 hC1
    obtain ⟨hA2_d0', hC2_d0', hA2_sq', hC2_sq', hA2_pol, hA2_rne', hC2_r0', hC3_d0', hC3_ma', hC3_rne'⟩ := hreal
    exact false_of_pureLevel2_repeated_A1_C1_zero_unconditional hGood'.1 hGood'.2.2.2
      hG'3 hG'5 hG'456_ne ha0'_m hsol'_m hgrad'_m hA0 hA1 hC0 hC1
      hA2_d0' hC2_d0' hA2_sq' hC2_sq' hA2_pol hA2_rne' hC2_r0' hC3_d0' hC3_ma' hC3_rne'
  · -- Subcase `A₁ ≠ 0` (Proposition 14.2): deduce `C₁ = C k * A₁`, then exclude `k = 0` and `k ≠ 0`!
    have hcross_CS : ∀ l m : Fin 4,
        aeval (upperInputSeries hGood'.1 ha0'_m y₀ l) Cshift *
          aeval (upperInputSeries hGood'.1 ha0'_m y₀ m) Ashift =
        aeval (upperInputSeries hGood'.1 ha0'_m y₀ m) Cshift *
          aeval (upperInputSeries hGood'.1 ha0'_m y₀ l) Ashift := fun l m => by
      have hcr := cross_upperInputSeries hGood'.1 hGood'.2.2.2 ha0'_m y₀ l m
      dsimp only [Cshift, Ashift]
      simp only [map_add, map_mul, aeval_C]
      linear_combination -hcr
    have hlead := pure_leading_cross_of_upperInputSeries hGood'.1 hκL_ne ha0'_m hsol'_m hgrad'_m
      (P := Cshift) (Q := Ashift) (r := 1) (s := 1)
      (fun d hd => by rw [Nat.lt_one_iff.mp hd]; exact hC0)
      (fun d hd => by rw [Nat.lt_one_iff.mp hd]; exact hA0)
      hC1_d0 hA1_d0 hcross_CS
    let A1s := aeval (scaleRight6 κL) (drop0 (homogeneousComponent 1 Ashift))
    let C1s := aeval (scaleRight6 κL) (drop0 (homogeneousComponent 1 Cshift))
    have hA1s_hom : A1s.IsHomogeneous 1 :=
      isHomogeneous_aeval_scaleRight6 κL (isHomogeneous_drop0 (homogeneousComponent_isHomogeneous 1 _) hA1_d0)
    have hC1s_hom : C1s.IsHomogeneous 1 :=
      isHomogeneous_aeval_scaleRight6 κL (isHomogeneous_drop0 (homogeneousComponent_isHomogeneous 1 _) hC1_d0)
    let α : Fin 6 → L := fun i => A1s.coeff (Finsupp.single i 1)
    let γ : Fin 6 → L := fun i => C1s.coeff (Finsupp.single i 1)
    have hA1s_eq : A1s = linForm6 α := homog1_eq_linForm6 hA1s_hom
    have hC1s_eq : C1s = linForm6 γ := homog1_eq_linForm6 hC1s_hom
    have hα_ne : α ≠ 0 := fun h0 => by
      have hA1s0 : A1s = 0 := by rw [hA1s_eq, h0]; exact linForm6_eq_zero_iff.mpr rfl
      have hdrop0 : drop0 (homogeneousComponent 1 Ashift) = 0 := by
        have := congrArg (aeval (scaleRight6 κL⁻¹)) hA1s0
        rwa [scaleRight6_inv hκL_ne, map_zero] at this
      exact hA1 (drop0_homog1_injective hA1_d0 (by simp) (by rw [hdrop0, map_zero]))
    have hsum_uwv : G' 3 / κL + G' 4 / κL + G' 5 / κL = 1 := by
      rw [← add_div, ← add_div, hG'456_sum, div_self hκL_ne]
    have hcr_lin : ∀ l m : Fin 4,
        aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) l) (linForm6 γ) *
          aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) m) (linForm6 α) =
        aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) m) (linForm6 γ) *
          aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) l) (linForm6 α) := fun l m => by
      rw [← hC1s_eq, ← hA1s_eq]; exact hlead l m
    obtain ⟨k, hk_vec⟩ := pure_lin_proportional_of_cross hsum_uwv (div_ne_zero hG'3 hκL_ne)
      (div_ne_zero hG'5 hκL_ne) hα_ne hcr_lin
    have hC1_eq : homogeneousComponent 1 Cshift = C k * homogeneousComponent 1 Ashift := by
      have hs : C1s = C k * A1s := by
        rw [hC1s_eq, hA1s_eq, hk_vec]
        simp only [linForm6, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
      have hd : drop0 (homogeneousComponent 1 Cshift) = drop0 (C k * homogeneousComponent 1 Ashift) := by
        have h1 := congrArg (aeval (scaleRight6 κL⁻¹)) hs
        rw [map_mul, aeval_C, scaleRight6_inv hκL_ne, scaleRight6_inv hκL_ne] at h1
        simpa [map_mul] using h1
      have hCkA_d0 : (C k * homogeneousComponent 1 Ashift).degreeOf 0 = 0 :=
        Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_C, hA1_d0]))
      exact drop0_homog1_injective hC1_d0 hCkA_d0 hd
    by_cases hk : k = 0
    · -- `k = 0`: `C₁ = 0` with `A₁ ≠ 0` → apply §13.3 (`d2_moving_pure_C1_zero_realization` + `false_of_pureLevel2_C1_zero_A1_ne_zero`)!
      have hC1_0 : homogeneousComponent 1 Cshift = 0 := by rw [hC1_eq, hk, map_zero, zero_mul]
      let c₀₂' : MvPolynomial (Fin 2) K := X 1 - C κ * X 0 - C c
      have hc₂' : Irreducible c₀₂' := irreducible_affine_fin2 hκ
      have hdc0' : 1 ≤ c₀₂'.degreeOf 0 := by
        have hcoeff : c₀₂'.coeff (Finsupp.single (0 : Fin 2) 1) = -κ := by
          simp only [c₀₂', coeff_sub, coeff_C_mul, coeff_X, coeff_C]
          have h01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun h => by
            have := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h; simp at this
          have h0z : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := fun h => by
            have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h; simp at this
          simp [h01, h0z]
        have hmem : Finsupp.single (0 : Fin 2) 1 ∈ c₀₂'.support :=
          mem_support_iff.mpr (by rw [hcoeff]; exact neg_ne_zero.mpr hκ)
        simpa using le_degreeOf_of_mem_support 0 hmem
      have hdc1' : c₀₂'.degreeOf 1 = 1 := by
        apply le_antisymm
        · refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ (by simp))
          refine le_trans (degreeOf_sub_le _ _ _) (max_le (by simp) ?_)
          exact le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_C, degreeOf_X]; simp)
        · have hcoeff : c₀₂'.coeff (Finsupp.single (1 : Fin 2) 1) = 1 := by
            simp only [c₀₂', coeff_sub, coeff_C_mul, coeff_X, coeff_C]
            have h10 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
              have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h; simp at this
            have h1z : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := fun h => by
              have := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h; simp at this
            simp [h10, h1z]
          have hmem : Finsupp.single (1 : Fin 2) 1 ∈ c₀₂'.support :=
            mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
          simpa using le_degreeOf_of_mem_support 1 hmem
      have hγ' : pderiv (1 : Fin 2) c₀₂' = 1 := by simp [c₀₂', Derivation.leibniz, pderiv_X]
      have hδ' : aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂' = -(C κ * X 0 + C c) := by
        simp [c₀₂', update]; ring
      have hp0' : pderiv (0 : Fin 2) c₀₂' = -C κ := by simp [c₀₂', Derivation.leibniz, pderiv_X]
      have hy_c02' :
          -(aeval (![algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 2), 0] : Fin 2 → LevelField K)
              (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂')) /
            (aeval (![algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 2), 0] : Fin 2 → LevelField K)
              (pderiv (1 : Fin 2) c₀₂')) = y₀ := by
        rw [hγ', hδ', map_one, div_one, map_neg, neg_neg, map_add, map_mul, aeval_C, aeval_C, aeval_X]; rfl
      have ha4_c02' :
          -(aeval (![y₀, 0] : Fin 2 → LevelField K)
              (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂')) /
            (aeval (![y₀, 0] : Fin 2 → LevelField K) (pderiv (1 : Fin 2) c₀₂')) = a₄ := by
        rw [hγ', hδ', map_one, div_one, map_neg, neg_neg, map_add, map_mul, aeval_C, aeval_C, aeval_X]; rfl
      have hκ₂'_eq : G' 3 + G' 4 + G' 5 =
          -(aeval (![algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 2),
              -(aeval (![algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 2), 0] : Fin 2 → LevelField K)
                  (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂')) /
                (aeval (![algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 2), 0] : Fin 2 → LevelField K)
                  (pderiv (1 : Fin 2) c₀₂'))] : Fin 2 → LevelField K) (pderiv 0 c₀₂')) /
            (aeval (![algebraMap (MvPolynomial (Fin 3) K) (LevelField K) (X 2), 0] : Fin 2 → LevelField K)
              (pderiv (1 : Fin 2) c₀₂')) := by
        rw [hγ', hp0', hG'456_sum, map_one, div_one, map_neg, neg_neg, aeval_C]
      have hup_A' : aeval (upperLevel7 p q y₀) (pivot7Free R') = 0 := by
        rw [← eval_zero_coefficientShift]
        have h0 := congrArg (MvPolynomial.eval 0) hA0
        rwa [homogeneousComponent_zero_eq_C_eval_zero, eval_C, map_zero] at h0
      have hreal := d2_moving_pure_C1_zero_realization (R := R') hGood'.1 hc₂' hdc0' hdc1'
        (g4 := G' 3) (g5 := G' 4) (g6 := G' 5) hκ₂'_eq
        (by dsimp only; rw [hy_c02']; exact hG'_left0)
        (by dsimp only; rw [hy_c02']; exact hup_A')
        (by dsimp only; rw [hy_c02', ha4_c02']; exact hC1_0)
      dsimp only at hreal
      rw [hy_c02', ha4_c02'] at hreal
      obtain ⟨hκ₃', hC2_d0, hC2_sq, hA1_tau, hpol_tau, hpol_flat⟩ := hreal
      exact false_of_pureLevel2_C1_zero_A1_ne_zero hGood'.1 hGood'.2.2.2 hG'3 hG'5 hG'456_ne hκ₃'
        ha0'_m hsol'_m hgrad'_m hA0 hC0 hA1 hA1_d0 hC1_0 hC2_d0 hC2_sq hA1_tau hpol_tau hpol_flat
    · -- `k ≠ 0`: `A₁` is a nonzero right-difference form → `d2_repeated_A1_ne_zero_k_ne_zero_bridge` + `right_diff_quad_eq_zero`!
      have hA1_left0 : ∀ i : Fin 4, (homogeneousComponent 1 Ashift).degreeOf (Fin.castAdd 3 i) = 0 := fun i => by
        have h1 : homogeneousComponent 1 Ashift = C k⁻¹ * homogeneousComponent 1 Cshift := by
          rw [hC1_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]
        rw [h1]
        exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) (by simp [hC1_left0 i]))
      let d4 := (homogeneousComponent 1 Ashift).coeff (Finsupp.single 4 1)
      let d5 := (homogeneousComponent 1 Ashift).coeff (Finsupp.single 5 1)
      let d6 := (homogeneousComponent 1 Ashift).coeff (Finsupp.single 6 1)
      have hA1_eq : homogeneousComponent 1 Ashift = C d4 * X 4 + C d5 * X 5 + C d6 * X 6 :=
        homog1_right_form (homogeneousComponent_isHomogeneous 1 Ashift) hA1_left0
      have hd_sum : d4 + d5 + d6 = 0 := by
        have h := hA1_right0
        rw [hA1_eq] at h; simpa using h
      have hd_ne : d4 ≠ 0 ∨ d5 ≠ 0 ∨ d6 ≠ 0 := by
        by_contra hall; push Not at hall
        obtain ⟨h4, h5, h6⟩ := hall
        apply hA1; rw [hA1_eq, h4, h5, h6]; simp
      have hbr := d2_repeated_A1_ne_zero_k_ne_zero_bridge hGood'.1 hGood'.2.2.2 hκ hM hfac'
        hG'3 hG'5 hG'456_sum hk hd_sum hd_ne hgrad'_m hA1_eq hC1_eq
      obtain ⟨_, _, hQ'_hom, hQ'_sq, hQ_right_ne, hcross_Q'T'⟩ := hbr
      let Dshift := coefficientShift μ (const7Free R') + C (a₄ - k) * Ashift
      let Q := drop0 (homogeneousComponent 2 Dshift)
      let Q' := aeval (scaleRight6 κL) Q
      let T' : MvPolynomial (Fin 6) L := C (κL * d4) * X 3 + C (κL * d5) * X 4 + C (κL * d6) * X 5
      have hQ'_hom' : Q'.IsHomogeneous 2 := hQ'_hom
      have hQ'_sq' : ∀ i : Fin 6, Q'.degreeOf i ≤ 1 := hQ'_sq
      have hQ_right_ne' : MvPolynomial.eval ![0, 0, 0, 1, 1, 1] Q ≠ 0 := hQ_right_ne
      have hcross_Q'T'' : ∀ l m : Fin 4,
          aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) l) Q' *
            aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) m) T' =
          aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) m) Q' *
            aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) l) T' := hcross_Q'T'
      have hT'_eq : T' = linForm6 ![0, 0, 0, κL * d4, κL * d5, κL * d6] := by
        simp [T', linForm6, Fin.sum_univ_six]
      have hQ'_quad := homog2_sqfree_eq_quadForm15 hQ'_hom' hQ'_sq'
      have hkd_sum : κL * d4 + κL * d5 + κL * d6 = 0 := by linear_combination κL * hd_sum
      have hkd_ne : κL * d4 ≠ 0 ∨ κL * d5 ≠ 0 ∨ κL * d6 ≠ 0 := by
        rcases hd_ne with h4 | h5 | h6
        · exact Or.inl (mul_ne_zero hκL_ne h4)
        · exact Or.inr (Or.inl (mul_ne_zero hκL_ne h5))
        · exact Or.inr (Or.inr (mul_ne_zero hκL_ne h6))
      have hcr_q : ∀ i j : Fin 4,
          aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) i)
              (quadForm15 (Q'.coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
                (Q'.coeff (Finsupp.single 0 1 + Finsupp.single 2 1))
                (Q'.coeff (Finsupp.single 1 1 + Finsupp.single 2 1))
                (Q'.coeff (Finsupp.single 0 1 + Finsupp.single 3 1))
                (Q'.coeff (Finsupp.single 0 1 + Finsupp.single 4 1))
                (Q'.coeff (Finsupp.single 0 1 + Finsupp.single 5 1))
                (Q'.coeff (Finsupp.single 1 1 + Finsupp.single 3 1))
                (Q'.coeff (Finsupp.single 1 1 + Finsupp.single 4 1))
                (Q'.coeff (Finsupp.single 1 1 + Finsupp.single 5 1))
                (Q'.coeff (Finsupp.single 2 1 + Finsupp.single 3 1))
                (Q'.coeff (Finsupp.single 2 1 + Finsupp.single 4 1))
                (Q'.coeff (Finsupp.single 2 1 + Finsupp.single 5 1))
                (Q'.coeff (Finsupp.single 3 1 + Finsupp.single 4 1))
                (Q'.coeff (Finsupp.single 3 1 + Finsupp.single 5 1))
                (Q'.coeff (Finsupp.single 4 1 + Finsupp.single 5 1))) *
            aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) j) (linForm6 ![0, 0, 0, κL * d4, κL * d5, κL * d6]) =
          aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) j)
              (quadForm15 (Q'.coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
                (Q'.coeff (Finsupp.single 0 1 + Finsupp.single 2 1))
                (Q'.coeff (Finsupp.single 1 1 + Finsupp.single 2 1))
                (Q'.coeff (Finsupp.single 0 1 + Finsupp.single 3 1))
                (Q'.coeff (Finsupp.single 0 1 + Finsupp.single 4 1))
                (Q'.coeff (Finsupp.single 0 1 + Finsupp.single 5 1))
                (Q'.coeff (Finsupp.single 1 1 + Finsupp.single 3 1))
                (Q'.coeff (Finsupp.single 1 1 + Finsupp.single 4 1))
                (Q'.coeff (Finsupp.single 1 1 + Finsupp.single 5 1))
                (Q'.coeff (Finsupp.single 2 1 + Finsupp.single 3 1))
                (Q'.coeff (Finsupp.single 2 1 + Finsupp.single 4 1))
                (Q'.coeff (Finsupp.single 2 1 + Finsupp.single 5 1))
                (Q'.coeff (Finsupp.single 3 1 + Finsupp.single 4 1))
                (Q'.coeff (Finsupp.single 3 1 + Finsupp.single 5 1))
                (Q'.coeff (Finsupp.single 4 1 + Finsupp.single 5 1))) *
            aeval (pureV (G' 3 / κL) (G' 4 / κL) (G' 5 / κL) i) (linForm6 ![0, 0, 0, κL * d4, κL * d5, κL * d6]) := by
        intro i j; rw [← hQ'_quad, ← hT'_eq]; exact hcross_Q'T'' i j
      have hQ'0 : Q' = 0 := by
        rw [hQ'_quad]
        exact right_diff_quad_eq_zero hsum_uwv (div_ne_zero hG'3 hκL_ne) (div_ne_zero hG'5 hκL_ne)
          hkd_sum hkd_ne hcr_q
      have hQ0 : Q = 0 := by
        have := congrArg (aeval (scaleRight6 κL⁻¹)) hQ'0
        rwa [scaleRight6_inv hκL_ne, map_zero] at this
      exact hQ_right_ne' (by rw [hQ0, map_zero])

/-! ## Section 4: Middle-edge and outer-edge exclusion (Cases 4, 5, 6) -/

private theorem false_of_d2_middle_edge [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hbl6 : aeval (restrictL12 K) (pivot7Free R) * aeval (restrictL12 K) (pderiv 6 (const7Free R)) =
      aeval (restrictL12 K) (const7Free R) * aeval (restrictL12 K) (pderiv 6 (pivot7Free R)))
    (hbl4 : aeval (restrictL23 K) (pivot7Free R) * aeval (restrictL23 K) (pderiv 4 (const7Free R)) =
      aeval (restrictL23 K) (const7Free R) * aeval (restrictL23 K) (pderiv 4 (pivot7Free R)))
    (hA_M3 : evalM3PhiCleared c₀₂ (pivot7Free R) ≠ 0)
    (hf_M3 : aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) (pderiv (1 : Fin 2) c₀₂) *
        evalM3PhiCleared c₀₂ (const7Free R) -
      aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K)
        (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂) *
        evalM3PhiCleared c₀₂ (pivot7Free R) = 0)
    (hA_M1 : evalM1PhiCleared c₀₂ (pivot7Free R) ≠ 0)
    (hf_M1 : aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) (pderiv (1 : Fin 2) c₀₂) *
        evalM1PhiCleared c₀₂ (const7Free R) -
      aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K)
        (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂) *
        evalM1PhiCleared c₀₂ (pivot7Free R) = 0) :
    False := by
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha0, hsol, _, _, _, _, _, _, _, _⟩ := hdat
  obtain ⟨hA_lev, hf_lev⟩ := lowerLevel_poly_eq hc₂ hc_eq hdc0 hdc1 ha0 hsol
  obtain ⟨hA3, hf3⟩ := M3Phi_to_evalM3 hA_M3 hf_M3
  obtain ⟨hA1, hf1⟩ := M1Phi_to_evalM1 hA_M1 hf_M1
  have hbl6' : aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 6 (const7Free R) - const7Free R * pderiv 6 (pivot7Free R)) = 0 := by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.mpr hbl6
  have hbl4' : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 4 (const7Free R) - const7Free R * pderiv 4 (pivot7Free R)) = 0 := by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.mpr hbl4
  obtain ⟨R', κ, c, hGood', hκ, hW1, hW2, hW3, hA1', hA2', hbl12', hbl23'⟩ :=
    middleEdge_affine_realization hGood hc₂ hdc0 hdc1 hA_lev hf_lev hbl6' hbl4' hA3 hf3 hA1 hf1
  have hblind_L12 : aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pderiv 6 (const7Free R' + (C κ * X 5 + C c) * pivot7Free R') * pivot7Free R' -
        (const7Free R' + (C κ * X 5 + C c) * pivot7Free R') * pderiv 6 (pivot7Free R')) = 0 := by
    have hpd : pderiv (6 : Fin 7) (const7Free R' + (C κ * X 5 + C c) * pivot7Free R') =
        pderiv 6 (const7Free R') + (C κ * X 5 + C c) * pderiv 6 (pivot7Free R') := by
      simp [Derivation.leibniz, pderiv_X]
    rw [hpd, map_sub, map_mul, map_mul, map_add, map_add, map_mul, map_mul]
    linear_combination hbl12'
  have hblind_L23 : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pderiv 4 (const7Free R' + (C κ * X 5 + C c) * pivot7Free R') * pivot7Free R' -
        (const7Free R' + (C κ * X 5 + C c) * pivot7Free R') * pderiv 4 (pivot7Free R')) = 0 := by
    have hpd : pderiv (4 : Fin 7) (const7Free R' + (C κ * X 5 + C c) * pivot7Free R') =
        pderiv 4 (const7Free R') + (C κ * X 5 + C c) * pderiv 4 (pivot7Free R') := by
      simp [Derivation.leibniz, pderiv_X]
    rw [hpd, map_sub, map_mul, map_mul, map_add, map_add, map_mul, map_mul]
    linear_combination hbl23'
  exact false_of_middle_edge_affine hGood'.1 hGood'.2.1 hGood'.2.2.1 hGood'.2.2.2 hκ
    hW1 hW2 hW3 hA1' hA2' hblind_L12 hblind_L23

private lemma c0_degreeOf_two_eq_one {c₀ : MvPolynomial (Fin 3) K} {c₀₂ : MvPolynomial (Fin 2) K}
    (hc_eq : c₀ = rename midToRight c₀₂) (hdc1 : c₀₂.degreeOf 1 = 1) :
    c₀.degreeOf 2 = 1 := by
  have hinj : Function.Injective midToRight := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [midToRight] at h ⊢
  rw [hc_eq]
  simpa [midToRight] using (degreeOf_rename_of_injective hinj (1 : Fin 2) (p := c₀₂)).trans hdc1

private theorem false_of_d2_outer_edge_e4 [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hG :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
      let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
      let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      let G : Fin 6 → L := fun k =>
        -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
      G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 4 = 0 ∧ G 5 = 0)
    (hbl5 : aeval (restrictL23 K) (pivot7Free R) * aeval (restrictL23 K) (pderiv 5 (const7Free R)) =
      aeval (restrictL23 K) (const7Free R) * aeval (restrictL23 K) (pderiv 5 (pivot7Free R)))
    (hA_M1 : evalM1PhiCleared c₀₂ (pivot7Free R) ≠ 0)
    (hf_M1 : aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) (pderiv (1 : Fin 2) c₀₂) *
        evalM1PhiCleared c₀₂ (const7Free R) -
      aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K)
        (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂) *
        evalM1PhiCleared c₀₂ (pivot7Free R) = 0) :
    False := by
  obtain ⟨hA1, hf1⟩ := M1Phi_to_evalM1 hA_M1 hf_M1
  have hbl5' : aeval (![X 0, X 1, X 2, X 2, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 5 (const7Free R) - const7Free R * pderiv 5 (pivot7Free R)) = 0 := by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.mpr hbl5
  obtain ⟨A', B', hA'_ne, hA'd, hB'd, hid⟩ :=
    outerEdge_e4_mobius_realization hGood.1 hc₂ hdc0 hdc1 hbl5' hA1 hf1
  have hid' : A' * Polynomial.map (algebraMap K (LevelField K))
      (aeval (![Polynomial.X, (0 : Polynomial K)] : Fin 2 → Polynomial K)
        (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂)) =
    B' * Polynomial.map (algebraMap K (LevelField K))
      (aeval (![Polynomial.X, (0 : Polynomial K)] : Fin 2 → Polynomial K) (pderiv 1 c₀₂)) := by
    rw [poly_map_toUni, poly_map_toUni, update_X_fin2_one_zero]; exact hid
  have hdc0_eq1 : c₀₂.degreeOf 0 = 1 :=
    mobius_of_rational_deg_le_one hc₂ hdc0 hdc1 hA'_ne hA'd hB'd hid'
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨_, _, hgrad, _, _, _, _, _, _, _⟩ := hdat
  let L := LevelField K
  let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
  let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
  let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
  let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  let G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  obtain ⟨hG0, hG1, hG2, hG4, hG5⟩ : G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 4 = 0 ∧ G 5 = 0 := hG
  refine false_of_goodRule_mobius_outerEdge hGood hfac hS₀ hS₀_d0 hc₀
    (c0_degreeOf_two_eq_one hc_eq hdc1) (mul_ne_zero hc₂.ne_zero hrem_ne)
    hc₂ hdc0_eq1 hdc1 hc_eq (dvd_mul_right c₀₂ ς_rem) (Or.inl ⟨G 3, fun k => ?_⟩)
  have hGk : G k = (![0, 0, 0, G 3, 0, 0] : Fin 6 → L) k := by
    fin_cases k
    · exact hG0
    · exact hG1
    · exact hG2
    · rfl
    · exact hG4
    · exact hG5
  change aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) =
    -(a * (![0, 0, 0, G 3, 0, 0] : Fin 6 → L) k)
  rw [← hGk]; exact hgrad k

private theorem false_of_d2_outer_edge_e6 [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hG :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
      let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
      let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      let G : Fin 6 → L := fun k =>
        -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
      G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 = 0 ∧ G 4 = 0)
    (hbl5 : aeval (restrictL12 K) (pivot7Free R) * aeval (restrictL12 K) (pderiv 5 (const7Free R)) =
      aeval (restrictL12 K) (const7Free R) * aeval (restrictL12 K) (pderiv 5 (pivot7Free R)))
    (hA_M3 : evalM3PhiCleared c₀₂ (pivot7Free R) ≠ 0)
    (hf_M3 : aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) (pderiv (1 : Fin 2) c₀₂) *
        evalM3PhiCleared c₀₂ (const7Free R) -
      aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K)
        (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂) *
        evalM3PhiCleared c₀₂ (pivot7Free R) = 0) :
    False := by
  obtain ⟨hA3, hf3⟩ := M3Phi_to_evalM3 hA_M3 hf_M3
  have hbl5' : aeval (![X 0, X 1, X 1, X 3, X 4, X 5, X 6] : Fin 7 → MvPolynomial (Fin 7) K)
      (pivot7Free R * pderiv 5 (const7Free R) - const7Free R * pderiv 5 (pivot7Free R)) = 0 := by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.mpr hbl5
  obtain ⟨A', B', hA'_ne, hA'd, hB'd, hid⟩ :=
    outerEdge_e6_mobius_realization hGood.1 hc₂ hdc0 hdc1 hbl5' hA3 hf3
  have hid' : A' * Polynomial.map (algebraMap K (LevelField K))
      (aeval (![Polynomial.X, (0 : Polynomial K)] : Fin 2 → Polynomial K)
        (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂)) =
    B' * Polynomial.map (algebraMap K (LevelField K))
      (aeval (![Polynomial.X, (0 : Polynomial K)] : Fin 2 → Polynomial K) (pderiv 1 c₀₂)) := by
    rw [poly_map_toUni, poly_map_toUni, update_X_fin2_one_zero]; exact hid
  have hdc0_eq1 : c₀₂.degreeOf 0 = 1 :=
    mobius_of_rational_deg_le_one hc₂ hdc0 hdc1 hA'_ne hA'd hB'd hid'
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨_, _, hgrad, _, _, _, _, _, _, _⟩ := hdat
  let L := LevelField K
  let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
  let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
  let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
  let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  let G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  obtain ⟨hG0, hG1, hG2, hG3, hG4⟩ : G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 = 0 ∧ G 4 = 0 := hG
  refine false_of_goodRule_mobius_outerEdge hGood hfac hS₀ hS₀_d0 hc₀
    (c0_degreeOf_two_eq_one hc_eq hdc1) (mul_ne_zero hc₂.ne_zero hrem_ne)
    hc₂ hdc0_eq1 hdc1 hc_eq (dvd_mul_right c₀₂ ς_rem) (Or.inr ⟨G 5, fun k => ?_⟩)
  have hGk : G k = (![0, 0, 0, 0, 0, G 5] : Fin 6 → L) k := by
    fin_cases k
    · exact hG0
    · exact hG1
    · exact hG2
    · exact hG3
    · exact hG4
    · rfl
  change aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) =
    -(a * (![0, 0, 0, 0, 0, G 5] : Fin 6 → L) k)
  rw [← hGk]; exact hgrad k

/-! ## Section 5: Master 6-case exclusion theorem -/

/-- **Master case-exclusion bridge for nonconstant-exit D2**:
Consumes the exact factorization data from `unpack_d2_moving` and the exact 6-case disjunction
from `d2_moving_firstOrder_table_of_factorization` (Theorem 9.3), and derives `False`. -/
theorem false_of_d2_firstOrder_cases [CharZero K] [IsAlgClosed K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d0 : S₀.degreeOf 0 = 1) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc0_le : c₀₂.degreeOf 0 ≤ 2) (hdc1 : c₀₂.degreeOf 1 = 1)
    (hrem_ne : ς_rem ≠ 0)
    (hrep : c₀₂ ∣ ς_rem → c₀₂.degreeOf 0 = 1 ∧
      ∃ M₂ : MvPolynomial (Fin 2) K, M₂ ≠ 0 ∧ M₂.degreeOf 0 ≤ 1 ∧ M₂.degreeOf 1 ≤ 1 ∧
        levelPoly R = rename embLeft (rename midToLeft M₂) *
          (rename embMid c₀₂) ^ 2 * rename embRight (rename midToRight c₀₂))
    (hcases :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
      let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
      let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      let G : Fin 6 → L := fun k =>
        -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
      let A := pivot7Free R
      let B := const7Free R
      let γ₂ := pderiv (1 : Fin 2) c₀₂
      let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
      -- Case 1: Right mixed
      (G 0 = 0 ∧ G 1 ≠ 0 ∧ G 2 = -G 1 ∧ G 3 ≠ 0 ∧ G 4 = 0 ∧ G 5 ≠ 0) ∨
      -- Case 2: Left mixed
      (G 0 ≠ 0 ∧ G 1 = -G 0 ∧ G 2 = 0 ∧ G 3 ≠ 0 ∧ G 4 = 0 ∧ G 5 ≠ 0) ∨
      -- Case 3: Pure level-2
      (G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 ≠ 0 ∧ G 5 ≠ 0) ∨
      -- Case 4: Middle edge
      (G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 = 0 ∧ G 4 ≠ 0 ∧ G 5 = 0 ∧
        aeval (restrictL12 K) A * aeval (restrictL12 K) (pderiv 6 B) =
          aeval (restrictL12 K) B * aeval (restrictL12 K) (pderiv 6 A) ∧
        aeval (restrictL23 K) A * aeval (restrictL23 K) (pderiv 4 B) =
          aeval (restrictL23 K) B * aeval (restrictL23 K) (pderiv 4 A) ∧
        evalM3PhiCleared c₀₂ A ≠ 0 ∧
        aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂ * evalM3PhiCleared c₀₂ B -
          aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM3PhiCleared c₀₂ A = 0 ∧
        evalM1PhiCleared c₀₂ A ≠ 0 ∧
        aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂ * evalM1PhiCleared c₀₂ B -
          aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM1PhiCleared c₀₂ A = 0) ∨
      -- Case 5: Outer edge `e₄`
      (G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 ≠ 0 ∧ G 4 = 0 ∧ G 5 = 0 ∧
        aeval (restrictL23 K) A * aeval (restrictL23 K) (pderiv 5 B) =
          aeval (restrictL23 K) B * aeval (restrictL23 K) (pderiv 5 A) ∧
        evalM1PhiCleared c₀₂ A ≠ 0 ∧
        aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂ * evalM1PhiCleared c₀₂ B -
          aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM1PhiCleared c₀₂ A = 0) ∨
      -- Case 6: Outer edge `e₆`
      (G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 = 0 ∧ G 4 = 0 ∧ G 5 ≠ 0 ∧
        aeval (restrictL12 K) A * aeval (restrictL12 K) (pderiv 5 B) =
          aeval (restrictL12 K) B * aeval (restrictL12 K) (pderiv 5 A) ∧
        evalM3PhiCleared c₀₂ A ≠ 0 ∧
        aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂ * evalM3PhiCleared c₀₂ B -
          aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM3PhiCleared c₀₂ A = 0)) :
    False := by
  have _ := hdc0_le
  let L := LevelField K
  let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
  let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
  let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
  let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
  let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  let G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha0, hsol, hgrad, _, _, _, _, _, _, _⟩ := hdat
  have ha0_m : MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) ≠ 0 := by
    rwa [eval_map_eq_aeval]
  have hsol_m : MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (const7Free R)) +
      y * MvPolynomial.eval (lowerLevel7 x p q) (MvPolynomial.map (algebraMap K L) (pivot7Free R)) = 0 := by
    rw [eval_map_eq_aeval, eval_map_eq_aeval]; exact hsol
  rcases hcases with
    ⟨hG0, hG1, hG2, hG3, hG4, hG5⟩ |
    ⟨hG0, hG1, hG2, hG3, hG4, hG5⟩ |
    hPure |
    ⟨_, _, _, _, _, _, hbl6, hbl4, hA3, hf3, hA1, hf1⟩ |
    ⟨hG0, hG1, hG2, _, hG4, hG5, hbl5, hA1, hf1⟩ |
    ⟨hG0, hG1, hG2, hG3, hG4, _, hbl5, hA3, hf3⟩
  · -- Case 1: Right mixed
    refine false_of_mixed_lowerGrad_right hGood.1 hGood.2.2.2 hG1 hG3 hG5 ha0_m hsol_m fun k => ?_
    rw [eval_map_eq_aeval, eval_map_eq_aeval, eval_map_eq_aeval, hgrad k]
    have hGk : G k = (![0, G 1, -G 1, G 3, 0, G 5] : Fin 6 → L) k := by
      fin_cases k
      · exact hG0
      · rfl
      · exact hG2
      · rfl
      · exact hG4
      · rfl
    change -(a * G k) = -(a * (![0, G 1, -G 1, G 3, 0, G 5] : Fin 6 → L) k)
    rw [hGk]
  · -- Case 2: Left mixed
    refine false_of_mixed_lowerGrad_left hGood.1 hGood.2.1 hGood.2.2.1 hGood.2.2.2 hG0 hG3 hG5
      ha0_m hsol_m fun k => ?_
    rw [eval_map_eq_aeval, eval_map_eq_aeval, eval_map_eq_aeval, hgrad k]
    have hGk : G k = (![G 0, -G 0, 0, G 3, 0, G 5] : Fin 6 → L) k := by
      fin_cases k
      · rfl
      · exact hG1
      · exact hG2
      · rfl
      · exact hG4
      · rfl
    change -(a * G k) = -(a * (![G 0, -G 0, 0, G 3, 0, G 5] : Fin 6 → L) k)
    rw [hGk]
  · -- Case 3: Pure level-2 (simple vs repeated)
    by_cases hdvd : c₀₂ ∣ ς_rem
    · obtain ⟨hdc0_eq1, M₂, hM₂_ne, hM₂_d0, hM₂_d1, hfac_rep⟩ := hrep hdvd
      exact false_of_d2_pure_repeated hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
        hdc0_eq1 hM₂_ne hM₂_d0 hM₂_d1 hfac_rep hPure
    · exact false_of_d2_pure_simple hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hdvd hPure
  · -- Case 4: Middle edge
    exact false_of_d2_middle_edge hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
      hbl6 hbl4 hA3 hf3 hA1 hf1
  · -- Case 5: Outer edge `e₄`
    exact false_of_d2_outer_edge_e4 hGood hfac hS₀ hS₀_d0 hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
      ⟨hG0, hG1, hG2, hG4, hG5⟩ hbl5 hA1 hf1
  · -- Case 6: Outer edge `e₆`
    exact false_of_d2_outer_edge_e6 hGood hfac hS₀ hS₀_d0 hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
      ⟨hG0, hG1, hG2, hG3, hG4⟩ hbl5 hA3 hf3

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
