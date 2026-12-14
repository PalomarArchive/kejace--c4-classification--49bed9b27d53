module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD2FirstOrderBlind

/-!
# Unconditional Nonconstant-Exit D2 First-Order Table (`docs/conjectures/o2-rds-astra.md` §9)

This module builds on `CubeTypeO2ResidualD2FirstOrderBlind.lean` (Theorems 105.1/105.2, Lemma 12.1,
Theorem 106.1, Theorem 3.1, Corollary 4.1, and Lemma 9.1) to formalize the remaining algebraic
steps leading to **Theorem 9.3** (the unconditional nonconstant-exit D2 first-order table and its
blindness/regularity consequences):

1. **Lemma 94.3 (`lemma943_of_h3_b1`, `lemma943_cleared_of_h3_b1`, `lemma943_cleared_of_h1_b1`)**:
   Under `(H3)(b1)`, `f = ψ(X₅)` at generic points of `M₃^φ = {X₁ = X₂, X₅ = X₆, X₄ = ψ(X₁)}`
   with nonzero pivot `A|_{M₃^φ} ≠ 0`, together with its cleared polynomial form and its
   `Symmetry.gen 2` mirror `(H1)`.
2. **Proposition 107.4(1) (`prop1074_1_of_h3_b1`)**:
   Under `(H3)(b1)` and `∂₅(f|_{L₁₂}) ≠ 0`, `A ≠ 0` and `f = ψ(X₅)` on
   `N⁽¹⁾ = {X₁ = X₂, X₄ = ψ(X₁)}`.
3. **Proposition 125.2 (`prop1252_of_h3_b1`, `prop1252_of_h1_b1`)**:
   Under `(H3)(b1)`, `∂₅ f = 0 ∨ ∂₆ f = 0` on `L₁₂ = {X₁ = X₂}` (as cleared polynomial identities);
   mirror under `(H1)(b1)`: `∂₄ f = 0 ∨ ∂₅ f = 0` on `L₂₃ = {X₂ = X₃}`.
4. **Proposition 100.1 + Lemma 9.2 (`lemma92_of_h3_b1`, `lemma92_of_h1_b1`)**:
   One-sided transport via dual-number perturbations at the partially symmetric family:
   under `(H3)(b1)`, `G 0 = 0`, `G 2 ≠ 0 → G 3 ≠ 0`, `G 2 = 0 → G 3 * G 5 = 0`, and `G 4 * G 5 = 0`;
   mirror under `(H1)(b1)`: `G 2 = 0`, `G 0 ≠ 0 → G 5 ≠ 0`, `G 0 = 0 → G 3 * G 5 = 0`, and
   `G 3 * G 4 = 0`.
5. **Theorem 9.3 (`d2_moving_firstOrder_table_of_factorization`, `d2_moving_firstOrder_table`)**:
   Every nonconstant-exit D2 `GoodRule R` falls into one of the six exact cases:
   right mixed, left mixed, pure level-2, middle edge (with `L₁₂`/`L₂₃` blindness and `(H3)`/`(H1)`),
   outer edge `e₄` (with `L₂₃` blindness and `(H1)`), or outer edge `e₆` (with `L₁₂` blindness and
   `(H3)`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace IntegrableSystems.CubeType.O2ResidualD2Moving

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualFrame
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1DirectBridge
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.CornerReversal

noncomputable section

/-! ## Section 1: Lemma 94.3 and `L₁₂` / `L₂₃` reversal transport helpers -/

section Lemma943AndHelpers

variable {K : Type*} [Field K]

/-- Coordinate equivalence `Fin 7 ≃ Fin 7` intertwining `restrictL12` and `restrictL23` under `rev7`. -/
def revL : Fin 7 ≃ Fin 7 where
  toFun := ![0, 3, 1, 2, 6, 5, 4]
  invFun := ![0, 2, 3, 1, 6, 5, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem aeval_restrictL12_rename_rev7 (P : MvPolynomial (Fin 7) K) :
    aeval (restrictL12 K) (rename rev7 P) = rename revL (aeval (restrictL23 K) P) := by
  rw [aeval_rename, rename_eq_aeval_X, aeval_comp_aeval]
  apply congrArg (fun v => aeval v _)
  funext i; fin_cases i <;> simp [restrictL12, restrictL23, rev7, revL]

/-- Generic point of `N⁽¹⁾ = {X₁ = X₂, X₄ = ψ(X₁)}` in `RatField 5 K` (variables `(x, p, z, v, u)`). -/
def ptN1 (c₀₂ : MvPolynomial (Fin 2) K) : Fin 7 → RatField 5 K :=
  let e := ratEmb 5 K
  ![e (X 0), e (X 1), e (X 1), e (X 2), psiVal c₀₂ (e (X 1)), e (X 3), e (X 4)]

/-- Generic point of `L₁₂ = {X₁ = X₂}` in `RatField 6 K` (variables `(x, p, z, q, v, u)`). -/
def ptL12 (K : Type*) [Field K] : Fin 7 → RatField 6 K :=
  let e := ratEmb 6 K
  ![e (X 0), e (X 1), e (X 1), e (X 2), e (X 3), e (X 4), e (X 5)]

/-- **Lemma 94.3 (`o2-jet-tower.md` §94.3)**: Under `(H3)(b1)` for a nonconstant-exit D2 `GoodRule R`,
`A(ptM3Phi c₀₂) ≠ 0` and `B(ptM3Phi c₀₂) + ψ(X 3) * A(ptM3Phi c₀₂) = 0` in `RatField 4 K`. -/
theorem lemma943_of_h3_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hb1 : H3b1 R) :
    aeval (ptM3Phi c₀₂) (pivot7Free R) ≠ 0 ∧
    aeval (ptM3Phi c₀₂) (const7Free R) +
      psiVal c₀₂ (ratEmb 4 K (X 3)) * aeval (ptM3Phi c₀₂) (pivot7Free R) = 0 := by
  have hA_M3phi : aeval (ptM3Phi c₀₂) (pivot7Free R) ≠ 0 :=
    h3_a_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1
  refine ⟨hA_M3phi, ?_⟩
  set A := pivot7Free R
  set B := const7Free R
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, _, _, _, _, _, _, _, _, _⟩ := hdat
  obtain ⟨hγ_ne, hγ1, _, _, _⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  let e := ratEmb 5 K
  let x : RatField 5 K := e (X 0); let p : RatField 5 K := e (X 1)
  let z : RatField 5 K := e (X 2); let q : RatField 5 K := e (X 3); let r : RatField 5 K := e (X 4)
  have hA_low5 : aeval (lowerLevel7 x p q) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (lowerLevel7 x p q)
      ![X 0, X 1, X 1, X 1, X 3, X 3, X 3] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 2, X 2] (fun k => by fin_cases k <;> simp)
  have hA_M3 : aeval (ptM3 K) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (ptM3 K)
      ![X 0, X 1, X 1, X 2, X 3, X 4, X 4] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 2, X 2] (fun k => by fin_cases k <;> simp)
  let s : RatField 5 K := -aeval (ptM3 K) B / aeval (ptM3 K) A
  have hA_up4 : aeval (lowerLevel7 z r s) A ≠ 0 :=
    h3_b2_of_h3_b1 hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1
  have hγq : evalUni (pderiv (1 : Fin 2) c₀₂) q ≠ 0 :=
    aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 3) (by simp [q, e, ratPDeriv_X]) hγ1 hγ_ne
  have hγs : evalUni (pderiv (1 : Fin 2) c₀₂) s ≠ 0 := by
    rcases hb1 with h0 | h2
    · exact aeval_uni_ne_zero_of_ratPDeriv_ne_zero h0 hγ1 hγ_ne
    · exact aeval_uni_ne_zero_of_ratPDeriv_ne_zero h2 hγ1 hγ_ne
  have hsol_low5 := lowerLevel7_sol_psi hGood.1 hfac hc_eq hdc1 x p q hγq
  have hsol_up4 := lowerLevel7_sol_psi hGood.1 hfac hc_eq hdc1 z r s hγs
  let z0 : Fin 11 → RatField 5 K := ![x, p, p, p, z, q, q, r, q, r, r]
  have hz0 : z0 ∘ lowerFaceMap 0 = lowerLevel7 x p q := by funext i; fin_cases i <;> rfl
  have hz1 : z0 ∘ lowerFaceMap 1 = ptM3 K := by funext i; fin_cases i <;> rfl
  have hz2 : z0 ∘ lowerFaceMap 2 = ptM3 K := by funext i; fin_cases i <;> rfl
  have hz3 : z0 ∘ lowerFaceMap 3 = ptM3 K := by funext i; fin_cases i <;> rfl
  have hA_lo : ∀ ℓ : Fin 4, aeval (z0 ∘ lowerFaceMap ℓ) A ≠ 0 := fun ℓ => by
    fin_cases ℓ
    · simpa only [Fin.reduceFinMk, hz0] using hA_low5
    · simpa only [Fin.reduceFinMk, hz1] using hA_M3
    · simpa only [Fin.reduceFinMk, hz2] using hA_M3
    · simpa only [Fin.reduceFinMk, hz3] using hA_M3
  have hcr := cross_identity_field hGood.1 h7 hGood.2.2.2 z0 hA_lo 0 3
  have hy0 : -aeval (z0 ∘ lowerFaceMap 0) B / aeval (z0 ∘ lowerFaceMap 0) A = psiVal c₀₂ q := by
    rw [hz0, div_eq_iff hA_low5]; linear_combination -hsol_low5
  have hy1 : -aeval (z0 ∘ lowerFaceMap 1) B / aeval (z0 ∘ lowerFaceMap 1) A = s := by rw [hz1]
  have hy2 : -aeval (z0 ∘ lowerFaceMap 2) B / aeval (z0 ∘ lowerFaceMap 2) A = s := by rw [hz2]
  have hy3 : -aeval (z0 ∘ lowerFaceMap 3) B / aeval (z0 ∘ lowerFaceMap 3) A = s := by rw [hz3]
  let ν : Fin 7 → RatField 5 K := ![p, q, q, r, psiVal c₀₂ q, s, s]
  have hup0 : upVec z0 (fun ℓ => -aeval (z0 ∘ lowerFaceMap ℓ) B / aeval (z0 ∘ lowerFaceMap ℓ) A) 0 = ν := by
    funext i; fin_cases i <;> simp [upVec, z0, ν, hy0, hy1, hy2, hy3]
  have hup3 : upVec z0 (fun ℓ => -aeval (z0 ∘ lowerFaceMap ℓ) B / aeval (z0 ∘ lowerFaceMap ℓ) A) 3 =
      lowerLevel7 z r s := by
    funext i; fin_cases i <;> simp [upVec, z0, lowerLevel7, hy1, hy2, hy3]
  dsimp only at hcr; rw [hup0, hup3] at hcr
  have hsol_ν : aeval ν B + psiVal c₀₂ s * aeval ν A = 0 := by
    have hmul : aeval (lowerLevel7 z r s) A * (aeval ν B + psiVal c₀₂ s * aeval ν A) = 0 := by
      linear_combination -hcr + aeval ν A * hsol_up4
    exact (mul_eq_zero.mp hmul).resolve_left hA_up4
  let u4 : Fin 4 → RatField 5 K := ![p, q, r, s]
  have hu4_inj : Function.Injective (aeval u4 : MvPolynomial (Fin 4) K →ₐ[K] RatField 5 K) := by
    have hfrom : ∀ w : Fin 5, w ≠ 1 → w ≠ 3 → w ≠ 4 → ratPDeriv w s ≠ 0 →
        Function.Injective (aeval u4 : MvPolynomial (Fin 4) K →ₐ[K] RatField 5 K) := by
      intro w hw1 hw3 hw4 hws
      refine aeval_injective_of_jacDet_ne_zero u4 ![1, 3, 4, w] ?_
      have htri : Matrix.IsLowerTriangular
          (Matrix.of fun k j : Fin 4 => ratPDeriv ((![1, 3, 4, w] : Fin 4 → Fin 5) j) (u4 k)) := by
        dsimp only [u4]; generalize s = s'
        intro k j hkj; simp only [Matrix.of_apply]
        fin_cases k <;> fin_cases j <;>
          first | exact absurd hkj (by decide) | simp [p, q, r, e, ratPDeriv_X, hw1, hw3, hw4,
            hw1.symm, hw3.symm, hw4.symm]
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_four]
      simp only [Matrix.of_apply, u4, p, q, r, e, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
      exact hws
    rcases hb1 with h0 | h2
    · exact hfrom 0 (by decide) (by decide) (by decide) h0
    · exact hfrom 2 (by decide) (by decide) (by decide) h2
  let φ45 := fracLiftOfInj u4 hu4_inj
  have hφ45_ν : ∀ P : MvPolynomial (Fin 7) K, φ45 (aeval (ptM3Phi c₀₂) P) = aeval ν P := fun P => by
    have hh : φ45.comp (aeval (ptM3Phi c₀₂)).toRingHom =
        (aeval ν : MvPolynomial (Fin 7) K →ₐ[K] RatField 5 K).toRingHom := by
      dsimp only [φ45]
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact fracLiftOfInj_algebraMap_K _ _ c
      · intro k
        fin_cases k
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
            ptM3Phi, ν, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          exact fracLiftOfInj_psiVal u4 hu4_inj c₀₂ 1
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
    exact RingHom.congr_fun hh P
  have hφ45_psi : φ45 (psiVal c₀₂ (ratEmb 4 K (X 3))) = psiVal c₀₂ s :=
    fracLiftOfInj_psiVal u4 hu4_inj c₀₂ 3
  apply φ45.injective
  rw [map_zero, map_add, map_mul, hφ45_ν, hφ45_ν, hφ45_psi]
  exact hsol_ν

/-- Cleared polynomial form of **Lemma 94.3** (`(H3)`):
with `c₀₂ = X 1 * γ₂ + δ₂` (so `ψ = -δ₂ / γ₂`), `evalM3PhiCleared c₀₂ A ≠ 0` and
`aeval ![X 3, 0] γ₂ * evalM3PhiCleared c₀₂ B - aeval ![X 3, 0] δ₂ * evalM3PhiCleared c₀₂ A = 0`. -/
theorem lemma943_cleared_of_h3_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hb1 : H3b1 R) :
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    evalM3PhiCleared c₀₂ (pivot7Free R) ≠ 0 ∧
    aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂ * evalM3PhiCleared c₀₂ (const7Free R) -
      aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM3PhiCleared c₀₂ (pivot7Free R) = 0 := by
  intro γ₂ δ₂
  obtain ⟨hA_ne, hsol⟩ := lemma943_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1
  obtain ⟨hγ_ne, hγ1, _, _, _⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  have hγX1 : evalUni γ₂ (ratEmb 4 K (X 1)) ≠ 0 :=
    aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 1) (by simp [ratPDeriv_X]) hγ1 hγ_ne
  have hγX3 : evalUni γ₂ (ratEmb 4 K (X 3)) ≠ 0 :=
    aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 3) (by simp [ratPDeriv_X]) hγ1 hγ_ne
  have hclA := ratEmb_evalM3PhiCleared (c₀₂ := c₀₂) (polyMA_pivot7Free hGood.1 4) hγX1
  have hclB := ratEmb_evalM3PhiCleared (c₀₂ := c₀₂) (polyMA_const7Free hGood.1 4) hγX1
  refine ⟨fun h0 => mul_ne_zero hγX1 hA_ne (by rw [← hclA, h0, map_zero]), ?_⟩
  apply ratEmb_injective 4
  have hγ3 : ratEmb 4 K (aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂) =
      evalUni γ₂ (ratEmb 4 K (X 3)) := by
    rw [ratEmb_aeval]; dsimp only [evalUni]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp
  have hδ3 : ratEmb 4 K (aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂) =
      evalUni δ₂ (ratEmb 4 K (X 3)) := by
    rw [ratEmb_aeval]; dsimp only [evalUni]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp
  rw [map_zero, map_sub, map_mul, map_mul, hclA, hclB, hγ3, hδ3]
  dsimp only [psiVal] at hsol
  have h1 := congrArg (fun t => evalUni γ₂ (ratEmb 4 K (X 1)) * (evalUni γ₂ (ratEmb 4 K (X 3)) * t)) hsol
  rw [mul_zero, mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hγX3] at h1
  linear_combination h1

/-- Mirrored cleared polynomial form of **Lemma 94.3** (`(H1)`) via `Symmetry.gen 2`. -/
theorem lemma943_cleared_of_h1_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hb1 : H1b1 R) :
    let γ₂ := pderiv (1 : Fin 2) c₀₂
    let δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    evalM1PhiCleared c₀₂ (pivot7Free R) ≠ 0 ∧
    aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂ * evalM1PhiCleared c₀₂ (const7Free R) -
      aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM1PhiCleared c₀₂ (pivot7Free R) = 0 := by
  have hb1' : H3b1 (rename (Symmetry.gen 2) R) := (h3b1_rename_gen2_iff hGood.1).mpr hb1
  have hres := lemma943_cleared_of_h3_b1 (goodRule_rename_gen2 hGood)
    ((levelPoly_rename_gen2 R).trans hfac) hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1'
  rwa [pivot7Free_rename_gen2 hGood.1, const7Free_rename_gen2 hGood.1,
    evalM3PhiCleared_rename_rev7, evalM3PhiCleared_rename_rev7] at hres

end Lemma943AndHelpers

/-! ## Section 2: Proposition 107.4(1) and Proposition 125.2 -/

section Prop1074And1252

variable {K : Type*} [Field K]

/-- **Proposition 107.4(1) (`o2-jet-tower.md` §107.4)**:
Under `(H3)(b1)` and `∂₅(f|_{L₁₂}) ≠ 0` (i.e., `ratPDeriv 4 (-B(ptL12)/A(ptL12)) ≠ 0`),
on `N⁽¹⁾ = {X₁ = X₂, X₄ = ψ(X₁)}` we have `A(ptN1 c₀₂) ≠ 0` and
`B(ptN1 c₀₂) + ψ(X 3) * A(ptN1 c₀₂) = 0`. -/
theorem prop1074_1_of_h3_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hb1 : H3b1 R)
    (hc5 : ratPDeriv 4 (-aeval (ptL12 K) (const7Free R) / aeval (ptL12 K) (pivot7Free R)) ≠ 0) :
    aeval (ptN1 c₀₂) (pivot7Free R) ≠ 0 ∧
    aeval (ptN1 c₀₂) (const7Free R) +
      psiVal c₀₂ (ratEmb 5 K (X 3)) * aeval (ptN1 c₀₂) (pivot7Free R) = 0 := by
  set A := pivot7Free R
  set B := const7Free R
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, _, _, _, _, _, _, _, _, _⟩ := hdat
  obtain ⟨hγ_ne, hγ1, _, _, _⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  obtain ⟨hA_M3phi, hsol_M3phi⟩ := lemma943_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1
  -- First show `A(ptN1 c₀₂) ≠ 0` by specializing `X 4 ↦ X 3` to `M₃^φ` where `evalM3PhiCleared A ≠ 0`!
  have hA_N1 : aeval (ptN1 c₀₂) A ≠ 0 := by
    obtain ⟨hA_cl, _⟩ := lemma943_cleared_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1
    intro h0
    set γ₂ := pderiv (1 : Fin 2) c₀₂
    set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    obtain ⟨hA_dec, hA4_d, hA0_d⟩ := affine_decomp_var (4 : Fin 7) (polyMA_pivot7Free hGood.1 4)
    let pN1_0 : Fin 7 → MvPolynomial (Fin 5) K := ![X 0, X 1, X 1, X 2, 0, X 3, X 4]
    set Acl5 : MvPolynomial (Fin 5) K :=
      aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 5) K) γ₂ *
        aeval pN1_0 (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) A) -
      aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 5) K) δ₂ * aeval pN1_0 (pderiv 4 A)
    have hγ1_5 : evalUni γ₂ (ratEmb 5 K (X 1)) ≠ 0 :=
      aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 1) (by simp [ratPDeriv_X]) hγ1 hγ_ne
    have hAcl5_0 : Acl5 = 0 := by
      apply ratEmb_injective 5
      rw [map_zero]
      have h1 : aeval (ptN1 c₀₂) (pderiv 4 A) = ratEmb 5 K (aeval pN1_0 (pderiv 4 A)) := by
        rw [ratAeval_eq_of_deg0 hA4_d (f := ptN1 c₀₂)
          (g := fun j => ratEmb 5 K (pN1_0 j)) (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [ptN1, pN1_0]),
          ratEmb_aeval]
      have h2 : aeval (ptN1 c₀₂) (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) A) =
          ratEmb 5 K (aeval pN1_0 (aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) A)) := by
        rw [ratAeval_eq_of_deg0 hA0_d (f := ptN1 c₀₂)
          (g := fun j => ratEmb 5 K (pN1_0 j)) (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [ptN1, pN1_0]),
          ratEmb_aeval]
      have hγ_emb : ratEmb 5 K (aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 5) K) γ₂) =
          evalUni γ₂ (ratEmb 5 K (X 1)) := by
        rw [ratEmb_aeval]; dsimp only [evalUni]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp
      have hδ_emb : ratEmb 5 K (aeval (![X 1, 0] : Fin 2 → MvPolynomial (Fin 5) K) δ₂) =
          evalUni δ₂ (ratEmb 5 K (X 1)) := by
        rw [ratEmb_aeval]; dsimp only [evalUni]; apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp
      dsimp only [Acl5]
      rw [map_sub, map_mul, map_mul, hγ_emb, hδ_emb, ← h1, ← h2]
      have hA_dec' : A = X 4 * pderiv 4 A + aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) A := hA_dec
      rw [hA_dec', map_add, map_mul, aeval_X] at h0
      change psiVal c₀₂ (ratEmb 5 K (X 1)) * aeval (ptN1 c₀₂) (pderiv 4 A) +
        aeval (ptN1 c₀₂) (aeval (update X 4 0) A) = 0 at h0
      dsimp only [psiVal] at h0
      have hmul := congrArg (evalUni γ₂ (ratEmb 5 K (X 1)) * ·) h0
      rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hγ1_5] at hmul
      linear_combination hmul
    -- Specializing `Acl5` via `![X 0, X 1, X 2, X 3, X 3] : Fin 5 → MvPolynomial (Fin 4) K` gives `evalM3PhiCleared c₀₂ A`!
    have hspec := congrArg (aeval (![X 0, X 1, X 2, X 3, X 3] : Fin 5 → MvPolynomial (Fin 4) K)) hAcl5_0
    rw [map_zero] at hspec
    apply hA_cl
    rw [← hspec]
    dsimp only [Acl5, evalM3PhiCleared]
    rw [map_sub, map_mul, map_mul,
      aeval_comp_aeval (P := γ₂), aeval_comp_aeval (P := aeval (update (X : Fin 7 → MvPolynomial (Fin 7) K) 4 0) A),
      aeval_comp_aeval (P := δ₂), aeval_comp_aeval (P := pderiv 4 A)]
    have hv1 : (fun i : Fin 2 => aeval (![X 0, X 1, X 2, X 3, X 3] : Fin 5 → MvPolynomial (Fin 4) K)
        ((![X 1, 0] : Fin 2 → MvPolynomial (Fin 5) K) i)) = ![X 1, 0] := by funext i; fin_cases i <;> simp
    have hv2 : (fun i : Fin 7 => aeval (![X 0, X 1, X 2, X 3, X 3] : Fin 5 → MvPolynomial (Fin 4) K)
        (pN1_0 i)) = ![X 0, X 1, X 1, X 2, 0, X 3, X 3] := by funext i; fin_cases i <;> simp [pN1_0]
    rw [hv1, hv2]
  refine ⟨hA_N1, ?_⟩
  -- Family `𝔎₁` in `RatField 6 K` with `(x, p, z, q, v, u)` = `(X 0, X 1, X 2, X 3, X 4, X 5)`!
  let e := ratEmb 6 K
  let x : RatField 6 K := e (X 0); let p : RatField 6 K := e (X 1); let z : RatField 6 K := e (X 2)
  let q : RatField 6 K := e (X 3); let v : RatField 6 K := e (X 4); let u : RatField 6 K := e (X 5)
  let z11 : Fin 11 → RatField 6 K := ![x, p, p, p, z, q, q, v, q, u, u]
  have hA_lo0 : aeval (z11 ∘ lowerFaceMap 0) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (z11 ∘ lowerFaceMap 0)
      ![X 0, X 1, X 1, X 1, X 3, X 3, X 3] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 2, X 2, X 2] (fun k => by fin_cases k <;> simp)
  have hA_L12 : aeval (ptL12 K) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (ptL12 K)
      ![X 0, X 1, X 1, X 2, X 3, X 4, X 5] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 2, X 2, X 2] (fun k => by fin_cases k <;> simp)
  have hA_lo3 : aeval (z11 ∘ lowerFaceMap 3) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (z11 ∘ lowerFaceMap 3)
      ![X 0, X 1, X 1, X 2, X 3, X 5, X 5] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 2, X 2, X 2] (fun k => by fin_cases k <;> simp)
  have hlo1_eq : z11 ∘ lowerFaceMap 1 = ptL12 K := by funext i; fin_cases i <;> rfl
  have hlo2_eq : z11 ∘ lowerFaceMap 2 = ptL12 K := by funext i; fin_cases i <;> rfl
  have hA_lo : ∀ ℓ : Fin 4, aeval (z11 ∘ lowerFaceMap ℓ) A ≠ 0 := fun ℓ => by
    fin_cases ℓ
    · exact hA_lo0
    · simpa only [Fin.reduceFinMk, hlo1_eq] using hA_L12
    · simpa only [Fin.reduceFinMk, hlo2_eq] using hA_L12
    · exact hA_lo3
  let y : Fin 4 → RatField 6 K := fun ℓ => -aeval (z11 ∘ lowerFaceMap ℓ) B / aeval (z11 ∘ lowerFaceMap ℓ) A
  have hγq : evalUni (pderiv (1 : Fin 2) c₀₂) q ≠ 0 :=
    aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 3) (by simp [q, e, ratPDeriv_X]) hγ1 hγ_ne
  have hy0 : y 0 = psiVal c₀₂ q := by
    dsimp only [y]; rw [div_eq_iff (hA_lo 0)]
    have hsol0 := lowerLevel7_sol_psi hGood.1 hfac hc_eq hdc1 x p q hγq
    have hcomp : z11 ∘ lowerFaceMap 0 = lowerLevel7 x p q := by funext i; fin_cases i <;> rfl
    rw [hcomp]; linear_combination -hsol0
  set ω₁ : RatField 6 K := -aeval (ptL12 K) B / aeval (ptL12 K) A
  have hy1 : y 1 = ω₁ := by dsimp only [y, ω₁]; rw [hlo1_eq]
  have hy2 : y 2 = ω₁ := by dsimp only [y, ω₁]; rw [hlo2_eq]
  set r' : RatField 6 K := y 3
  -- `r'` is free of `v` (= var 4) and depends on `w ∈ {0, 2}` (from `hb1`)!
  have hr'_free4 : ratPDeriv 4 r' = 0 := by
    dsimp only [r', y]
    rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_lo 3), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
    have h0 : ∀ P : MvPolynomial (Fin 7) K,
        ∑ k : Fin 7, aeval (z11 ∘ lowerFaceMap 3) (pderiv k P) * ratPDeriv 4 ((z11 ∘ lowerFaceMap 3) k) = 0 := fun P =>
      Finset.sum_eq_zero fun k _ => by fin_cases k <;> simp [z11, lowerFaceMap, x, p, z, q, v, u, e, ratPDeriv_X]
    rw [h0, h0]; ring
  have hr'_dep : ∃ w : Fin 6, (w = 0 ∨ w = 2) ∧ ratPDeriv w r' ≠ 0 := by
    -- Lift `ptM3 K` from `RatField 5 K` to `RatField 6 K` via `![0, 1, 2, 3, 5] : Fin 5 → Fin 6`!
    let emb56 : Fin 5 → Fin 6 := ![0, 1, 2, 3, 5]
    have hemb_inj : Function.Injective emb56 := by decide
    have h56_inj : Function.Injective (aeval (fun i : Fin 5 => e (X (emb56 i))) :
        MvPolynomial (Fin 5) K →ₐ[K] RatField 6 K) := by
      intro P Q hPQ
      have hren : ∀ P : MvPolynomial (Fin 5) K, aeval (fun i : Fin 5 => e (X (emb56 i))) P = e (rename emb56 P) := fun P => by
        rw [rename_eq_aeval_X, ratEmb_aeval]; rfl
      rw [hren, hren] at hPQ; exact rename_injective _ hemb_inj (ratEmb_injective 6 hPQ)
    let φ56 := fracLiftOfInj (fun i : Fin 5 => e (X (emb56 i))) h56_inj
    have hφ_pt : ∀ P : MvPolynomial (Fin 7) K, φ56 (aeval (ptM3 K) P) = aeval (z11 ∘ lowerFaceMap 3) P := fun P => by
      have hh : φ56.comp (aeval (ptM3 K)).toRingHom =
          (aeval (z11 ∘ lowerFaceMap 3) : MvPolynomial (Fin 7) K →ₐ[K] RatField 6 K).toRingHom := by
        dsimp only [φ56]
        apply MvPolynomial.ringHom_ext
        · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact fracLiftOfInj_algebraMap_K _ _ c
        · intro j; fin_cases j <;> simp [ptM3, fracLiftOfInj_algebraMap, emb56, z11, lowerFaceMap, x, p, z, q, u, e]
      exact RingHom.congr_fun hh P
    have hA_M3 : aeval (ptM3 K) A ≠ 0 :=
      aeval_pivot_ne_zero_of_contains_level ha_ne (ptM3 K)
        ![X 0, X 1, X 1, X 2, X 3, X 4, X 4] (fun k => by fin_cases k <;> rfl)
        ![X 0, X 1, X 1, X 2, X 2] (fun k => by fin_cases k <;> simp)
    have htrans : ∀ k : Fin 5,
        ratPDeriv k (-aeval (ptM3 K) B / aeval (ptM3 K) A) ≠ 0 → ratPDeriv (emb56 k) r' ≠ 0 := by
      intro k hk
      rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ hA_M3, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval] at hk
      dsimp only [r', y]
      rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ (hA_lo 3), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
      intro h0; apply hk
      let pIdx : Fin 7 → Fin 5 := ![0, 1, 1, 2, 3, 4, 4]
      have hpt_idx : ∀ j : Fin 7, ptM3 K j = ratEmb 5 K (X (pIdx j)) := fun j => by fin_cases j <;> rfl
      have hz3_idx : ∀ j : Fin 7, (z11 ∘ lowerFaceMap 3) j = e (X (emb56 (pIdx j))) := fun j => by
        fin_cases j <;> rfl
      have hφ_der : ∀ P : MvPolynomial (Fin 7) K,
          φ56 (∑ j : Fin 7, aeval (ptM3 K) (pderiv j P) * ratPDeriv k (ptM3 K j)) =
            ∑ j : Fin 7, aeval (z11 ∘ lowerFaceMap 3) (pderiv j P) * ratPDeriv (emb56 k) ((z11 ∘ lowerFaceMap 3) j) := fun P => by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hφ_pt, hpt_idx j, hz3_idx j, ratPDeriv_X, ratPDeriv_X]
        by_cases hjk : pIdx j = k
        · simp [hjk]
        · simp [hjk, hemb_inj.ne hjk]
      apply φ56.injective
      rw [map_zero, map_sub, map_mul, map_mul, map_neg, map_neg, hφ_pt, hφ_pt, hφ_der, hφ_der]
      exact h0
    rcases hb1 with h0 | h2
    · exact ⟨0, Or.inl rfl, htrans 0 h0⟩
    · exact ⟨2, Or.inr rfl, htrans 2 h2⟩
  obtain ⟨w, hw02, hwr'⟩ := hr'_dep
  have hw_ne1 : w ≠ 1 := by rcases hw02 with rfl | rfl <;> decide
  have hw_ne3 : w ≠ 3 := by rcases hw02 with rfl | rfl <;> decide
  have hw_ne4 : w ≠ 4 := by rcases hw02 with rfl | rfl <;> decide
  have hw_ne5 : w ≠ 5 := by rcases hw02 with rfl | rfl <;> decide
  -- Also `ω₁` depends on `w` (or on `u` = 5? Wait: `ω₁` depends on `w` OR `5`! Wait: specializing `v ↦ u` sends `ω₁` to `r'`,
  -- so if `ratPDeriv w ω₁ = 0`, then `r'` would have `ratPDeriv w r' = 0`, contradiction! Hence `ratPDeriv w ω₁ ≠ 0` directly!).
  have hwω₁ : ratPDeriv w ω₁ ≠ 0 := by
    intro h0
    let pL : Fin 7 → MvPolynomial (Fin 6) K := ![X 0, X 1, X 1, X 2, X 3, X 4, X 5]
    let ev45 : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K :=
      aeval (update (X : Fin 6 → MvPolynomial (Fin 6) K) 4 (X 5))
    -- `ratPDeriv w ω₁ = 0` means `aeval pL (A * pderiv k B - B * pderiv k A) = 0`;
    -- specializing that polynomial identity via `ev45` immediately gives `ratPDeriv w r' = 0`.
    have hW0 : ∀ (k : Fin 7), (∀ j : Fin 7, j = k → ptL12 K j = e (X w)) →
        (∀ j : Fin 7, j ≠ k → ratPDeriv w (ptL12 K j) = 0) →
        aeval pL (A * pderiv k B - B * pderiv k A) = 0 := by
      intro k hk1 hk2
      dsimp only [ω₁] at h0
      rw [ratPDeriv_div_eq_zero_iff _ _ _ hA_L12, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval] at h0
      have hsum : ∀ P : MvPolynomial (Fin 7) K,
          ∑ j : Fin 7, aeval (ptL12 K) (pderiv j P) * ratPDeriv w (ptL12 K j) = aeval (ptL12 K) (pderiv k P) := fun P => by
        rw [Finset.sum_eq_single k]
        · rw [hk1 k rfl, ratPDeriv_X]; simp
        · intro j _ hjk; rw [hk2 j hjk, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, hsum] at h0
      apply ratEmb_injective 6
      rw [map_zero, ratEmb_aeval]
      have hpt : (fun j => ratEmb 6 K (pL j)) = ptL12 K := by funext j; fin_cases j <;> rfl
      rw [hpt, map_sub, map_mul, map_mul]
      linear_combination -h0
    have hcomp45 : ∀ P : MvPolynomial (Fin 7) K,
        ratEmb 6 K (ev45 (aeval pL P)) = aeval (z11 ∘ lowerFaceMap 3) P := fun P => by
      dsimp only [ev45]; rw [aeval_comp_aeval, ratEmb_aeval]
      apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [pL, z11, lowerFaceMap, x, p, z, q, u, e]
    rcases hw02 with rfl | rfl
    · have hW := hW0 0 (fun j hj => by subst hj; rfl)
        (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [ptL12, ratPDeriv_X])
      have hsp := congrArg (fun T => ratEmb 6 K (ev45 T)) hW
      rw [map_zero, map_zero, hcomp45, map_sub, map_mul, map_mul] at hsp
      apply hwr'
      dsimp only [r', y]
      rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_lo 3), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
      have hs : ∀ P : MvPolynomial (Fin 7) K,
          ∑ j : Fin 7, aeval (z11 ∘ lowerFaceMap 3) (pderiv j P) * ratPDeriv 0 ((z11 ∘ lowerFaceMap 3) j) =
            aeval (z11 ∘ lowerFaceMap 3) (pderiv 0 P) := fun P => by
        rw [Finset.sum_eq_single 0]
        · simp [z11, lowerFaceMap, x, e, ratPDeriv_X]
        · intro j _ hj; fin_cases j <;> first | exact absurd (by decide) hj | simp [z11, lowerFaceMap, x, p, z, q, u, e, ratPDeriv_X]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs, hs]; linear_combination -hsp
    · have hW := hW0 3 (fun j hj => by subst hj; rfl)
        (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [ptL12, ratPDeriv_X])
      have hsp := congrArg (fun T => ratEmb 6 K (ev45 T)) hW
      rw [map_zero, map_zero, hcomp45, map_sub, map_mul, map_mul] at hsp
      apply hwr'
      dsimp only [r', y]
      rw [ratPDeriv_div_eq_zero_iff _ _ _ (hA_lo 3), ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
      have hs : ∀ P : MvPolynomial (Fin 7) K,
          ∑ j : Fin 7, aeval (z11 ∘ lowerFaceMap 3) (pderiv j P) * ratPDeriv 2 ((z11 ∘ lowerFaceMap 3) j) =
            aeval (z11 ∘ lowerFaceMap 3) (pderiv 3 P) := fun P => by
        rw [Finset.sum_eq_single 3]
        · simp [z11, lowerFaceMap, z, e, ratPDeriv_X]
        · intro j _ hj; fin_cases j <;> first | exact absurd (by decide) hj | simp [z11, lowerFaceMap, x, p, z, q, u, e, ratPDeriv_X]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs, hs]; linear_combination -hsp
  -- `up-1` = `(p; q, q, v; ψ(q), ω₁, ω₁) ∈ M₃^φ` is dominant onto `M₃^φ` via `(p, q, v, ω₁)` w.r.t. `(1, 3, 4, w)`!
  let u4 : Fin 4 → RatField 6 K := ![p, q, v, ω₁]
  have hu4_inj : Function.Injective (aeval u4 : MvPolynomial (Fin 4) K →ₐ[K] RatField 6 K) := by
    refine aeval_injective_of_jacDet_ne_zero u4 ![1, 3, 4, w] ?_
    have htri : Matrix.IsLowerTriangular
        (Matrix.of fun k j : Fin 4 => ratPDeriv ((![1, 3, 4, w] : Fin 4 → Fin 6) j) (u4 k)) := by
      dsimp only [u4]; generalize ω₁ = ω₁'
      intro k j hkj; simp only [Matrix.of_apply]
      fin_cases k <;> fin_cases j <;>
        first | exact absurd hkj (by decide) | simp [p, q, v, e, ratPDeriv_X, hw_ne1, hw_ne3, hw_ne4,
          hw_ne1.symm, hw_ne3.symm, hw_ne4.symm]
    rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_four]
    simp only [Matrix.of_apply, u4, p, q, v, e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
    exact hwω₁
  let φ46 := fracLiftOfInj u4 hu4_inj
  have hφ46_up1 : ∀ P : MvPolynomial (Fin 7) K, φ46 (aeval (ptM3Phi c₀₂) P) = aeval (upVec z11 y 0) P := fun P => by
    have hh : φ46.comp (aeval (ptM3Phi c₀₂)).toRingHom =
        (aeval (upVec z11 y 0) : MvPolynomial (Fin 7) K →ₐ[K] RatField 6 K).toRingHom := by
      dsimp only [φ46]
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact fracLiftOfInj_algebraMap_K _ _ c
      · intro k
        fin_cases k
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, upVec, z11]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, upVec, z11]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, upVec, z11]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, upVec, z11]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
            ptM3Phi, upVec, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hy0]
          exact fracLiftOfInj_psiVal u4 hu4_inj c₀₂ 1
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, upVec, hy1]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, upVec, hy2]
    exact RingHom.congr_fun hh P
  have hA_up1 : aeval (upVec z11 y 0) A ≠ 0 := by
    rw [← hφ46_up1]; exact fun h => hA_M3phi (φ46.injective (h.trans (map_zero _).symm))
  have hsol_up1 : aeval (upVec z11 y 0) B + psiVal c₀₂ ω₁ * aeval (upVec z11 y 0) A = 0 := by
    have h1 := congrArg φ46 hsol_M3phi
    rw [map_zero, map_add, map_mul, hφ46_up1, hφ46_up1] at h1
    have hpsi : φ46 (psiVal c₀₂ (ratEmb 4 K (X 3))) = psiVal c₀₂ ω₁ :=
      fracLiftOfInj_psiVal u4 hu4_inj c₀₂ 3
    rwa [hpsi] at h1
  -- Cross identity between `up-1` (0) and `up-2` (1): `B(up-2) + ψ(ω₁) * A(up-2) = 0`!
  have hcr := cross_identity_field hGood.1 h7 hGood.2.2.2 z11 hA_lo 0 1
  have hsol_up2 : aeval (upVec z11 y 1) B + psiVal c₀₂ ω₁ * aeval (upVec z11 y 1) A = 0 := by
    have hmul : aeval (upVec z11 y 0) A * (aeval (upVec z11 y 1) B + psiVal c₀₂ ω₁ * aeval (upVec z11 y 1) A) = 0 := by
      linear_combination hcr + aeval (upVec z11 y 1) A * hsol_up1
    exact (mul_eq_zero.mp hmul).resolve_left hA_up1
  -- `up-2` = `(p; q, q, u; ψ(q), ω₁, r')` is dominant onto `N⁽¹⁾` via `(p, q, u, r', ω₁)` w.r.t. `(1, 3, 5, w, 4)`!
  let u5 : Fin 5 → RatField 6 K := ![p, q, u, ω₁, r']
  have hu5_inj : Function.Injective (aeval u5 : MvPolynomial (Fin 5) K →ₐ[K] RatField 6 K) := by
    let uOrd : Fin 5 → RatField 6 K := ![p, q, u, r', ω₁]
    have huOrd_inj : Function.Injective (aeval uOrd : MvPolynomial (Fin 5) K →ₐ[K] RatField 6 K) := by
      refine aeval_injective_of_jacDet_ne_zero uOrd ![1, 3, 5, w, 4] ?_
      have htri : Matrix.IsLowerTriangular
          (Matrix.of fun k j : Fin 5 => ratPDeriv ((![1, 3, 5, w, 4] : Fin 5 → Fin 6) j) (uOrd k)) := by
        dsimp only [uOrd]; generalize r' = r'' at hr'_free4 ⊢; generalize ω₁ = ω₁'
        intro k j hkj; simp only [Matrix.of_apply]
        fin_cases k <;> fin_cases j <;>
          first | exact absurd hkj (by decide) | simp [p, q, u, e, ratPDeriv_X, hr'_free4,
            hw_ne1, hw_ne3, hw_ne4, hw_ne5, hw_ne1.symm, hw_ne3.symm, hw_ne4.symm, hw_ne5.symm]
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_five]
      simp only [Matrix.of_apply, uOrd, p, q, u, e, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
      exact mul_ne_zero hwr' hc5
    let sw : Fin 5 ≃ Fin 5 := Equiv.swap 3 4
    have hcomp : ∀ P : MvPolynomial (Fin 5) K, aeval u5 P = aeval uOrd (rename sw P) := fun P => by
      rw [aeval_rename]; apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [u5, uOrd, sw, Equiv.swap_apply_def]
    intro P Q hPQ; rw [hcomp, hcomp] at hPQ
    exact rename_injective sw sw.injective (huOrd_inj hPQ)
  let φ56 := fracLiftOfInj u5 hu5_inj
  have hφ56_up2 : ∀ P : MvPolynomial (Fin 7) K, φ56 (aeval (ptN1 c₀₂) P) = aeval (upVec z11 y 1) P := fun P => by
    have hh : φ56.comp (aeval (ptN1 c₀₂)).toRingHom =
        (aeval (upVec z11 y 1) : MvPolynomial (Fin 7) K →ₐ[K] RatField 6 K).toRingHom := by
      dsimp only [φ56]
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact fracLiftOfInj_algebraMap_K _ _ c
      · intro k
        fin_cases k
        · simp [ptN1, fracLiftOfInj_algebraMap, u5, upVec, z11]
        · simp [ptN1, fracLiftOfInj_algebraMap, u5, upVec, z11]
        · simp [ptN1, fracLiftOfInj_algebraMap, u5, upVec, z11]
        · simp [ptN1, fracLiftOfInj_algebraMap, u5, upVec, z11]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
            ptN1, upVec, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hy0]
          exact fracLiftOfInj_psiVal u5 hu5_inj c₀₂ 1
        · simp [ptN1, fracLiftOfInj_algebraMap, u5, upVec, hy1]
        · simp [ptN1, fracLiftOfInj_algebraMap, u5, upVec, r']
    exact RingHom.congr_fun hh P
  have hφ56_psi : φ56 (psiVal c₀₂ (ratEmb 5 K (X 3))) = psiVal c₀₂ ω₁ :=
    fracLiftOfInj_psiVal u5 hu5_inj c₀₂ 3
  apply φ56.injective
  rw [map_zero, map_add, map_mul, hφ56_up2, hφ56_up2, hφ56_psi]
  exact hsol_up2

/-- **Proposition 125.2 (`o2-jet-tower.md` §125.2)**:
Under `(H3)(b1)` for a nonconstant-exit D2 `GoodRule R`, on `L₁₂ = {X₁ = X₂}` either
`∂₅ f = 0` or `∂₆ f = 0` (as cleared polynomial Wronskian identities). -/
theorem prop1252_of_h3_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hb1 : H3b1 R) :
    aeval (restrictL12 K) (pivot7Free R) * aeval (restrictL12 K) (pderiv 5 (const7Free R)) =
      aeval (restrictL12 K) (const7Free R) * aeval (restrictL12 K) (pderiv 5 (pivot7Free R)) ∨
    aeval (restrictL12 K) (pivot7Free R) * aeval (restrictL12 K) (pderiv 6 (const7Free R)) =
      aeval (restrictL12 K) (const7Free R) * aeval (restrictL12 K) (pderiv 6 (pivot7Free R)) := by
  set A := pivot7Free R
  set B := const7Free R
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, _, _, _, _, _, _, _, _, _⟩ := hdat
  obtain ⟨hγ_ne, hγ1, _, hW_ne, hW1⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  have hA_L12 : aeval (ptL12 K) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (ptL12 K)
      ![X 0, X 1, X 1, X 2, X 3, X 4, X 5] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 2, X 2, X 2] (fun k => by fin_cases k <;> simp)
  -- Helper: relate `ratPDeriv k (-B(ptL12)/A(ptL12)) = 0` (`k ∈ {4, 5}`) to the cleared `restrictL12` identity!
  have hcleared_of_der : ∀ (k : Fin 6) (s : Fin 7),
      (∀ j : Fin 7, j = s → ptL12 K j = ratEmb 6 K (X k)) →
      (∀ j : Fin 7, j ≠ s → ratPDeriv k (ptL12 K j) = 0) →
      ratPDeriv k (-aeval (ptL12 K) B / aeval (ptL12 K) A) = 0 →
      aeval (restrictL12 K) A * aeval (restrictL12 K) (pderiv s B) =
        aeval (restrictL12 K) B * aeval (restrictL12 K) (pderiv s A) := by
    intro k s hs1 hs2 hder
    rw [ratPDeriv_div_eq_zero_iff _ _ _ hA_L12, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval] at hder
    have hsum : ∀ P : MvPolynomial (Fin 7) K,
        ∑ j : Fin 7, aeval (ptL12 K) (pderiv j P) * ratPDeriv k (ptL12 K j) = aeval (ptL12 K) (pderiv s P) := fun P => by
      rw [Finset.sum_eq_single s]
      · rw [hs1 s rfl, ratPDeriv_X]; simp
      · intro j _ hjs; rw [hs2 j hjs, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hsum] at hder
    let pL : Fin 7 → MvPolynomial (Fin 6) K := ![X 0, X 1, X 1, X 2, X 3, X 4, X 5]
    have hW6 : aeval pL (A * pderiv s B - B * pderiv s A) = 0 := by
      apply ratEmb_injective 6
      rw [map_zero, ratEmb_aeval]
      have hpt : (fun j => ratEmb 6 K (pL j)) = ptL12 K := by funext j; fin_cases j <;> rfl
      rw [hpt, map_sub, map_mul, map_mul]
      linear_combination -hder
    have hren : rename (![0, 1, 3, 4, 5, 6] : Fin 6 → Fin 7) (aeval pL (A * pderiv s B - B * pderiv s A)) =
        aeval (restrictL12 K) (A * pderiv s B - B * pderiv s A) := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [pL, restrictL12]
    rw [hW6, map_zero, map_sub, map_mul, map_mul] at hren
    exact sub_eq_zero.mp hren.symm
  by_cases hc5 : ratPDeriv 4 (-aeval (ptL12 K) B / aeval (ptL12 K) A) = 0
  · exact Or.inl (hcleared_of_der 4 5 (fun j hj => by subst hj; rfl)
      (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [ptL12, ratPDeriv_X]) hc5)
  by_cases hc6 : ratPDeriv 5 (-aeval (ptL12 K) B / aeval (ptL12 K) A) = 0
  · exact Or.inr (hcleared_of_der 5 6 (fun j hj => by subst hj; rfl)
      (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [ptL12, ratPDeriv_X]) hc6)
  -- Both `∂₅ ω ≠ 0` and `∂₆ ω ≠ 0`! Apply Prop 107.4(1) and family `𝔏₁₂₃` in `RatField 7 K`!
  exfalso
  obtain ⟨hA_N1, hsol_N1⟩ := prop1074_1_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1 hc5
  -- Family `𝔏₁₂₃` in `RatField 7 K` with `(a₀, a₁, a₂, z₀, z₁, z₂, z₃)` = `(X 0, X 1, X 2, X 3, X 4, X 5, X 6)`
  let e := ratEmb 7 K
  let a₀ : RatField 7 K := e (X 0); let a₁ : RatField 7 K := e (X 1); let a₂ : RatField 7 K := e (X 2)
  let z₀ : RatField 7 K := e (X 3); let z₁ : RatField 7 K := e (X 4); let z₂ : RatField 7 K := e (X 5)
  let z₃ : RatField 7 K := e (X 6)
  let z11 : Fin 11 → RatField 7 K := ![a₀, a₁, a₁, a₁, z₀, a₂, a₂, z₁, a₂, z₂, z₃]
  have hA_lo0 : aeval (z11 ∘ lowerFaceMap 0) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (z11 ∘ lowerFaceMap 0)
      ![X 0, X 1, X 1, X 1, X 2, X 2, X 2] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 2, X 1, X 2, X 2, X 2] (fun k => by fin_cases k <;> simp)
  -- Helper: transport `A ≠ 0` and `∂₅, ∂₆` from `ptL12 K` into `RatField 7 K` along an injection `σ : Fin 6 → Fin 7`!
  have hL12_lift : ∀ (σ : Fin 6 → Fin 7) (hσ : Function.Injective σ) (ℓ : Fin 4),
      (∀ j : Fin 7, (z11 ∘ lowerFaceMap ℓ) j = e (X (σ ((![0, 1, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) j)))) →
      aeval (z11 ∘ lowerFaceMap ℓ) A ≠ 0 ∧
      ratPDeriv (σ 4) (-aeval (z11 ∘ lowerFaceMap ℓ) B / aeval (z11 ∘ lowerFaceMap ℓ) A) ≠ 0 ∧
      ratPDeriv (σ 5) (-aeval (z11 ∘ lowerFaceMap ℓ) B / aeval (z11 ∘ lowerFaceMap ℓ) A) ≠ 0 ∧
      (∀ i : Fin 7, (∀ k : Fin 6, σ k ≠ i) →
        ratPDeriv i (-aeval (z11 ∘ lowerFaceMap ℓ) B / aeval (z11 ∘ lowerFaceMap ℓ) A) = 0) := by
    intro σ hσ ℓ hℓ
    have h67_inj : Function.Injective (aeval (fun i : Fin 6 => e (X (σ i))) :
        MvPolynomial (Fin 6) K →ₐ[K] RatField 7 K) := by
      intro P Q hPQ
      have hren : ∀ P : MvPolynomial (Fin 6) K, aeval (fun i : Fin 6 => e (X (σ i))) P = e (rename σ P) := fun P => by
        rw [rename_eq_aeval_X, ratEmb_aeval]; rfl
      rw [hren, hren] at hPQ; exact rename_injective _ hσ (ratEmb_injective 7 hPQ)
    let φ67 := fracLiftOfInj (fun i : Fin 6 => e (X (σ i))) h67_inj
    have hφ_pt : ∀ P : MvPolynomial (Fin 7) K, φ67 (aeval (ptL12 K) P) = aeval (z11 ∘ lowerFaceMap ℓ) P := fun P => by
      have hh : φ67.comp (aeval (ptL12 K)).toRingHom =
          (aeval (z11 ∘ lowerFaceMap ℓ) : MvPolynomial (Fin 7) K →ₐ[K] RatField 7 K).toRingHom := by
        dsimp only [φ67]
        apply MvPolynomial.ringHom_ext
        · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact fracLiftOfInj_algebraMap_K _ _ c
        · intro j
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hℓ j]
          fin_cases j <;> simp [ptL12, fracLiftOfInj_algebraMap]
      exact RingHom.congr_fun hh P
    have hA_ℓ : aeval (z11 ∘ lowerFaceMap ℓ) A ≠ 0 := by
      rw [← hφ_pt]; exact fun h => hA_L12 (φ67.injective (h.trans (map_zero _).symm))
    have htrans : ∀ k : Fin 6,
        ratPDeriv k (-aeval (ptL12 K) B / aeval (ptL12 K) A) ≠ 0 →
        ratPDeriv (σ k) (-aeval (z11 ∘ lowerFaceMap ℓ) B / aeval (z11 ∘ lowerFaceMap ℓ) A) ≠ 0 := by
      intro k hk
      rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ hA_L12, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval] at hk
      rw [ne_eq, ratPDeriv_div_eq_zero_iff _ _ _ hA_ℓ, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
      intro h0; apply hk
      have hpt_idx : ∀ j : Fin 7, ptL12 K j = ratEmb 6 K (X ((![0, 1, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) j)) := fun j => by
        fin_cases j <;> rfl
      have hφ_der : ∀ P : MvPolynomial (Fin 7) K,
          φ67 (∑ j : Fin 7, aeval (ptL12 K) (pderiv j P) * ratPDeriv k (ptL12 K j)) =
            ∑ j : Fin 7, aeval (z11 ∘ lowerFaceMap ℓ) (pderiv j P) * ratPDeriv (σ k) ((z11 ∘ lowerFaceMap ℓ) j) := fun P => by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hφ_pt, hpt_idx j, hℓ j, ratPDeriv_X, ratPDeriv_X]
        by_cases hjk : (![0, 1, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) j = k
        · simp [hjk]
        · simp [hjk, hσ.ne hjk]
      apply φ67.injective
      rw [map_zero, map_sub, map_mul, map_mul, map_neg, map_neg, hφ_pt, hφ_pt, hφ_der, hφ_der]
      exact h0
    refine ⟨hA_ℓ, htrans 4 hc5, htrans 5 hc6, fun i hi => ?_⟩
    rw [ratPDeriv_div_eq_zero_iff _ _ _ hA_ℓ, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
    have h0 : ∀ P : MvPolynomial (Fin 7) K,
        ∑ j : Fin 7, aeval (z11 ∘ lowerFaceMap ℓ) (pderiv j P) * ratPDeriv i ((z11 ∘ lowerFaceMap ℓ) j) = 0 := fun P =>
      Finset.sum_eq_zero fun j _ => by
        rw [hℓ j, ratPDeriv_X, if_neg (hi _), mul_zero]
    rw [h0, h0]; ring
  have hlo1 := hL12_lift ![0, 1, 3, 2, 4, 5] (by decide) 1 (fun j => by fin_cases j <;> rfl)
  have hlo2 := hL12_lift ![0, 1, 3, 2, 4, 6] (by decide) 2 (fun j => by fin_cases j <;> rfl)
  have hlo3 := hL12_lift ![0, 1, 3, 2, 5, 6] (by decide) 3 (fun j => by fin_cases j <;> rfl)
  have hA_lo : ∀ ℓ : Fin 4, aeval (z11 ∘ lowerFaceMap ℓ) A ≠ 0 := fun ℓ => by
    fin_cases ℓ
    · exact hA_lo0
    · exact hlo1.1
    · exact hlo2.1
    · exact hlo3.1
  let y : Fin 4 → RatField 7 K := fun ℓ => -aeval (z11 ∘ lowerFaceMap ℓ) B / aeval (z11 ∘ lowerFaceMap ℓ) A
  have hγa₂ : evalUni (pderiv (1 : Fin 2) c₀₂) a₂ ≠ 0 :=
    aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 2) (by simp [a₂, e, ratPDeriv_X]) hγ1 hγ_ne
  have hy0 : y 0 = psiVal c₀₂ a₂ := by
    dsimp only [y]; rw [div_eq_iff (hA_lo 0)]
    have hsol0 := lowerLevel7_sol_psi hGood.1 hfac hc_eq hdc1 a₀ a₁ a₂ hγa₂
    have hcomp : z11 ∘ lowerFaceMap 0 = lowerLevel7 a₀ a₁ a₂ := by funext i; fin_cases i <;> rfl
    rw [hcomp]; linear_combination -hsol0
  -- `up-1` = `(a₁; a₂, a₂, z₁; ψ(a₂), y 1, y 2)` is dominant onto `N⁽¹⁾` via `![1, 2, 4, 5, 6]`!
  let u1 : Fin 5 → RatField 7 K := ![a₁, a₂, z₁, y 1, y 2]
  have hu1_inj : Function.Injective (aeval u1 : MvPolynomial (Fin 5) K →ₐ[K] RatField 7 K) := by
    refine aeval_injective_of_jacDet_ne_zero u1 ![1, 2, 4, 5, 6] ?_
    have hy1_6 : ratPDeriv 6 (y 1) = 0 := hlo1.2.2.2 6 (fun k => by fin_cases k <;> decide)
    have htri : Matrix.IsLowerTriangular
        (Matrix.of fun k j : Fin 5 => ratPDeriv ((![1, 2, 4, 5, 6] : Fin 5 → Fin 7) j) (u1 k)) := by
      dsimp only [u1]; generalize y = y' at hy1_6 ⊢
      intro k j hkj; simp only [Matrix.of_apply]
      fin_cases k <;> fin_cases j <;>
        first | exact absurd hkj (by decide) | simp [a₁, a₂, z₁, e, ratPDeriv_X, hy1_6]
    rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_five]
    simp only [Matrix.of_apply, u1, a₁, a₂, z₁, e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
    exact mul_ne_zero hlo1.2.2.1 hlo2.2.2.1
  let φ1 := fracLiftOfInj u1 hu1_inj
  have hφ1_up1 : ∀ P : MvPolynomial (Fin 7) K, φ1 (aeval (ptN1 c₀₂) P) = aeval (upVec z11 y 0) P := fun P => by
    have hh : φ1.comp (aeval (ptN1 c₀₂)).toRingHom =
        (aeval (upVec z11 y 0) : MvPolynomial (Fin 7) K →ₐ[K] RatField 7 K).toRingHom := by
      dsimp only [φ1]
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact fracLiftOfInj_algebraMap_K _ _ c
      · intro k
        fin_cases k
        · simp [ptN1, fracLiftOfInj_algebraMap, u1, upVec, z11]
        · simp [ptN1, fracLiftOfInj_algebraMap, u1, upVec, z11]
        · simp [ptN1, fracLiftOfInj_algebraMap, u1, upVec, z11]
        · simp [ptN1, fracLiftOfInj_algebraMap, u1, upVec, z11]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
            ptN1, upVec, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hy0]
          exact fracLiftOfInj_psiVal u1 hu1_inj c₀₂ 1
        · simp [ptN1, fracLiftOfInj_algebraMap, u1, upVec]
        · simp [ptN1, fracLiftOfInj_algebraMap, u1, upVec]
    exact RingHom.congr_fun hh P
  have hA_up1 : aeval (upVec z11 y 0) A ≠ 0 := by
    rw [← hφ1_up1]; exact fun h => hA_N1 (φ1.injective (h.trans (map_zero _).symm))
  have hsol_up1 : aeval (upVec z11 y 0) B + psiVal c₀₂ (y 1) * aeval (upVec z11 y 0) A = 0 := by
    have h1 := congrArg φ1 hsol_N1
    rw [map_zero, map_add, map_mul, hφ1_up1, hφ1_up1] at h1
    have hpsi : φ1 (psiVal c₀₂ (ratEmb 5 K (X 3))) = psiVal c₀₂ (y 1) :=
      fracLiftOfInj_psiVal u1 hu1_inj c₀₂ 3
    rwa [hpsi] at h1
  -- `up-3` = `(a₁; a₂, a₂, z₃; ψ(a₂), y 2, y 3)` is dominant onto `N⁽¹⁾` via `![1, 2, 6, 4, 5]`!
  let u3 : Fin 5 → RatField 7 K := ![a₁, a₂, z₃, y 2, y 3]
  have hu3_inj : Function.Injective (aeval u3 : MvPolynomial (Fin 5) K →ₐ[K] RatField 7 K) := by
    refine aeval_injective_of_jacDet_ne_zero u3 ![1, 2, 6, 4, 5] ?_
    have hy2_5 : ratPDeriv 5 (y 2) = 0 := hlo2.2.2.2 5 (fun k => by fin_cases k <;> decide)
    have htri : Matrix.IsLowerTriangular
        (Matrix.of fun k j : Fin 5 => ratPDeriv ((![1, 2, 6, 4, 5] : Fin 5 → Fin 7) j) (u3 k)) := by
      dsimp only [u3]; generalize y = y' at hy2_5 ⊢
      intro k j hkj; simp only [Matrix.of_apply]
      fin_cases k <;> fin_cases j <;>
        first | exact absurd hkj (by decide) | simp [a₁, a₂, z₃, e, ratPDeriv_X, hy2_5]
    rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_five]
    simp only [Matrix.of_apply, u3, a₁, a₂, z₃, e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
    exact mul_ne_zero hlo2.2.1 hlo3.2.1
  let φ3 := fracLiftOfInj u3 hu3_inj
  have hφ3_up3 : ∀ P : MvPolynomial (Fin 7) K, φ3 (aeval (ptN1 c₀₂) P) = aeval (upVec z11 y 2) P := fun P => by
    have hh : φ3.comp (aeval (ptN1 c₀₂)).toRingHom =
        (aeval (upVec z11 y 2) : MvPolynomial (Fin 7) K →ₐ[K] RatField 7 K).toRingHom := by
      dsimp only [φ3]
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact fracLiftOfInj_algebraMap_K _ _ c
      · intro k
        fin_cases k
        · simp [ptN1, fracLiftOfInj_algebraMap, u3, upVec, z11]
        · simp [ptN1, fracLiftOfInj_algebraMap, u3, upVec, z11]
        · simp [ptN1, fracLiftOfInj_algebraMap, u3, upVec, z11]
        · simp [ptN1, fracLiftOfInj_algebraMap, u3, upVec, z11]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
            ptN1, upVec, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hy0]
          exact fracLiftOfInj_psiVal u3 hu3_inj c₀₂ 1
        · simp [ptN1, fracLiftOfInj_algebraMap, u3, upVec]
        · simp [ptN1, fracLiftOfInj_algebraMap, u3, upVec]
    exact RingHom.congr_fun hh P
  have hA_up3 : aeval (upVec z11 y 2) A ≠ 0 := by
    rw [← hφ3_up3]; exact fun h => hA_N1 (φ3.injective (h.trans (map_zero _).symm))
  have hsol_up3 : aeval (upVec z11 y 2) B + psiVal c₀₂ (y 2) * aeval (upVec z11 y 2) A = 0 := by
    have h1 := congrArg φ3 hsol_N1
    rw [map_zero, map_add, map_mul, hφ3_up3, hφ3_up3] at h1
    have hpsi : φ3 (psiVal c₀₂ (ratEmb 5 K (X 3))) = psiVal c₀₂ (y 2) :=
      fracLiftOfInj_psiVal u3 hu3_inj c₀₂ 3
    rwa [hpsi] at h1
  -- Cross identity between `up-1` (0) and `up-3` (2) gives `ψ(y 1) = ψ(y 2)`!
  have hcr := cross_identity_field hGood.1 h7 hGood.2.2.2 z11 hA_lo 0 2
  have hpsi_eq : psiVal c₀₂ (y 1) = psiVal c₀₂ (y 2) := by
    have hmul : aeval (upVec z11 y 0) A * aeval (upVec z11 y 2) A * (psiVal c₀₂ (y 1) - psiVal c₀₂ (y 2)) = 0 := by
      linear_combination hcr + aeval (upVec z11 y 2) A * hsol_up1 - aeval (upVec z11 y 0) A * hsol_up3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hA_up1 hA_up3))
  -- Apply `ratPDeriv 6` (w.r.t. `z₃`): LHS = 0 (`y 1` free of `z₃`), RHS = `ψ'(y 2) * ∂_{z₃} y 2 ≠ 0`!
  have hder := congrArg (ratPDeriv 6) hpsi_eq
  have hγy1 : evalUni (pderiv (1 : Fin 2) c₀₂) (y 1) ≠ 0 :=
    aeval_uni_ne_zero_of_ratPDeriv_ne_zero hlo1.2.2.1 hγ1 hγ_ne
  have hγy2 : evalUni (pderiv (1 : Fin 2) c₀₂) (y 2) ≠ 0 :=
    aeval_uni_ne_zero_of_ratPDeriv_ne_zero hlo2.2.2.1 hγ1 hγ_ne
  have hWy2 : evalUni (pderiv (1 : Fin 2) c₀₂ *
      pderiv 0 (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂) -
      aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂ *
      pderiv 0 (pderiv (1 : Fin 2) c₀₂)) (y 2) ≠ 0 :=
    aeval_uni_ne_zero_of_ratPDeriv_ne_zero hlo2.2.2.1 hW1 hW_ne
  rw [ratPDeriv_psiVal 6 hc₂ hdc1 hγy1, ratPDeriv_psiVal 6 hc₂ hdc1 hγy2,
    hlo1.2.2.2 6 (fun k => by fin_cases k <;> decide), mul_zero] at hder
  have hRne : (-evalUni (pderiv (1 : Fin 2) c₀₂ *
      pderiv 0 (aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂) -
      aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂ *
      pderiv 0 (pderiv (1 : Fin 2) c₀₂)) (y 2) / evalUni (pderiv (1 : Fin 2) c₀₂) (y 2) ^ 2) *
      ratPDeriv 6 (y 2) ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hWy2) (pow_ne_zero 2 hγy2)) hlo2.2.2.1
  rw [sq, neg_div] at hRne
  exact hRne hder.symm

/-- Mirrored **Proposition 125.2** via `Symmetry.gen 2`:
Under `(H1)(b1)`, on `L₂₃ = {X₂ = X₃}` either `∂₄ f = 0` or `∂₅ f = 0`. -/
theorem prop1252_of_h1_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hb1 : H1b1 R) :
    aeval (restrictL23 K) (pivot7Free R) * aeval (restrictL23 K) (pderiv 4 (const7Free R)) =
      aeval (restrictL23 K) (const7Free R) * aeval (restrictL23 K) (pderiv 4 (pivot7Free R)) ∨
    aeval (restrictL23 K) (pivot7Free R) * aeval (restrictL23 K) (pderiv 5 (const7Free R)) =
      aeval (restrictL23 K) (const7Free R) * aeval (restrictL23 K) (pderiv 5 (pivot7Free R)) := by
  have hb1' : H3b1 (rename (Symmetry.gen 2) R) := (h3b1_rename_gen2_iff hGood.1).mpr hb1
  have hres := prop1252_of_h3_b1 (goodRule_rename_gen2 hGood)
    ((levelPoly_rename_gen2 R).trans hfac) hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1'
  rw [pivot7Free_rename_gen2 hGood.1, const7Free_rename_gen2 hGood.1] at hres
  have hpd5 : ∀ P : MvPolynomial (Fin 7) K, pderiv (5 : Fin 7) (rename rev7 P) = rename rev7 (pderiv 5 P) := fun P => by
    rw [pderiv_rename_equiv]; rfl
  have hpd6 : ∀ P : MvPolynomial (Fin 7) K, pderiv (6 : Fin 7) (rename rev7 P) = rename rev7 (pderiv 4 P) := fun P => by
    rw [pderiv_rename_equiv]; rfl
  rw [hpd5, hpd5, hpd6, hpd6, aeval_restrictL12_rename_rev7, aeval_restrictL12_rename_rev7,
    aeval_restrictL12_rename_rev7, aeval_restrictL12_rename_rev7,
    aeval_restrictL12_rename_rev7, aeval_restrictL12_rename_rev7] at hres
  rcases hres with h5 | h4
  · exact Or.inr (rename_injective revL revL.injective (by simpa only [map_mul] using h5))
  · exact Or.inl (rename_injective revL revL.injective (by simpa only [map_mul] using h4))

/-- Helper: specializing a cleared `L₁₂` Wronskian vanishing `(A ∂_s B = B ∂_s A)|_{L₁₂}` to the generic level point
gives `G (s - 1) = 0`. -/
theorem grad_zero_of_restrictL12_wronskian [CharZero K] {R : MvPolynomial (Fin 8) K}
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hR : PolyMA R)
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (k : Fin 6)
    (hW : aeval (restrictL12 K) (pivot7Free R) * aeval (restrictL12 K) (pderiv k.succ (const7Free R)) =
      aeval (restrictL12 K) (const7Free R) * aeval (restrictL12 K) (pderiv k.succ (pivot7Free R))) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R);
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a = 0 := by
  intro L emb x p q c₀A c₀B y a
  have hdat := d2_moving_generic_levelDatum hR hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, hsol, _, _, _, _, _, _, _, _⟩ := hdat
  have hev := congrArg (aeval (lowerLevel7 x p q)) hW
  simp only [map_mul, aeval_comp_aeval] at hev
  have hcomp : (fun i : Fin 7 => aeval (lowerLevel7 x p q) (restrictL12 K i)) = lowerLevel7 x p q := by
    funext i; fin_cases i <;> simp [restrictL12, lowerLevel7]
  rw [hcomp] at hev
  rw [div_eq_zero_iff]
  left
  have hmul : a * (-(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)))) = 0 := by
    linear_combination -hev - aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) * hsol
  exact (mul_eq_zero.mp hmul).resolve_left ha_ne

/-- Helper: specializing a cleared `L₂₃` Wronskian vanishing `(A ∂_s B = B ∂_s A)|_{L₂₃}` to the generic level point
gives `G (s - 1) = 0`. -/
theorem grad_zero_of_restrictL23_wronskian [CharZero K] {R : MvPolynomial (Fin 8) K}
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hR : PolyMA R)
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (k : Fin 6)
    (hW : aeval (restrictL23 K) (pivot7Free R) * aeval (restrictL23 K) (pderiv k.succ (const7Free R)) =
      aeval (restrictL23 K) (const7Free R) * aeval (restrictL23 K) (pderiv k.succ (pivot7Free R))) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let c₀A : MvPolynomial (Fin 3) K := pderiv 2 c₀
    let c₀B : MvPolynomial (Fin 3) K := aeval (update (X : Fin 3 → MvPolynomial (Fin 3) K) 2 0) c₀
    let y : L := -(aeval (![p, q, 0] : Fin 3 → L) c₀B) / (aeval (![p, q, 0] : Fin 3 → L) c₀A)
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R);
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a = 0 := by
  intro L emb x p q c₀A c₀B y a
  have hdat := d2_moving_generic_levelDatum hR hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, hsol, _, _, _, _, _, _, _, _⟩ := hdat
  have hev := congrArg (aeval (lowerLevel7 x p q)) hW
  simp only [map_mul, aeval_comp_aeval] at hev
  have hcomp : (fun i : Fin 7 => aeval (lowerLevel7 x p q) (restrictL23 K i)) = lowerLevel7 x p q := by
    funext i; fin_cases i <;> simp [restrictL23, lowerLevel7]
  rw [hcomp] at hev
  rw [div_eq_zero_iff]
  left
  have hmul : a * (-(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)))) = 0 := by
    linear_combination -hev - aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) * hsol
  exact (mul_eq_zero.mp hmul).resolve_left ha_ne

end Prop1074And1252

/-! ## Section 3: Proposition 100.1 and Lemma 9.2 (One-Sided Transport) -/

section Lemma92

variable {K : Type*} [Field K]

/-- **Proposition 100.1 + Lemma 9.2 (`o2-rds-astra.md` §9)**:
Under `(H3)(b1)` for a nonconstant-exit D2 `GoodRule R`, at the generic level datum:
`G 0 = 0 ∧ (G 2 ≠ 0 → G 3 ≠ 0) ∧ (G 2 = 0 → G 3 * G 5 = 0) ∧ G 4 * G 5 = 0`. -/
theorem lemma92_of_h3_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hb1 : H3b1 R) :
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
    G 0 = 0 ∧ (G 2 ≠ 0 → G 3 ≠ 0) ∧ (G 2 = 0 → G 3 * G 5 = 0) ∧ G 4 * G 5 = 0 := by
  intro L emb x_L p_L q_L c₀A c₀B y_L a_L G
  set A := pivot7Free R
  set B := const7Free R
  have h7 : (7 : Fin 8) ∈ R.vars := hGood.2.2.1 ▸ Finset.mem_univ 7
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨ha_ne, hsol_L, hgrad_L, _, _, _, _, _, _, _⟩ := hdat
  obtain ⟨hγ_ne, hγ1, _, _, _⟩ := c02_wronskian_ne_zero hc₂ hdc0 hdc1
  obtain ⟨hA_M3phi, hsol_M3phi⟩ := lemma943_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1
  have h1252 := prop1252_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1
  -- Immediately `G 4 * G 5 = 0` by restricting `h1252` to `Λ`!
  have hG45 : G 4 * G 5 = 0 := by
    rcases h1252 with h5 | h6
    · have h4 : G 4 = 0 := grad_zero_of_restrictL12_wronskian hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne 4 h5
      rw [h4, zero_mul]
    · have h5 : G 5 = 0 := grad_zero_of_restrictL12_wronskian hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne 5 h6
      rw [h5, mul_zero]
  -- Set up partially symmetric data in `RatField 5 K`: `(x, p, z, q, r)` = `(X 0, X 1, X 2, X 3, X 4)`
  let e := ratEmb 5 K
  let x : RatField 5 K := e (X 0); let p : RatField 5 K := e (X 1)
  let z : RatField 5 K := e (X 2); let q : RatField 5 K := e (X 3); let r : RatField 5 K := e (X 4)
  have hA_low5 : aeval (lowerLevel7 x p q) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (lowerLevel7 x p q)
      ![X 0, X 1, X 1, X 1, X 3, X 3, X 3] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 2, X 2] (fun k => by fin_cases k <;> simp)
  have hA_M3 : aeval (ptM3 K) A ≠ 0 :=
    aeval_pivot_ne_zero_of_contains_level ha_ne (ptM3 K)
      ![X 0, X 1, X 1, X 2, X 3, X 4, X 4] (fun k => by fin_cases k <;> rfl)
      ![X 0, X 1, X 1, X 2, X 2] (fun k => by fin_cases k <;> simp)
  let s : RatField 5 K := -aeval (ptM3 K) B / aeval (ptM3 K) A
  have hA_up4 : aeval (lowerLevel7 z r s) A ≠ 0 :=
    h3_b2_of_h3_b1 hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1
  have hγq : evalUni (pderiv (1 : Fin 2) c₀₂) q ≠ 0 :=
    aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 3) (by simp [q, e, ratPDeriv_X]) hγ1 hγ_ne
  have hγs : evalUni (pderiv (1 : Fin 2) c₀₂) s ≠ 0 := by
    rcases hb1 with h0 | h2
    · exact aeval_uni_ne_zero_of_ratPDeriv_ne_zero h0 hγ1 hγ_ne
    · exact aeval_uni_ne_zero_of_ratPDeriv_ne_zero h2 hγ1 hγ_ne
  have hsol_low5 := lowerLevel7_sol_psi hGood.1 hfac hc_eq hdc1 x p q hγq
  have hsol_up4 := lowerLevel7_sol_psi hGood.1 hfac hc_eq hdc1 z r s hγs
  let ν : Fin 7 → RatField 5 K := ![p, q, q, r, psiVal c₀₂ q, s, s]
  -- Embed `M₃^φ` (`RatField 4 K`) into `RatField 5 K` via `u4 = ![p, q, r, s]`!
  let u4 : Fin 4 → RatField 5 K := ![p, q, r, s]
  have hu4_inj : Function.Injective (aeval u4 : MvPolynomial (Fin 4) K →ₐ[K] RatField 5 K) := by
    have hfrom : ∀ w : Fin 5, w ≠ 1 → w ≠ 3 → w ≠ 4 → ratPDeriv w s ≠ 0 →
        Function.Injective (aeval u4 : MvPolynomial (Fin 4) K →ₐ[K] RatField 5 K) := by
      intro w hw1 hw3 hw4 hws
      refine aeval_injective_of_jacDet_ne_zero u4 ![1, 3, 4, w] ?_
      have htri : Matrix.IsLowerTriangular
          (Matrix.of fun k j : Fin 4 => ratPDeriv ((![1, 3, 4, w] : Fin 4 → Fin 5) j) (u4 k)) := by
        dsimp only [u4]; generalize s = s'
        intro k j hkj; simp only [Matrix.of_apply]
        fin_cases k <;> fin_cases j <;>
          first | exact absurd hkj (by decide) | simp [p, q, r, e, ratPDeriv_X, hw1, hw3, hw4,
            hw1.symm, hw3.symm, hw4.symm]
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_four]
      simp only [Matrix.of_apply, u4, p, q, r, e, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
      exact hws
    rcases hb1 with h0 | h2
    · exact hfrom 0 (by decide) (by decide) (by decide) h0
    · exact hfrom 2 (by decide) (by decide) (by decide) h2
  let φ45 := fracLiftOfInj u4 hu4_inj
  have hφ45_ν : ∀ P : MvPolynomial (Fin 7) K, φ45 (aeval (ptM3Phi c₀₂) P) = aeval ν P := fun P => by
    have hh : φ45.comp (aeval (ptM3Phi c₀₂)).toRingHom =
        (aeval ν : MvPolynomial (Fin 7) K →ₐ[K] RatField 5 K).toRingHom := by
      dsimp only [φ45]
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact fracLiftOfInj_algebraMap_K _ _ c
      · intro k
        fin_cases k
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
            ptM3Phi, ν, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          exact fracLiftOfInj_psiVal u4 hu4_inj c₀₂ 1
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
        · simp [ptM3Phi, fracLiftOfInj_algebraMap, u4, ν]
    exact RingHom.congr_fun hh P
  have hA_ν : aeval ν A ≠ 0 := by
    rw [← hφ45_ν]; exact fun h => hA_M3phi (φ45.injective (h.trans (map_zero _).symm))
  have hsol_ν : aeval ν B + psiVal c₀₂ s * aeval ν A = 0 := by
    have h1 := congrArg φ45 hsol_M3phi
    rw [map_zero, map_add, map_mul, hφ45_ν, hφ45_ν] at h1
    have hpsi : φ45 (psiVal c₀₂ (ratEmb 4 K (X 3))) = psiVal c₀₂ s :=
      fracLiftOfInj_psiVal u4 hu4_inj c₀₂ 3
    rwa [hpsi] at h1
  -- Show `(z, r, s)` is dominant onto `K³`: `s` must depend on at least one of `x, p, q` (= `0, 1, 3`)!
  have hs_dep013 : ratPDeriv 0 s ≠ 0 ∨ ratPDeriv 1 s ≠ 0 ∨ ratPDeriv 3 s ≠ 0 := by
    by_contra hno
    push_neg at hno
    obtain ⟨hs0, hs1, hs3⟩ := hno
    -- Specialize `p ↦ z` (`X 1 ↦ X 2`) and `q ↦ r` (`X 3 ↦ X 4`) sequentially to get `s = ψ(r)`,
    -- contradicting `not_fM3_eq_psi_of_d2_moving`!
    have hstep5 : ∀ (j : Fin 5) (f : RatField 5 K), ratPDeriv j f = 0 →
        ∀ (P Q : MvPolynomial (Fin 5) K), Q ≠ 0 → f = e P / e Q →
        ∀ (t : MvPolynomial (Fin 5) K),
          let ev := aeval (update (X : Fin 5 → MvPolynomial (Fin 5) K) j t)
          ev Q ≠ 0 → f = e (ev P) / e (ev Q) := by
      intro j f hf P Q hQ heq t ev hevQ
      obtain ⟨P', Q', hQ', hP'j, hQ'j, heq'⟩ := exists_free_of_ratPDeriv_eq_zero j hf
      have hcross : P * Q' = Q * P' := by
        apply ratEmb_injective 5; rw [map_mul, map_mul]
        have h1 : e P / e Q = e P' / e Q' := heq.symm.trans heq'
        rw [div_eq_div_iff (fun h => hQ (ratEmb_injective 5 (h.trans (map_zero _).symm)))
          (fun h => hQ' (ratEmb_injective 5 (h.trans (map_zero _).symm)))] at h1
        change e P * e Q' = e Q * e P'; linear_combination h1
      have hcc := congrArg ev hcross
      simp only [map_mul] at hcc
      have hP'f : ev P' = P' := by
        dsimp only [ev]; conv_rhs => rw [← aeval_X_self P']
        exact aeval_eq_of_degreeOf_eq_zero hP'j (fun k hk => by simp [hk])
      have hQ'f : ev Q' = Q' := by
        dsimp only [ev]; conv_rhs => rw [← aeval_X_self Q']
        exact aeval_eq_of_degreeOf_eq_zero hQ'j (fun k hk => by simp [hk])
      rw [hP'f, hQ'f] at hcc
      rw [heq', div_eq_div_iff (fun h => hQ' (ratEmb_injective 5 (h.trans (map_zero _).symm)))
        (fun h => hevQ (ratEmb_injective 5 (h.trans (map_zero _).symm)))]
      rw [← map_mul, ← map_mul]
      exact congrArg e (by linear_combination -hcc)
    let pM3 : Fin 7 → MvPolynomial (Fin 5) K := ![X 0, X 1, X 1, X 2, X 3, X 4, X 4]
    have hA_pM3 : aeval pM3 A ≠ 0 := fun hz => hA_M3 (by
      have hh : e (aeval pM3 A) = aeval (ptM3 K) A := by
        rw [ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> rfl
      rw [← hh, hz, map_zero])
    have hs_eq0 : s = e (-aeval pM3 B) / e (aeval pM3 A) := by
      have hh : ∀ P : MvPolynomial (Fin 7) K, e (aeval pM3 P) = aeval (ptM3 K) P := fun P => by
        rw [ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> rfl
      dsimp only [s]; rw [map_neg, hh, hh]
    let ev1 : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 5) K :=
      aeval (update (X : Fin 5 → MvPolynomial (Fin 5) K) 1 (X 2))
    have hA1 : ev1 (aeval pM3 A) ≠ 0 := by
      intro hz; rw [aeval_comp_aeval] at hz
      have h1 := aeval_pivot_ne_zero_of_contains_level ha_ne
        (fun k => e (ev1 (pM3 k))) (fun k => ev1 (pM3 k)) (fun _ => rfl)
        ![X 0, X 1, X 1, X 2, X 2] (fun k => by fin_cases k <;> simp [pM3, ev1])
      exact h1 (by rw [← ratEmb_aeval, hz, map_zero])
    have hs_eq1 := hstep5 1 s hs1 _ _ hA_pM3 hs_eq0 (X 2) hA1
    let ev3 : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 5) K :=
      aeval (update (X : Fin 5 → MvPolynomial (Fin 5) K) 3 (X 4))
    have hA3 : ev3 (ev1 (aeval pM3 A)) ≠ 0 := by
      intro hz
      have hhz : aeval (fun k => ev3 (ev1 (pM3 k))) A = 0 := by
        rw [← aeval_comp_aeval, ← aeval_comp_aeval]; exact hz
      have h1 := aeval_pivot_ne_zero_of_contains_level ha_ne
        (fun k => e (ev3 (ev1 (pM3 k)))) (fun k => ev3 (ev1 (pM3 k))) (fun _ => rfl)
        ![X 0, X 1, X 1, X 2, X 2] (fun k => by fin_cases k <;> simp [pM3, ev1, ev3])
      exact h1 (by rw [← ratEmb_aeval]; change e _ = 0; rw [hhz, map_zero])
    have hs_eq3 := hstep5 3 s hs3 _ _ hA1 hs_eq1 (X 4) hA3
    have hcomp_lvl : ∀ P : MvPolynomial (Fin 7) K,
        e (ev3 (ev1 (aeval pM3 P))) = aeval (lowerLevel7 x z r) P := fun P => by
      dsimp only [ev1, ev3]; rw [aeval_comp_aeval, aeval_comp_aeval, ratEmb_aeval]
      apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> simp [pM3, lowerLevel7, x, z, r, e]
    have hA_xzr : aeval (lowerLevel7 x z r) A ≠ 0 := by
      rw [← hcomp_lvl]; exact fun h => hA3 (ratEmb_injective 5 (h.trans (map_zero _).symm))
    have hγr : evalUni (pderiv (1 : Fin 2) c₀₂) r ≠ 0 :=
      aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 4) (by simp [r, e, ratPDeriv_X]) hγ1 hγ_ne
    have hsol_xzr := lowerLevel7_sol_psi hGood.1 hfac hc_eq hdc1 x z r hγr
    rw [map_neg, map_neg, map_neg, hcomp_lvl, hcomp_lvl] at hs_eq3
    have hs_psi : s = psiVal c₀₂ r := by
      rw [hs_eq3, div_eq_iff hA_xzr]; linear_combination -hsol_xzr
    have hfM3_psi : aeval (ptM3 K) B + psiVal c₀₂ r * aeval (ptM3 K) A = 0 := by
      dsimp only [s] at hs_psi; rw [div_eq_iff hA_M3] at hs_psi; linear_combination -hs_psi
    exact not_fM3_eq_psi_of_d2_moving hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hfM3_psi
  -- Build injective field homomorphism `φh : LevelField K →+* RatField 5 K` sending `(x_L, p_L, q_L) ↦ (z, r, s)`!
  let uh : Fin 3 → RatField 5 K := ![z, r, s]
  have huh_inj : Function.Injective (aeval uh : MvPolynomial (Fin 3) K →ₐ[K] RatField 5 K) := by
    have hfrom : ∀ w : Fin 5, w ≠ 2 → w ≠ 4 → ratPDeriv w s ≠ 0 →
        Function.Injective (aeval uh : MvPolynomial (Fin 3) K →ₐ[K] RatField 5 K) := by
      intro w hw2 hw4 hws
      refine aeval_injective_of_jacDet_ne_zero uh ![2, 4, w] ?_
      have htri : Matrix.IsLowerTriangular
          (Matrix.of fun k j : Fin 3 => ratPDeriv ((![2, 4, w] : Fin 3 → Fin 5) j) (uh k)) := by
        dsimp only [uh]; generalize s = s'
        intro k j hkj; simp only [Matrix.of_apply]
        fin_cases k <;> fin_cases j <;>
          first | exact absurd hkj (by decide) | simp [z, r, e, ratPDeriv_X, hw2, hw4, hw2.symm, hw4.symm]
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_three]
      simp only [Matrix.of_apply, uh, z, r, e, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ratPDeriv_X, ↓reduceIte, one_mul]
      exact hws
    rcases hs_dep013 with h0 | h1 | h3
    · exact hfrom 0 (by decide) (by decide) h0
    · exact hfrom 1 (by decide) (by decide) h1
    · exact hfrom 3 (by decide) (by decide) h3
  let φh := fracLiftOfInj uh huh_inj
  have hφh_lvl : ∀ P : MvPolynomial (Fin 7) K, φh (aeval (lowerLevel7 x_L p_L q_L) P) =
      aeval (lowerLevel7 z r s) P := fun P => by
    have hh : φh.comp (aeval (lowerLevel7 x_L p_L q_L)).toRingHom =
        (aeval (lowerLevel7 z r s) : MvPolynomial (Fin 7) K →ₐ[K] RatField 5 K).toRingHom := by
      dsimp only [φh]
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact fracLiftOfInj_algebraMap_K _ _ c
      · intro j; fin_cases j <;> simp [lowerLevel7, x_L, p_L, q_L, emb, L, LevelField, fracLiftOfInj_algebraMap, uh]
    exact RingHom.congr_fun hh P
  have hφh_y : φh y_L = psiVal c₀₂ s := by
    set γ₂ := pderiv (1 : Fin 2) c₀₂
    set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    have hc₀A_eq : c₀A = rename midToRight γ₂ := by
      dsimp only [c₀A]; rw [hc_eq, pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 2)]
      · simp [midToRight, γ₂]
      · intro i _ hi; fin_cases i <;> simp [midToRight] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc₀B_eq : c₀B = rename midToRight δ₂ := by
      dsimp only [c₀B]; rw [hc_eq, aeval_rename, rename_eq_aeval_X, aeval_comp_aeval]
      apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp [midToRight, δ₂]
    dsimp only [y_L]; rw [hc₀A_eq, hc₀B_eq, aeval_rename, aeval_rename]
    have hcomp : (![p_L, q_L, 0] : Fin 3 → L) ∘ midToRight = ![q_L, 0] := by funext i; fin_cases i <;> rfl
    rw [hcomp]
    exact fracLiftOfInj_psiVal uh huh_inj c₀₂ 2
  -- Define the jets `m`, `n`, `h : Fin 7 → RatField 5 K` (indexed by `Fin 7`, so `k.succ` corresponds to 1-based `k+1`)!
  let m : Fin 7 → RatField 5 K := fun i =>
    -(aeval (ptM3 K) (pderiv i B) + s * aeval (ptM3 K) (pderiv i A)) / aeval (ptM3 K) A
  let n : Fin 7 → RatField 5 K := fun i =>
    -(aeval ν (pderiv i B) + psiVal c₀₂ s * aeval ν (pderiv i A)) / aeval ν A
  let h : Fin 7 → RatField 5 K := fun i =>
    -(aeval (lowerLevel7 z r s) (pderiv i B) + psiVal c₀₂ s * aeval (lowerLevel7 z r s) (pderiv i A)) /
      aeval (lowerLevel7 z r s) A
  have hh_eq_G : ∀ k : Fin 6, h k.succ = φh (G k) := fun k => by
    dsimp only [h, G, a_L]
    simp only [map_div₀, map_neg, map_add, map_mul, hφh_lvl, hφh_y, A, B]
  -- `n 3 = 0` (`n₃ = 0` in 1-based) by differentiating `hsol_M3phi` w.r.t. `X 2` (`r`)!
  have hn3 : n 3 = 0 := by
    have hder := congrArg (ratPDeriv 2) hsol_M3phi
    rw [ratPDeriv_zero, ratPDeriv_add, ratPDeriv_mul] at hder
    have hpsi2 : ratPDeriv 2 (psiVal c₀₂ (ratEmb 4 K (X 3))) = 0 := by
      have hγ3 : evalUni (pderiv (1 : Fin 2) c₀₂) (ratEmb 4 K (X 3)) ≠ 0 :=
        aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 3) (by simp [ratPDeriv_X]) hγ1 hγ_ne
      rw [ratPDeriv_psiVal 2 hc₂ hdc1 hγ3, ratPDeriv_X]; simp
    rw [hpsi2, mul_zero, add_zero, ratPDeriv_aeval, ratPDeriv_aeval] at hder
    have hsum : ∀ P : MvPolynomial (Fin 7) K,
        ∑ j : Fin 7, aeval (ptM3Phi c₀₂) (pderiv j P) * ratPDeriv 2 (ptM3Phi c₀₂ j) =
          aeval (ptM3Phi c₀₂) (pderiv 3 P) := fun P => by
      rw [Finset.sum_eq_single 3]
      · simp [ptM3Phi, ratPDeriv_X]
      · intro j _ hj3
        fin_cases j
        · simp [ptM3Phi, ratPDeriv_X]
        · simp [ptM3Phi, ratPDeriv_X]
        · simp [ptM3Phi, ratPDeriv_X]
        · exact absurd (by decide) hj3
        · have hγ1_4 : evalUni (pderiv (1 : Fin 2) c₀₂) (ratEmb 4 K (X 1)) ≠ 0 :=
            aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 1) (by simp [ratPDeriv_X]) hγ1 hγ_ne
          change aeval (ptM3Phi c₀₂) (pderiv 4 P) * ratPDeriv 2 (psiVal c₀₂ (ratEmb 4 K (X 1))) = 0
          rw [ratPDeriv_psiVal 2 hc₂ hdc1 hγ1_4, ratPDeriv_X]; simp
        · simp [ptM3Phi, ratPDeriv_X]
        · simp [ptM3Phi, ratPDeriv_X]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hsum] at hder
    have hφ := congrArg φ45 hder
    rw [map_zero, map_add, map_mul, hφ45_ν, hφ45_ν] at hφ
    have hpsi : φ45 (psiVal c₀₂ (ratEmb 4 K (X 3))) = psiVal c₀₂ s :=
      fracLiftOfInj_psiVal u4 hu4_inj c₀₂ 3
    rw [hpsi] at hφ
    dsimp only [n]; rw [hφ, neg_zero, zero_div]
  -- Also `∂₀ f(lowerLevel7) = 0` (at both `(x, p, q)` and `(z, r, s)`), since `ψ` is free of `X 0`!
  have hpd0_lvl : ∀ (u₀ u₁ u₂ : RatField 5 K), evalUni (pderiv (1 : Fin 2) c₀₂) u₂ ≠ 0 →
      aeval (lowerLevel7 u₀ u₁ u₂) (pderiv 0 B) + psiVal c₀₂ u₂ * aeval (lowerLevel7 u₀ u₁ u₂) (pderiv 0 A) = 0 := by
    intro u₀ u₁ u₂ hγ2
    have hpd0_level : aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2))) (pderiv 0 B) +
        y_L * aeval (lowerLevel7 (ratEmb 3 K (X 0)) (ratEmb 3 K (X 1)) (ratEmb 3 K (X 2))) (pderiv 0 A) = 0 := by
      have hd := congrArg (ratPDeriv 0) hsol_L
      rw [ratPDeriv_zero, ratPDeriv_add, ratPDeriv_mul] at hd
      have hy0_L : ratPDeriv 0 y_L = 0 := by
        dsimp only [y_L]
        have hc₀A_ne : aeval (![p_L, q_L, 0] : Fin 3 → L) c₀A ≠ 0 := by
          intro h0
          have hγ2_L : evalUni (pderiv (1 : Fin 2) c₀₂) q_L ≠ 0 :=
            aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 2) (by change ratPDeriv 2 (ratEmb 3 K (X 2)) ≠ 0; simp [ratPDeriv_X]) hγ1 hγ_ne
          have hc₀A_eq : c₀A = rename midToRight (pderiv (1 : Fin 2) c₀₂) := by
            dsimp only [c₀A]; rw [hc_eq, pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 2)]
            · simp [midToRight]
            · intro i _ hi; fin_cases i <;> simp [midToRight] at hi ⊢
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hc₀A_eq, aeval_rename] at h0
          have hcomp : (![p_L, q_L, 0] : Fin 3 → L) ∘ midToRight = ![q_L, 0] := by funext i; fin_cases i <;> rfl
          rw [hcomp] at h0; exact hγ2_L h0
        rw [ratPDeriv_div_eq_zero_iff _ _ _ hc₀A_ne, ratPDeriv_neg, ratPDeriv_aeval, ratPDeriv_aeval]
        have h0 : ∀ P : MvPolynomial (Fin 3) K,
            ∑ j : Fin 3, aeval (![p_L, q_L, 0] : Fin 3 → L) (pderiv j P) *
              ratPDeriv 0 ((![p_L, q_L, 0] : Fin 3 → L) j) = 0 := fun P =>
          Finset.sum_eq_zero fun j _ => by
            fin_cases j
            · change _ * ratPDeriv 0 (ratEmb 3 K (X 1)) = 0; simp [ratPDeriv_X]
            · change _ * ratPDeriv 0 (ratEmb 3 K (X 2)) = 0; simp [ratPDeriv_X]
            · simp [ratPDeriv_zero]
        rw [h0, h0]; ring
      rw [hy0_L, mul_zero, add_zero, ratPDeriv_aeval, ratPDeriv_aeval] at hd
      have hsum : ∀ P : MvPolynomial (Fin 7) K,
          ∑ j : Fin 7, aeval (lowerLevel7 x_L p_L q_L) (pderiv j P) * ratPDeriv 0 (lowerLevel7 x_L p_L q_L j) =
            aeval (lowerLevel7 x_L p_L q_L) (pderiv 0 P) := fun P => by
        rw [Finset.sum_eq_single 0]
        · change _ * ratPDeriv 0 (ratEmb 3 K (X 0)) = _; simp [ratPDeriv_X]
        · intro j _ hj0
          fin_cases j
          · exact absurd (by decide) hj0
          · change _ * ratPDeriv 0 (ratEmb 3 K (X 1)) = 0; simp [ratPDeriv_X]
          · change _ * ratPDeriv 0 (ratEmb 3 K (X 1)) = 0; simp [ratPDeriv_X]
          · change _ * ratPDeriv 0 (ratEmb 3 K (X 1)) = 0; simp [ratPDeriv_X]
          · change _ * ratPDeriv 0 (ratEmb 3 K (X 2)) = 0; simp [ratPDeriv_X]
          · change _ * ratPDeriv 0 (ratEmb 3 K (X 2)) = 0; simp [ratPDeriv_X]
          · change _ * ratPDeriv 0 (ratEmb 3 K (X 2)) = 0; simp [ratPDeriv_X]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, hsum] at hd; exact hd
    -- Clear `c₀A` in `MvPolynomial (Fin 3) K` and specialize to `(u₀, u₁, u₂)`!
    set γ₂ := pderiv (1 : Fin 2) c₀₂
    set δ₂ := aeval (update (X : Fin 2 → MvPolynomial (Fin 2) K) 1 0) c₀₂
    let pLvl3 : Fin 7 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 1, X 1, X 2, X 2, X 2]
    have hpoly : aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) γ₂ * aeval pLvl3 (pderiv 0 B) -
        aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) δ₂ * aeval pLvl3 (pderiv 0 A) = 0 := by
      apply ratEmb_injective 3
      have hγ2_L : evalUni γ₂ q_L ≠ 0 :=
        aeval_uni_ne_zero_of_ratPDeriv_ne_zero (i := 2) (by change ratPDeriv 2 (ratEmb 3 K (X 2)) ≠ 0; simp [ratPDeriv_X]) hγ1 hγ_ne
      have hy_psi : y_L = psiVal c₀₂ q_L := by
        have hc₀A_eq : c₀A = rename midToRight γ₂ := by
          dsimp only [c₀A]; rw [hc_eq, pderiv_rename_fin, Finset.sum_eq_single (1 : Fin 2)]
          · simp [midToRight, γ₂]
          · intro i _ hi; fin_cases i <;> simp [midToRight] at hi ⊢
          · intro h; exact absurd (Finset.mem_univ _) h
        have hc₀B_eq : c₀B = rename midToRight δ₂ := by
          dsimp only [c₀B]; rw [hc_eq, aeval_rename, rename_eq_aeval_X, aeval_comp_aeval]
          apply congrArg (fun v => aeval v _); funext i; fin_cases i <;> simp [midToRight, δ₂]
        dsimp only [y_L, psiVal, evalUni]; rw [hc₀A_eq, hc₀B_eq, aeval_rename, aeval_rename]
        have hcomp : (![p_L, q_L, 0] : Fin 3 → L) ∘ midToRight = ![q_L, 0] := by funext i; fin_cases i <;> rfl
        rw [hcomp]
      rw [hy_psi] at hpd0_level
      have hh1 : ∀ P : MvPolynomial (Fin 7) K, ratEmb 3 K (aeval pLvl3 P) = aeval (lowerLevel7 x_L p_L q_L) P := fun P => by
        rw [ratEmb_aeval]; apply congrArg (fun v => aeval v _); funext j; fin_cases j <;> rfl
      have hh2 : ∀ Q : MvPolynomial (Fin 2) K,
          ratEmb 3 K (aeval (![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) Q) = evalUni Q q_L := fun Q => by
        rw [ratEmb_aeval]; dsimp only [evalUni]; apply congrArg (fun v => aeval v _)
        funext j; fin_cases j <;> first | rfl | simp
      rw [map_zero, map_sub, map_mul, map_mul, hh1, hh1, hh2, hh2]
      dsimp only [psiVal] at hpd0_level
      have hmul := congrArg (evalUni γ₂ q_L * ·) hpd0_level
      rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hγ2_L] at hmul
      linear_combination hmul
    have hev := congrArg (aeval (![u₀, u₁, u₂] : Fin 3 → RatField 5 K)) hpoly
    rw [map_zero, map_sub, map_mul, map_mul,
      aeval_comp_aeval (P := γ₂), aeval_comp_aeval (P := pderiv 0 B),
      aeval_comp_aeval (P := δ₂), aeval_comp_aeval (P := pderiv 0 A)] at hev
    have hv1 : (fun i : Fin 7 => aeval (![u₀, u₁, u₂] : Fin 3 → RatField 5 K) (pLvl3 i)) = lowerLevel7 u₀ u₁ u₂ := by
      funext i; fin_cases i <;> simp [pLvl3, lowerLevel7]
    have hv2 : (fun i : Fin 2 => aeval (![u₀, u₁, u₂] : Fin 3 → RatField 5 K)
        ((![X 2, 0] : Fin 2 → MvPolynomial (Fin 3) K) i)) = ![u₂, 0] := by funext i; fin_cases i <;> simp
    rw [hv1, hv2] at hev
    have hmul : evalUni γ₂ u₂ * (aeval (lowerLevel7 u₀ u₁ u₂) (pderiv 0 B) +
        psiVal c₀₂ u₂ * aeval (lowerLevel7 u₀ u₁ u₂) (pderiv 0 A)) = 0 := by
      dsimp only [psiVal]
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hγ2]
      dsimp only [evalUni]; linear_combination hev
    exact (mul_eq_zero.mp hmul).resolve_left hγ2
  -- Dual-number perturbation engine on `z0 = ![x, p, p, p, z, q, q, r, q, r, r]`!
  let inl : RatField 5 K → DualNumber (RatField 5 K) := TrivSqZeroExt.inl
  let ε : DualNumber (RatField 5 K) := DualNumber.eps
  let z0 : Fin 11 → RatField 5 K := ![x, p, p, p, z, q, q, r, q, r, r]
  have hz0_0 : z0 ∘ lowerFaceMap 0 = lowerLevel7 x p q := by funext i; fin_cases i <;> rfl
  have hz0_1 : z0 ∘ lowerFaceMap 1 = ptM3 K := by funext i; fin_cases i <;> rfl
  have hz0_2 : z0 ∘ lowerFaceMap 2 = ptM3 K := by funext i; fin_cases i <;> rfl
  have hz0_3 : z0 ∘ lowerFaceMap 3 = ptM3 K := by funext i; fin_cases i <;> rfl
  -- Helper: perturbing a single coordinate `idx : Fin 11` by `ε` gives `T_i.snd = T_j.snd` for any `i, j : Fin 4`!
  have hdual_eq : ∀ (idx : Fin 11) (i j : Fin 4),
      let zD : Fin 11 → DualNumber (RatField 5 K) := fun k => inl (z0 k) + if k = idx then ε else 0
      let ySnd : Fin 4 → RatField 5 K := fun ℓ =>
        match ℓ with
        | 0 => -(∑ t : Fin 7, ((aeval (lowerLevel7 x p q) (pderiv t B) +
              psiVal c₀₂ q * aeval (lowerLevel7 x p q) (pderiv t A)) / aeval (lowerLevel7 x p q) A) *
            (if lowerFaceMap 0 t = idx then 1 else 0))
        | _ => ∑ t : Fin 7, m t * (if lowerFaceMap ℓ t = idx then 1 else 0)
      let upSnd : Fin 4 → Fin 7 → RatField 5 K := fun u t =>
        (upVec (fun k => if k = idx then (1 : RatField 5 K) else 0) ySnd u) t
      let jetOf : Fin 4 → Fin 7 → RatField 5 K := fun u => match u with | 3 => h | _ => n
      (∑ t : Fin 7, jetOf i t * upSnd i t) = (∑ t : Fin 7, jetOf j t * upSnd j t) := by
    intro idx i j zD ySnd upSnd jetOf
    have hzD_fst : ∀ k : Fin 11, (zD k).fst = z0 k := fun k => by
      dsimp only [zD, inl, ε, DualNumber.eps]; split_ifs <;> simp
    have hzD_snd : ∀ k : Fin 11, (zD k).snd = if k = idx then 1 else 0 := fun k => by
      dsimp only [zD, inl, ε, DualNumber.eps]; split_ifs <;> simp
    have hA_fst : ∀ ℓ : Fin 4, (aeval (zD ∘ lowerFaceMap ℓ) A).fst ≠ 0 := fun ℓ => by
      rw [aeval_dual_fst]
      have hv : (fun t => ((zD ∘ lowerFaceMap ℓ) t).fst) = z0 ∘ lowerFaceMap ℓ := funext fun t => hzD_fst _
      rw [hv]; fin_cases ℓ
      · simpa only [Fin.reduceFinMk, hz0_0] using hA_low5
      · simpa only [Fin.reduceFinMk, hz0_1] using hA_M3
      · simpa only [Fin.reduceFinMk, hz0_2] using hA_M3
      · simpa only [Fin.reduceFinMk, hz0_3] using hA_M3
    let uD : Fin 4 → (DualNumber (RatField 5 K))ˣ := fun ℓ => dualUnit (aeval (zD ∘ lowerFaceMap ℓ) A) (hA_fst ℓ)
    let yD : Fin 4 → DualNumber (RatField 5 K) := fun ℓ => -aeval (zD ∘ lowerFaceMap ℓ) B * ↑(uD ℓ)⁻¹
    have hy0_fst : (yD 0).fst = psiVal c₀₂ q := by
      dsimp only [yD, uD]; rw [dual_solve_fst]
      have hv : (fun t => ((zD ∘ lowerFaceMap 0) t).fst) = lowerLevel7 x p q := funext fun t => by
        change (zD _).fst = _; rw [hzD_fst]; fin_cases t <;> rfl
      rw [hv, div_eq_iff hA_low5]; linear_combination -hsol_low5
    have hy123_fst : ∀ ℓ : Fin 4, ℓ ≠ 0 → (yD ℓ).fst = s := fun ℓ hℓ => by
      dsimp only [yD, uD]; rw [dual_solve_fst]
      have hv : (fun t => ((zD ∘ lowerFaceMap ℓ) t).fst) = ptM3 K := funext fun t => by
        change (zD _).fst = _; rw [hzD_fst]; fin_cases ℓ <;> first | exact absurd rfl hℓ | (fin_cases t <;> rfl)
      rw [hv]
    have hy_snd : ∀ ℓ : Fin 4, (yD ℓ).snd = ySnd ℓ := fun ℓ => by
      dsimp only [yD, uD]; rw [dual_solve_snd]
      have hvs : ∀ t : Fin 7, ((zD ∘ lowerFaceMap ℓ) t).snd = if lowerFaceMap ℓ t = idx then 1 else 0 :=
        fun t => hzD_snd _
      fin_cases ℓ
      · simp only [Fin.reduceFinMk] at hvs ⊢
        have hv : (fun t => ((zD ∘ lowerFaceMap 0) t).fst) = lowerLevel7 x p q := funext fun t => by
          change (zD _).fst = _; rw [hzD_fst]; fin_cases t <;> rfl
        have hy0v : -aeval (lowerLevel7 x p q) (const7Free R) / aeval (lowerLevel7 x p q) (pivot7Free R) =
            psiVal c₀₂ q := by
          rw [div_eq_iff hA_low5]; linear_combination -hsol_low5
        simp only [hv, hvs, hy0v, ySnd, A, B, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      · simp only [Fin.reduceFinMk] at hvs ⊢
        have hv : (fun t => ((zD ∘ lowerFaceMap 1) t).fst) = ptM3 K := funext fun t => by
          change (zD _).fst = _; rw [hzD_fst]; fin_cases t <;> rfl
        simp only [hv, hvs, ySnd, m, s, A, B]
      · simp only [Fin.reduceFinMk] at hvs ⊢
        have hv : (fun t => ((zD ∘ lowerFaceMap 2) t).fst) = ptM3 K := funext fun t => by
          change (zD _).fst = _; rw [hzD_fst]; fin_cases t <;> rfl
        simp only [hv, hvs, ySnd, m, s, A, B]
      · simp only [Fin.reduceFinMk] at hvs ⊢
        have hv : (fun t => ((zD ∘ lowerFaceMap 3) t).fst) = ptM3 K := funext fun t => by
          change (zD _).fst = _; rw [hzD_fst]; fin_cases t <;> rfl
        simp only [hv, hvs, ySnd, m, s, A, B]
    have hup_fst : ∀ u : Fin 4, (fun t => (upVec zD yD u t).fst) = match u with | 3 => lowerLevel7 z r s | _ => ν := fun u => by
      funext t; fin_cases u <;> fin_cases t <;>
        simp [upVec, hzD_fst, hy0_fst, hy123_fst 1 (by decide), hy123_fst 2 (by decide),
          hy123_fst 3 (by decide), z0, ν, lowerLevel7]
    have hup_snd : ∀ u : Fin 4, (fun t => (upVec zD yD u t).snd) = upSnd u := fun u => by
      funext t; fin_cases u <;> fin_cases t <;>
        simp [upSnd, upVec, hzD_snd, hy_snd 0, hy_snd 1, hy_snd 2, hy_snd 3]
    have hup_A_fst : ∀ u : Fin 4, (aeval (upVec zD yD u) A).fst ≠ 0 := fun u => by
      rw [aeval_dual_fst, hup_fst u]; fin_cases u <;> first | exact hA_ν | exact hA_up4
    -- `T_u = -B(up_u) * A(up_u)⁻¹` in `D5`: cross identity `cross_identity_of_isUnit_lowerA` says `T_i = T_j`!
    have hcrD := cross_identity_of_isUnit_lowerA hGood.1 h7 hGood.2.2.2 zD uD (fun _ => rfl) i j
    let Ui : (DualNumber (RatField 5 K))ˣ := dualUnit (aeval (upVec zD yD i) A) (hup_A_fst i)
    let Uj : (DualNumber (RatField 5 K))ˣ := dualUnit (aeval (upVec zD yD j) A) (hup_A_fst j)
    have hTi_eq_Tj : -aeval (upVec zD yD i) B * ↑Ui⁻¹ = -aeval (upVec zD yD j) B * ↑Uj⁻¹ := by
      have h1 : (Ui : DualNumber (RatField 5 K)) * (Uj : DualNumber (RatField 5 K)) * (-aeval (upVec zD yD i) B * ↑Ui⁻¹ - -aeval (upVec zD yD j) B * ↑Uj⁻¹) = 0 := by
        have hi : (Ui : DualNumber (RatField 5 K)) * ↑Ui⁻¹ = 1 := Ui.mul_inv
        have hj : (Uj : DualNumber (RatField 5 K)) * ↑Uj⁻¹ = 1 := Uj.mul_inv
        have hcr' : (Uj : DualNumber (RatField 5 K)) * aeval (upVec zD yD i) B - (Ui : DualNumber (RatField 5 K)) * aeval (upVec zD yD j) B = 0 := by
          dsimp only [Ui, Uj, dualUnit]; linear_combination -hcrD
        linear_combination -hcr' - (Uj : DualNumber (RatField 5 K)) * aeval (upVec zD yD i) B * hi +
          (Ui : DualNumber (RatField 5 K)) * aeval (upVec zD yD j) B * hj
      have h0 : (Ui : DualNumber (RatField 5 K)) * ((Uj : DualNumber (RatField 5 K)) *
          (-aeval (upVec zD yD i) B * ↑Ui⁻¹ - -aeval (upVec zD yD j) B * ↑Uj⁻¹)) = 0 := by
        rw [← mul_assoc]; exact h1
      exact sub_eq_zero.mp (Uj.isUnit.mul_right_eq_zero.mp (Ui.isUnit.mul_right_eq_zero.mp h0))
    have hsnd_eq := congrArg TrivSqZeroExt.snd hTi_eq_Tj
    have hT_snd : ∀ u : Fin 4, (-aeval (upVec zD yD u) B * ↑(dualUnit (aeval (upVec zD yD u) A) (hup_A_fst u))⁻¹).snd =
        ∑ t : Fin 7, jetOf u t * upSnd u t := fun u => by
      have hup_snd' : ∀ t : Fin 7, (upVec zD yD u t).snd = upSnd u t := congrFun (hup_snd u)
      rw [dual_solve_snd, hup_fst u]
      simp only [hup_snd']
      fin_cases u
      · simp only [Fin.reduceFinMk]
        have hval : -aeval ν (const7Free R) / aeval ν (pivot7Free R) = psiVal c₀₂ s := by
          rw [div_eq_iff hA_ν]; linear_combination -hsol_ν
        simp only [hval, jetOf, n, A, B]
      · simp only [Fin.reduceFinMk]
        have hval : -aeval ν (const7Free R) / aeval ν (pivot7Free R) = psiVal c₀₂ s := by
          rw [div_eq_iff hA_ν]; linear_combination -hsol_ν
        simp only [hval, jetOf, n, A, B]
      · simp only [Fin.reduceFinMk]
        have hval : -aeval ν (const7Free R) / aeval ν (pivot7Free R) = psiVal c₀₂ s := by
          rw [div_eq_iff hA_ν]; linear_combination -hsol_ν
        simp only [hval, jetOf, n, A, B]
      · simp only [Fin.reduceFinMk]
        have hval : -aeval (lowerLevel7 z r s) (const7Free R) / aeval (lowerLevel7 z r s) (pivot7Free R) =
            psiVal c₀₂ s := by
          rw [div_eq_iff hA_up4]; linear_combination -hsol_up4
        simp only [hval, jetOf, h, A, B]
    dsimp only [Ui, Uj] at hsnd_eq
    rwa [hT_snd i, hT_snd j] at hsnd_eq
  -- Step A: `n 5 + n 6 = h 4 + h 5 + h 6` (perturb `idx = 0` (`x`) and `idx = 4` (`z`), since `m 0 ≠ 0 ∨ m 3 ≠ 0` by `hb1`)!
  have hn56_eq : n 5 + n 6 = h 4 + h 5 + h 6 := by
    have h0_eq : (n 5 + n 6 - (h 4 + h 5 + h 6)) * m 0 = 0 := by
      have hd := hdual_eq 0 0 3
      simp only [Fin.sum_univ_seven, upVec, lowerFaceMap, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hpd0_lvl x p q hγq, zero_div, zero_mul, ↓reduceIte, Fin.reduceEq,
        mul_zero, mul_one, add_zero, zero_add, neg_zero] at hd
      linear_combination hd
    have h3_eq : (n 5 + n 6 - (h 4 + h 5 + h 6)) * m 3 = 0 := by
      have hd := hdual_eq 4 0 3
      have hh0 : h 0 = 0 := by dsimp only [h]; rw [hpd0_lvl z r s hγs, neg_zero, zero_div]
      simp only [Fin.sum_univ_seven, upVec, lowerFaceMap, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hh0, ↓reduceIte, Fin.reduceEq, mul_zero, mul_one, add_zero, zero_add, neg_zero] at hd
      linear_combination hd
    have hm0_or_m3 : m 0 ≠ 0 ∨ m 3 ≠ 0 := by
      have hm_eq : ∀ (k : Fin 5) (t : Fin 7),
          (∀ j : Fin 7, j = t → ptM3 K j = e (X k)) →
          (∀ j : Fin 7, j ≠ t → ratPDeriv k (ptM3 K j) = 0) →
          ratPDeriv k s = m t := by
        intro k t ht1 ht2
        have h0 : ratPDeriv k s - m t = 0 := by
          have hsolM3 : aeval (ptM3 K) B + s * aeval (ptM3 K) A = 0 := by
            dsimp only [s]; rw [div_mul_cancel₀ _ hA_M3]; ring
          have hd := congrArg (ratPDeriv k) hsolM3
          rw [ratPDeriv_zero, ratPDeriv_add, ratPDeriv_mul, ratPDeriv_aeval, ratPDeriv_aeval] at hd
          have hsum : ∀ P : MvPolynomial (Fin 7) K,
              ∑ j : Fin 7, aeval (ptM3 K) (pderiv j P) * ratPDeriv k (ptM3 K j) = aeval (ptM3 K) (pderiv t P) := fun P => by
            rw [Finset.sum_eq_single t]
            · rw [ht1 t rfl, ratPDeriv_X]; simp
            · intro j _ hjt; rw [ht2 j hjt, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum, hsum] at hd
          apply mul_left_cancel₀ hA_M3
          rw [mul_zero, mul_sub]
          dsimp only [m]
          rw [mul_div_cancel₀ _ hA_M3]
          linear_combination hd
        exact sub_eq_zero.mp h0
      rcases hb1 with h0 | h2
      · left; rw [← hm_eq 0 0 (fun j hj => by subst hj; rfl)
          (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [ptM3, ratPDeriv_X])]; exact h0
      · right; rw [← hm_eq 2 3 (fun j hj => by subst hj; rfl)
          (fun j hj => by fin_cases j <;> first | exact absurd (by decide) hj | simp [ptM3, ratPDeriv_X])]; exact h2
    rcases hm0_or_m3 with hm0 | hm3
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h0_eq).resolve_right hm0)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h3_eq).resolve_right hm3)
  -- Step B: Perturb `x₁₄ = r + ε` (`idx = 7`) and compare `up-1` (0) vs `up-4` (3): `h 1 = h 6 * m 5`!
  have hh1_eq : h 1 = h 6 * m 5 := by
    have hd := hdual_eq 7 0 3
    simp only [Fin.sum_univ_seven, upVec, lowerFaceMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hn3, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, mul_one, add_zero, zero_add, neg_zero] at hd
    linear_combination -hd + m 5 * hn56_eq
  -- Step C: Perturb `x₃₄ = r + ε` (`idx = 10`) and compare `up-3` (2) vs `up-4` (3): `h 3 = h 4 * m 6`!
  have hh3_eq : h 3 = h 4 * m 6 := by
    have hd := hdual_eq 10 2 3
    simp only [Fin.sum_univ_seven, upVec, lowerFaceMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hn3, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, mul_one, add_zero, zero_add, neg_zero] at hd
    linear_combination -hd + m 6 * hn56_eq
  -- Conclude the 3 remaining parts of Lemma 9.2!
  -- 1)))))))) `G 0 = 0`:
  have hG0 : G 0 = 0 := by
    by_contra h0
    have hh1_ne : h 1 ≠ 0 := by
      rw [show (1 : Fin 7) = (0 : Fin 6).succ from rfl, hh_eq_G 0]
      exact fun hz => h0 (φh.injective (hz.trans (map_zero _).symm))
    have hh6_ne : h 6 ≠ 0 := fun hz => hh1_ne (by rw [hh1_eq, hz, zero_mul])
    have hm5_ne : m 5 ≠ 0 := fun hz => hh1_ne (by rw [hh1_eq, hz, mul_zero])
    have hG5_ne : G 5 ≠ 0 := fun hz => hh6_ne (by
      rw [show (6 : Fin 7) = (5 : Fin 6).succ from rfl, hh_eq_G 5, hz, map_zero])
    rcases h1252 with h5 | h6
    · -- `h5` says `(A ∂₅ B = B ∂₅ A)|_{L₁₂}`, so restricting to `M₃ ⊂ L₁₂` gives `m 5 = 0`, contradicting `hm5_ne`!
      have hev := congrArg (aeval (ptM3 K)) h5
      simp only [map_mul, aeval_comp_aeval] at hev
      have hcomp : (fun i : Fin 7 => aeval (ptM3 K) (restrictL12 K i)) = ptM3 K := by
        funext i; fin_cases i <;> simp [restrictL12, ptM3]
      rw [hcomp] at hev
      have hsolM3 : aeval (ptM3 K) B + s * aeval (ptM3 K) A = 0 := by
        dsimp only [s]; rw [div_mul_cancel₀ _ hA_M3]; ring
      apply hm5_ne
      dsimp only [m]; rw [div_eq_zero_iff]; left
      have hmul : aeval (ptM3 K) A * (-(aeval (ptM3 K) (pderiv 5 B) + s * aeval (ptM3 K) (pderiv 5 A))) = 0 := by
        linear_combination -hev - aeval (ptM3 K) (pderiv 5 A) * hsolM3
      exact (mul_eq_zero.mp hmul).resolve_left hA_M3
    · exact hG5_ne (grad_zero_of_restrictL12_wronskian hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne 5 h6)
  -- 2) `G 2 ≠ 0 → G 3 ≠ 0`:
  have hG23 : G 2 ≠ 0 → G 3 ≠ 0 := by
    intro h2 h3
    have hh3_ne : h 3 ≠ 0 := by
      rw [show (3 : Fin 7) = (2 : Fin 6).succ from rfl, hh_eq_G 2]
      exact fun hz => h2 (φh.injective (hz.trans (map_zero _).symm))
    have hh4_0 : h 4 = 0 := by
      rw [show (4 : Fin 7) = (3 : Fin 6).succ from rfl, hh_eq_G 3, h3, map_zero]
    exact hh3_ne (by rw [hh3_eq, hh4_0, zero_mul])
  -- 3) `G 2 = 0 → G 3 * G 5 = 0`:
  have hG2_35 : G 2 = 0 → G 3 * G 5 = 0 := by
    intro h2
    by_cases h3 : G 3 = 0
    · rw [h3, zero_mul]
    · have hh3_0 : h 3 = 0 := by
        rw [show (3 : Fin 7) = (2 : Fin 6).succ from rfl, hh_eq_G 2, h2, map_zero]
      have hh4_ne : h 4 ≠ 0 := by
        rw [show (4 : Fin 7) = (3 : Fin 6).succ from rfl, hh_eq_G 3]
        exact fun hz => h3 (φh.injective (hz.trans (map_zero _).symm))
      have hm6_0 : m 6 = 0 := (mul_eq_zero.mp (hh3_eq.symm.trans hh3_0)).resolve_left hh4_ne
      -- Specialize `(A ∂₆ B - B ∂₆ A)|_{M₃} = 0` to `Λ ⊂ M₃` to get `G 5 = 0`!
      have hG5 : G 5 = 0 := by
        dsimp only [m] at hm6_0
        have hnum : aeval (ptM3 K) (pderiv 6 B) + s * aeval (ptM3 K) (pderiv 6 A) = 0 := by
          have := (div_eq_zero_iff.mp hm6_0).resolve_right hA_M3
          linear_combination -this
        have hsolM3 : aeval (ptM3 K) B + s * aeval (ptM3 K) A = 0 := by
          dsimp only [s]; rw [div_mul_cancel₀ _ hA_M3]; ring
        let pM3 : Fin 7 → MvPolynomial (Fin 5) K := ![X 0, X 1, X 1, X 2, X 3, X 4, X 4]
        have hW6_poly : aeval pM3 (A * pderiv 6 B - B * pderiv 6 A) = 0 := by
          apply ratEmb_injective 5
          rw [map_zero, ratEmb_aeval]
          have hpt : (fun j => e (pM3 j)) = ptM3 K := by funext j; fin_cases j <;> rfl
          rw [hpt, map_sub, map_mul, map_mul]
          linear_combination aeval (ptM3 K) A * hnum - aeval (ptM3 K) (pderiv 6 A) * hsolM3
        have hspec := congrArg (aeval (![x_L, p_L, p_L, q_L, q_L] : Fin 5 → L)) hW6_poly
        rw [map_zero, aeval_comp_aeval] at hspec
        have hv : (fun j : Fin 7 => aeval (![x_L, p_L, p_L, q_L, q_L] : Fin 5 → L) (pM3 j)) =
            lowerLevel7 x_L p_L q_L := by funext j; fin_cases j <;> simp [pM3, lowerLevel7]
        rw [hv, map_sub, map_mul, map_mul] at hspec
        dsimp only [G]; rw [div_eq_zero_iff]; left
        have hmul : a_L * (-(aeval (lowerLevel7 x_L p_L q_L) (pderiv 6 B) +
            y_L * aeval (lowerLevel7 x_L p_L q_L) (pderiv 6 A))) = 0 := by
          linear_combination -hspec - aeval (lowerLevel7 x_L p_L q_L) (pderiv 6 A) * hsol_L
        exact (mul_eq_zero.mp hmul).resolve_left ha_ne
      rw [hG5, mul_zero]
  exact ⟨hG0, hG23, hG2_35, hG45⟩

/-- Mirrored **Lemma 9.2** via `Symmetry.gen 2`:
Under `(H1)(b1)` for a nonconstant-exit D2 `GoodRule R`, at the generic level datum:
`G 2 = 0 ∧ (G 0 ≠ 0 → G 5 ≠ 0) ∧ (G 0 = 0 → G 3 * G 5 = 0) ∧ G 3 * G 4 = 0`. -/
theorem lemma92_of_h1_b1 [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0)
    (hb1 : H1b1 R) :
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
    G 2 = 0 ∧ (G 0 ≠ 0 → G 5 ≠ 0) ∧ (G 0 = 0 → G 3 * G 5 = 0) ∧ G 3 * G 4 = 0 := by
  intro L emb x p q c₀A c₀B y a G
  have hb1' : H3b1 (rename (Symmetry.gen 2) R) := (h3b1_rename_gen2_iff hGood.1).mpr hb1
  have hres := lemma92_of_h3_b1 (goodRule_rename_gen2 hGood)
    ((levelPoly_rename_gen2 R).trans hfac) hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hb1'
  have hpd : ∀ (P : MvPolynomial (Fin 7) K) (k : Fin 6),
      aeval (lowerLevel7 x p q) (pderiv k.succ (rename rev7 P)) =
        aeval (lowerLevel7 x p q) (pderiv (rev7.symm k.succ) P) := fun P k => by
    rw [pderiv_rename_equiv, aeval_rename, lowerLevel7_comp_rev7]
  dsimp only at hres
  rw [pivot7Free_rename_gen2 hGood.1, const7Free_rename_gen2 hGood.1,
    aeval_rename, lowerLevel7_comp_rev7, hpd, hpd, hpd, hpd, hpd, hpd, hpd, hpd, hpd, hpd] at hres
  simp only [show rev7.symm (Fin.succ 0) = Fin.succ 2 from rfl,
    show rev7.symm (Fin.succ 2) = Fin.succ 0 from rfl,
    show rev7.symm (Fin.succ 3) = Fin.succ 5 from rfl,
    show rev7.symm (Fin.succ 4) = Fin.succ 4 from rfl,
    show rev7.symm (Fin.succ 5) = Fin.succ 3 from rfl] at hres
  refine ⟨hres.1, hres.2.1, fun h0 => ?_, ?_⟩
  · have := hres.2.2.1 h0; linear_combination this
  · have := hres.2.2.2; linear_combination this

end Lemma92

/-! ## Section 4: Theorem 9.3 (Unconditional Nonconstant-Exit D2 First-Order Table) -/

section Theorem93

variable {K : Type*} [Field K]

/-- **Theorem 9.3 (factorized form, `o2-rds-astra.md` §9)**:
For any nonconstant-exit D2 `GoodRule R` with unpacked factorization `(S₀, c₀, c₀₂, ς_rem)`,
the generic lower level gradient `G : Fin 6 → LevelField K` (together with the blindness and
`(H3)`/`(H1)` identities in the three edge cases) falls into one of the six exact cases:
1. **Right mixed**: `G 0 = 0 ∧ G 1 ≠ 0 ∧ G 2 = -G 1 ∧ G 3 ≠ 0 ∧ G 4 = 0 ∧ G 5 ≠ 0`
2. **Left mixed**: `G 0 ≠ 0 ∧ G 1 = -G 0 ∧ G 2 = 0 ∧ G 3 ≠ 0 ∧ G 4 = 0 ∧ G 5 ≠ 0`
3. **Pure level-2**: `G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 ≠ 0 ∧ G 5 ≠ 0`
4. **Middle edge**: `G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 = 0 ∧ G 4 ≠ 0 ∧ G 5 = 0` + `L₁₂`/`L₂₃`
   blindness + cleared `(H3)` and `(H1)` identities
5. **Outer edge `e₄`**: `G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 ≠ 0 ∧ G 4 = 0 ∧ G 5 = 0` + `L₂₃`
   blindness (`∂₅ f = 0`) + cleared `(H1)` identities
6. **Outer edge `e₆`**: `G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 = 0 ∧ G 4 = 0 ∧ G 5 ≠ 0` + `L₁₂`
   blindness (`∂₅ f = 0`) + cleared `(H3)` identities. -/
theorem d2_moving_firstOrder_table_of_factorization [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R)
    {S₀ c₀ : MvPolynomial (Fin 3) K} {c₀₂ ς_rem : MvPolynomial (Fin 2) K}
    (hfac : levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀)
    (hS₀ : Irreducible S₀) (hS₀_d2 : S₀.degreeOf 2 = 0)
    (hc₀ : Irreducible c₀) (hc₂ : Irreducible c₀₂)
    (hc_eq : c₀ = rename midToRight c₀₂)
    (hdc0 : 1 ≤ c₀₂.degreeOf 0) (hdc1 : c₀₂.degreeOf 1 = 1) (hrem_ne : ς_rem ≠ 0) :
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
        aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM3PhiCleared c₀₂ A = 0) := by
  intro L emb x p q c₀A c₀B y a G A B γ₂ δ₂
  have hdat := d2_moving_generic_levelDatum hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne
  obtain ⟨_, _, _, hG123, hG456, _, _, _, _, _⟩ := hdat
  -- Helper builders for Cases 4, 5, 6 once the edge vanishing + `(H3)`/`(H1)` hypotheses are established:
  have mkCase4 : H3b1 R → H1b1 R → G 0 = 0 → G 1 = 0 → G 2 = 0 → G 3 = 0 → G 4 ≠ 0 → G 5 = 0 →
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
          aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM1PhiCleared c₀₂ A = 0) := by
    intro h3 h1 h0 h1' h2 h3' h4 h5
    have hL12 : aeval (restrictL12 K) A * aeval (restrictL12 K) (pderiv 6 B) =
        aeval (restrictL12 K) B * aeval (restrictL12 K) (pderiv 6 A) := by
      rcases prop1252_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne h3 with h5L | h6L
      · exact absurd (grad_zero_of_restrictL12_wronskian hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne 4 h5L) h4
      · exact h6L
    have hL23 : aeval (restrictL23 K) A * aeval (restrictL23 K) (pderiv 4 B) =
        aeval (restrictL23 K) B * aeval (restrictL23 K) (pderiv 4 A) := by
      rcases prop1252_of_h1_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne h1 with h4L | h5L
      · exact h4L
      · exact absurd (grad_zero_of_restrictL23_wronskian hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne 4 h5L) h4
    obtain ⟨hA3, hsol3⟩ := lemma943_cleared_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne h3
    obtain ⟨hA1, hsol1⟩ := lemma943_cleared_of_h1_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne h1
    exact ⟨h0, h1', h2, h3', h4, h5, hL12, hL23, hA3, hsol3, hA1, hsol1⟩
  have mkCase5 : H1b1 R → G 0 = 0 → G 1 = 0 → G 2 = 0 → G 3 ≠ 0 → G 4 = 0 → G 5 = 0 →
      (G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 ≠ 0 ∧ G 4 = 0 ∧ G 5 = 0 ∧
        aeval (restrictL23 K) A * aeval (restrictL23 K) (pderiv 5 B) =
          aeval (restrictL23 K) B * aeval (restrictL23 K) (pderiv 5 A) ∧
        evalM1PhiCleared c₀₂ A ≠ 0 ∧
        aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂ * evalM1PhiCleared c₀₂ B -
          aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM1PhiCleared c₀₂ A = 0) := by
    intro h1 h0 h1' h2 h3' h4 h5
    have hL23 : aeval (restrictL23 K) A * aeval (restrictL23 K) (pderiv 5 B) =
        aeval (restrictL23 K) B * aeval (restrictL23 K) (pderiv 5 A) := by
      rcases prop1252_of_h1_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne h1 with h4L | h5L
      · exact absurd (grad_zero_of_restrictL23_wronskian hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne 3 h4L) h3'
      · exact h5L
    obtain ⟨hA1, hsol1⟩ := lemma943_cleared_of_h1_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne h1
    exact ⟨h0, h1', h2, h3', h4, h5, hL23, hA1, hsol1⟩
  have mkCase6 : H3b1 R → G 0 = 0 → G 1 = 0 → G 2 = 0 → G 3 = 0 → G 4 = 0 → G 5 ≠ 0 →
      (G 0 = 0 ∧ G 1 = 0 ∧ G 2 = 0 ∧ G 3 = 0 ∧ G 4 = 0 ∧ G 5 ≠ 0 ∧
        aeval (restrictL12 K) A * aeval (restrictL12 K) (pderiv 5 B) =
          aeval (restrictL12 K) B * aeval (restrictL12 K) (pderiv 5 A) ∧
        evalM3PhiCleared c₀₂ A ≠ 0 ∧
        aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) γ₂ * evalM3PhiCleared c₀₂ B -
          aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM3PhiCleared c₀₂ A = 0) := by
    intro h3 h0 h1' h2 h3' h4 h5
    have hL12 : aeval (restrictL12 K) A * aeval (restrictL12 K) (pderiv 5 B) =
        aeval (restrictL12 K) B * aeval (restrictL12 K) (pderiv 5 A) := by
      rcases prop1252_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne h3 with h5L | h6L
      · exact h5L
      · exact absurd (grad_zero_of_restrictL12_wronskian hGood.1 hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne 5 h6L) h5
    obtain ⟨hA3, hsol3⟩ := lemma943_cleared_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne h3
    exact ⟨h0, h1', h2, h3', h4, h5, hL12, hA3, hsol3⟩
  -- Case split on `(H3)(b1)` and `(H1)(b1)` (the four rows of Theorem 9.3)!
  by_cases hH3 : H3b1 R
  · obtain ⟨hG0, h23, h2_35, h45⟩ := lemma92_of_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hH3
    by_cases hH1 : H1b1 R
    · -- Row 1: `(H3)` and `(H1)` → one of the three edges `e₄`, `e₅`, `e₆`!
      obtain ⟨hG2, _, _, h34⟩ := lemma92_of_h1_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hH1
      have hG1 : G 1 = 0 := by linear_combination hG123 - hG0 - hG2
      have h35 : G 3 * G 5 = 0 := h2_35 hG2
      by_cases h3 : G 3 = 0
      · by_cases h4 : G 4 = 0
        · have h5 : G 5 ≠ 0 := fun h5 => hG456 (by change G 3 + G 4 + G 5 = 0; rw [h3, h4, h5]; ring)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mkCase6 hH3 hG0 hG1 hG2 h3 h4 h5)))))
        · have h5 : G 5 = 0 := (mul_eq_zero.mp h45).resolve_left h4
          exact Or.inr (Or.inr (Or.inr (Or.inl (mkCase4 hH3 hH1 hG0 hG1 hG2 h3 h4 h5))))
      · have h4 : G 4 = 0 := (mul_eq_zero.mp h34).resolve_left h3
        have h5 : G 5 = 0 := (mul_eq_zero.mp h35).resolve_left h3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkCase5 hH1 hG0 hG1 hG2 h3 h4 h5)))))
    · -- Row 2: `(H3)` and `¬(H1)` → outer edge `e₆` or right mixed!
      obtain ⟨_, hG5⟩ := lemma91_of_not_h1_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hH1
      have hG4 : G 4 = 0 := (mul_eq_zero.mp h45).resolve_right hG5
      by_cases hG2 : G 2 = 0
      · have hG1 : G 1 = 0 := by linear_combination hG123 - hG0 - hG2
        have hG3 : G 3 = 0 := (mul_eq_zero.mp (h2_35 hG2)).resolve_right hG5
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mkCase6 hH3 hG0 hG1 hG2 hG3 hG4 hG5)))))
      · have hG3 : G 3 ≠ 0 := h23 hG2
        have hG2_eq : G 2 = -G 1 := by linear_combination hG123 - hG0
        have hG1 : G 1 ≠ 0 := fun h1 => hG2 (by rw [hG2_eq, h1, neg_zero])
        exact Or.inl ⟨hG0, hG1, hG2_eq, hG3, hG4, hG5⟩
  · obtain ⟨hG2, hG3⟩ := lemma91_of_not_h3_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hH3
    by_cases hH1 : H1b1 R
    · -- Row 3: `¬(H3)` and `(H1)` → outer edge `e₄` or left mixed!
      obtain ⟨_, h05, h0_35, h34⟩ := lemma92_of_h1_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hH1
      have hG4 : G 4 = 0 := (mul_eq_zero.mp h34).resolve_left hG3
      by_cases hG0 : G 0 = 0
      · have hG1 : G 1 = 0 := by linear_combination hG123 - hG0 - hG2
        have hG5 : G 5 = 0 := (mul_eq_zero.mp (h0_35 hG0)).resolve_left hG3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkCase5 hH1 hG0 hG1 hG2 hG3 hG4 hG5)))))
      · have hG5 : G 5 ≠ 0 := h05 hG0
        have hG1_eq : G 1 = -G 0 := by linear_combination hG123 - hG2
        exact Or.inr (Or.inl ⟨hG0, hG1_eq, hG2, hG3, hG4, hG5⟩)
    · -- Row 4: `¬(H3)` and `¬(H1)` → pure level-2 (`G 0 = G 1 = G 2 = 0`, `G 3 ≠ 0`, `G 5 ≠ 0`)!
      obtain ⟨hG0, hG5⟩ := lemma91_of_not_h1_b1 hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne hH1
      have hG1 : G 1 = 0 := by linear_combination hG123 - hG0 - hG2
      exact Or.inr (Or.inr (Or.inl ⟨hG0, hG1, hG2, hG3, hG5⟩))

/-- **Theorem 9.3 (`d2_moving_firstOrder_table`)**:
Given any `GoodRule R` with `IsD2MovingShape R` over `[Field K] [CharZero K]`, unpacking
`(S₀, c₀, c₀₂, ς_rem)` via `unpack_d2_moving`, the generic lower level gradient `G : Fin 6 → LevelField K`
of `d2_moving_generic_levelDatum` falls into one of the six exact cases (right mixed, left mixed,
pure level-2, middle edge with `L₁₂`/`L₂₃` blindness and `(H3)`/`(H1)`, outer edge `e₄` with `L₂₃`
blindness and `(H1)`, or outer edge `e₆` with `L₁₂` blindness and `(H3)`). -/
theorem d2_moving_firstOrder_table [CharZero K] {R : MvPolynomial (Fin 8) K}
    (hGood : GoodRule R) (hMov : IsD2MovingShape R) :
    ∃ (S₀ c₀ : MvPolynomial (Fin 3) K) (c₀₂ ς_rem : MvPolynomial (Fin 2) K),
      levelPoly R = rename embLeft S₀ * rename embMid (c₀₂ * ς_rem) * rename embRight c₀ ∧
      Irreducible S₀ ∧ S₀.degreeOf 0 = 1 ∧ S₀.degreeOf 2 = 0 ∧
      Irreducible c₀ ∧ Irreducible c₀₂ ∧
      c₀ = rename midToRight c₀₂ ∧
      1 ≤ c₀₂.degreeOf 0 ∧ c₀₂.degreeOf 0 ≤ 2 ∧ c₀₂.degreeOf 1 = 1 ∧
      ς_rem ≠ 0 ∧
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
      ((G 0 = 0 ∧ G 1 ≠ 0 ∧ G 2 = -G 1 ∧ G 3 ≠ 0 ∧ G 4 = 0 ∧ G 5 ≠ 0) ∨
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
          aeval (![X 3, 0] : Fin 2 → MvPolynomial (Fin 4) K) δ₂ * evalM3PhiCleared c₀₂ A = 0)) := by
  obtain ⟨S₀, c₀, c₀₂, ς_rem, hfac, hS₀, hS₀_d0, hS₀_d2, hc₀, hc₂, hc_eq, hdc0, hdc0_le, hdc1, hrem_ne, _⟩ :=
    unpack_d2_moving hMov
  exact ⟨S₀, c₀, c₀₂, ς_rem, hfac, hS₀, hS₀_d0, hS₀_d2, hc₀, hc₂, hc_eq, hdc0, hdc0_le, hdc1, hrem_ne,
    d2_moving_firstOrder_table_of_factorization hGood hfac hS₀ hS₀_d2 hc₀ hc₂ hc_eq hdc0 hdc1 hrem_ne⟩

end Theorem93

end

end IntegrableSystems.CubeType.O2ResidualD2Moving
