module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1ClassPt
public import IntegrableSystems.Classification.CubeTypeO2ConjS1PolarRel
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ClassScale

/-!
# All-pairs bridge for `Thm55Excl` class certificates (`ClassAllPairs`)

Bridges `PairCons` (which states `crossPolyV2 0 j = 0` for `j : Fin 4`) to `PairConsAll`
(`crossPolyV2 i j = 0` for all `i, j : Fin 4`) and to the pointwise equation `bRule_pair_eq_ij`
for arbitrary pairs `(i, j)`.

* `bRule_pair_eq_ij`: pointwise cleared pair equation at `(i, j)` from `PairConsAll`.
* `upperAV2_zero_eval_eq`: if `upperAV2 (tab Plo) (tab Pup) 0 = 0`, then at any point `z` with
  nonzero lower slopes entering upper face `0`, the upper `X₇`-slope vanishes.
* `class34x34_allPairs_or_L`: for `(34, 34)` (`l = l' = ![1, -1, 0, 1]`), either `PairConsAll`
  holds, or `lamLin l ∣ bRule l e κ` (Case (L)), verified at 5 explicit integer points.
* `class16x1236_allPairs_or_L`: for `(16, 1236)` (`l = ![0, 1, 1, -1], l' = ![0, 0, 1, -1]`),
  either `PairConsAll` holds, or `lamLin l ∣ bRule l e κ` (Case (L)), verified at 5 explicit
  integer points.
* `class16x16_allPairs`: for `(16, 16)` (`l = l' = ![0, 1, 1, -1]`), `upperAV2 ... 0 ≠ 0`
  unconditionally (verified at 6 explicit integer points), so `PairCons → PairConsAll`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-- Pointwise pair equation for any pair `(i, j)` of upper faces from `∀ i j, crossPolyV2 ... i j = 0`. -/
theorem bRule_pair_eq_ij {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (h : ∀ i j, crossPolyV2 (tab (bRule l e κ)) (tab (bRule l' e' κ')) i j = 0)
    (z : Fin 11 → K) (i j : Fin 4)
    (hi : ∀ k, lowA (evalP (bRule l e κ)) z (upLow i k) ≠ 0)
    (hj : ∀ k, lowA (evalP (bRule l e κ)) z (upLow j k) ≠ 0) :
    dProd (evalP (bRule l e κ)) z i * dProd (evalP (bRule l e κ)) z j *
        (evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z i 0) *
            (evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z j 1) -
              evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z j 0)) -
          evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z j 0) *
            (evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z i 1) -
              evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z i 0))) = 0 := by
  rw [← eval_crossPolyV2_tab (multiAffine_bRule l e κ) (multiAffine_bRule l' e' κ') z i j hi hj]
  have := congrArg (MvPolynomial.eval z) (h i j)
  rw [map_zero] at this
  exact this

/-- If `upperAV2 (tab (bRule l e κ)) (tab (bRule l' e' κ')) 0 = 0`, then at any point `z` with
nonzero lower slopes on face `0`, the upper `X₇`-slope on face `0` vanishes. -/
theorem upperAV2_zero_eval_bRule {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (hA0 : upperAV2 (tab (bRule l e κ)) (tab (bRule l' e' κ')) 0 = 0) (z : Fin 11 → K)
    (hlow : ∀ k, lowA (evalP (bRule l e κ)) z (upLow 0 k) ≠ 0) :
    evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z 0 1) -
      evalP (bRule l' e' κ') (upVec (evalP (bRule l e κ)) z 0 0) = 0 := by
  by_contra hne
  exact t48upperAV2_ne_of_eval (multiAffine_bRule l e κ) (multiAffine_bRule l' e' κ') z hlow hne hA0

/-- For `(34, 34)` (`l = l' = ![1, -1, 0, 1]`), `PairCons` gives either all pairs `crossPolyV2 i j = 0`,
or directly Case (L) (`lamLin l ∣ bRule l e κ`). -/
theorem class34x34_allPairs_or_L [CharZero K] {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (h : PairCons (bRule ![1, -1, 0, 1] e κ) (bRule ![1, -1, 0, 1] e' κ')) :
    (∀ i j, crossPolyV2 (tab (bRule ![1, -1, 0, 1] e κ)) (tab (bRule ![1, -1, 0, 1] e' κ')) i j = 0) ∨
      ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
        bRule ![1, -1, 0, 1] e κ = lamLin ![1, -1, 0, 1] * ℓ := by
  by_cases hA0 : upperAV2 (tab (bRule ![1, -1, 0, 1] e κ)) (tab (bRule ![1, -1, 0, 1] e' κ')) 0 = 0
  · right
    have pt0 := upperAV2_zero_eval_bRule hA0 (![0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0] : Fin 11 → K)
      (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
    have pt1 := upperAV2_zero_eval_bRule hA0 (![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] : Fin 11 → K)
      (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
    have pt2 := upperAV2_zero_eval_bRule hA0 (![0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0] : Fin 11 → K)
      (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
    have pt3 := upperAV2_zero_eval_bRule hA0 (![0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0] : Fin 11 → K)
      (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
    have pt4 := upperAV2_zero_eval_bRule hA0 (![0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0] : Fin 11 → K)
      (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
    simp only [upVec, sTop, lowB, lowA_bRule, evalP_bRule, upLow, lowerVecVal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at pt0 pt1 pt2 pt3 pt4
    have hk10 : κ 1 0 = -1 := by linear_combination pt0
    have hk00 : κ 0 0 = 1 := by linear_combination -pt1
    have he2 : e 2 = -1 := by linear_combination pt2
    have hk01 : κ 0 1 = 0 := by linear_combination (1 / 2 : K) * pt3 - hk00 - he2
    have hk11 : κ 1 1 = 0 := by linear_combination -(3 / 2 : K) * pt4 + he2 - hk10
    have hq : bRule ![1, -1, 0, 1] e κ = lamLin ![1, -1, 0, 1] *
        (X 7 - C (e 0) * X 0 - C (e 1) * X 3 + X 6 + (X 4 - X 6) : MvPolynomial (Fin 8) K) := by
      have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
      apply MvPolynomial.funext; intro x
      simp only [bRule, lamLin, map_add, map_sub, map_mul, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk10, hk00, he2, hk01, hk11]
      ring
    have hl0 : (![1, -1, 0, 1] : Fin 4 → K) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
    exact ⟨_, deg_of_bRule_eq hl0 hq, hq⟩
  · left
    exact t48pairCons_allPairs h hA0

/-- For `(16, 1236)` (`l = ![0, 1, 1, -1], l' = ![0, 0, 1, -1]`), `PairCons` gives either all pairs
`crossPolyV2 i j = 0`, or directly Case (L) (`lamLin l ∣ bRule l e κ`). -/
theorem class16x1236_allPairs_or_L [CharZero K] {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (h : PairCons (bRule ![0, 1, 1, -1] e κ) (bRule ![0, 0, 1, -1] e' κ')) :
    (∀ i j, crossPolyV2 (tab (bRule ![0, 1, 1, -1] e κ)) (tab (bRule ![0, 0, 1, -1] e' κ')) i j = 0) ∨
      ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
        bRule ![0, 1, 1, -1] e κ = lamLin ![0, 1, 1, -1] * ℓ := by
  by_cases hA0 : upperAV2 (tab (bRule ![0, 1, 1, -1] e κ)) (tab (bRule ![0, 0, 1, -1] e' κ')) 0 = 0
  · right
    have pt0 := upperAV2_zero_eval_bRule hA0 (![0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0] : Fin 11 → K)
      (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
    have pt1 := upperAV2_zero_eval_bRule hA0 (![0, 0, 0, 0, -1, 0, 1, 0, 1, 0, 0] : Fin 11 → K)
      (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
    have pt2 := upperAV2_zero_eval_bRule hA0 (![0, -1, 0, 0, 1, -1, 0, 0, 0, 0, 0] : Fin 11 → K)
      (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
    have pt3 := upperAV2_zero_eval_bRule hA0 (![0, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0] : Fin 11 → K)
      (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
    have pt4 := upperAV2_zero_eval_bRule hA0 (![0, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0] : Fin 11 → K)
      (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
    simp only [upVec, sTop, lowB, lowA_bRule, evalP_bRule, upLow, lowerVecVal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at pt0 pt1 pt2 pt3 pt4
    have hk11 : κ 1 1 = 0 := by linear_combination 2 * pt0
    have he2 : e 2 = 0 := by linear_combination pt1
    have hk10 : κ 1 0 = 0 := by linear_combination -2 * pt2
    have hk01 : κ 0 1 = e 1 := by linear_combination -pt4
    have hk00 : κ 0 0 = -e 1 := by linear_combination 2 * pt3 - hk01
    have hq : bRule ![0, 1, 1, -1] e κ = lamLin ![0, 1, 1, -1] *
        (X 7 - C (e 0) * X 0 - C (e 1) * X 3 - C (e 1) * (X 1 - X 3) : MvPolynomial (Fin 8) K) := by
      have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
      apply MvPolynomial.funext; intro x
      simp only [bRule, lamLin, map_add, map_sub, map_mul, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk11, he2, hk10, hk01, hk00]
      ring
    have hl0 : (![0, 1, 1, -1] : Fin 4 → K) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 1
    exact ⟨_, deg_of_bRule_eq hl0 hq, hq⟩
  · left
    exact t48pairCons_allPairs h hA0

/-- For `(16, 16)` (`l = l' = ![0, 1, 1, -1]`), `upperAV2 ... 0 ≠ 0` unconditionally, so
`PairCons` implies `∀ i j, crossPolyV2 ... i j = 0`. -/
theorem class16x16_allPairs [CharZero K] {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (h : PairCons (bRule ![0, 1, 1, -1] e κ) (bRule ![0, 1, 1, -1] e' κ')) :
    ∀ i j, crossPolyV2 (tab (bRule ![0, 1, 1, -1] e κ)) (tab (bRule ![0, 1, 1, -1] e' κ')) i j = 0 := by
  refine t48pairCons_allPairs h fun hA0 ↦ ?_
  have pt0 := upperAV2_zero_eval_bRule hA0 (![0, -1, 0, 0, 1, -1, 0, 0, 0, 0, 0] : Fin 11 → K)
    (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
  have pt1 := upperAV2_zero_eval_bRule hA0 (![0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0] : Fin 11 → K)
    (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
  have pt2 := upperAV2_zero_eval_bRule hA0 (![0, 0, 0, 0, -1, 0, 1, 0, 1, 0, 0] : Fin 11 → K)
    (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
  have pt3 := upperAV2_zero_eval_bRule hA0 (![0, 0, 1, 0, 2, 0, 0, 0, 1, 1, 0] : Fin 11 → K)
    (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
  have pt4 := upperAV2_zero_eval_bRule hA0 (![0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0] : Fin 11 → K)
    (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
  have pt5 := upperAV2_zero_eval_bRule hA0 (![0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0] : Fin 11 → K)
    (fun k ↦ by fin_cases k <;> simp [lowA_bRule, lowerVecVal, upLow] <;> norm_num)
  simp only [upVec, sTop, lowB, lowA_bRule, evalP_bRule, upLow, lowerVecVal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at pt0 pt1 pt2 pt3 pt4 pt5
  have h1 : (1 : K) = 0 := by
    linear_combination pt0 - pt1 - pt2 + (1 / 4 : K) * pt3 - pt4 + pt5
  exact one_ne_zero h1

end

end IntegrableSystems.CubeType.O2ConjS1
