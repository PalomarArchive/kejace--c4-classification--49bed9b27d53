module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstCPts

/-!
# S1.8 first pair: lower zero patterns N (constant exit), generated

Generated case analyses on `κ` (lane-L17 scripts): for each lower zero pattern, `κ′ = 0` or the lower
rule is of type (L) (stated as polynomial conditions on `κ`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-- Pattern `(N, N)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPatNN {l0 l1 l2 l3 m0 m1 m2 m3 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl1 : l1 ≠ 0) (hl01 : l0 + l1 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0) (hl23 : l2 + l3 ≠ 0) (hm2 : m2 ≠ 0) (hm3 : m3 ≠ 0) (hm23 : m2 + m3 ≠ 0)
    (hF : s18FRel ![l0, l1, l2, l3] ![m0, m1, m2, m3] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz4 : ((κ 0 1)) = 0
    · by_cases hz5 : ((κ 1 0)) = 0
      · by_cases hz6 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz4), (by linear_combination (1) * hz5), (by linear_combination (1) * hz6)⟩
        · have hD7 : ∀ ℓ, s18Fc0001f0D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA8 : s18Fc0001f0A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz4 - (-1) * (-m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz5)
          have P9 := s18Fc0001f0 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD7 hA8
          have T10 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz4 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T11 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz4 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T12 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 1 1)) * hz4 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T13 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0 + l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 0 0) + l1 * (κ' 0 0) + l0 * (κ' 0 1) + l1 * (κ' 0 1) + l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz1 - (1) * (l0 * (κ' 0 0) + l1 * (κ' 0 0) + l0 * (κ' 0 1) + l1 * (κ' 0 1) + l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz4 - (1) * (l0 * (κ' 0 0) + l1 * (κ' 0 0) + l0 * (κ' 0 1) + l1 * (κ' 0 1) + l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T10 + (1) * (-1) * T11)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T10 + (1) * (-1) * T12 + (1) * (1) * T13)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T11)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T12)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD14 : ∀ ℓ, s18Fc0001f3D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA15 : s18Fc0001f3A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0) - l1 * m2 * (κ 0 0) - l0 * m3 * (κ 0 0) - l1 * m3 * (κ 0 0) - 2 * l0 * m2 * (κ 1 0) - 2 * l1 * m2 * (κ 1 0) - 2 * l0 * m3 * (κ 1 0) - 2 * l1 * m3 * (κ 1 0)) * hz1)
        have P16 := s18Fc0001f3 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD14 hA15
        have T17 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P16 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T18 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P16 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T19 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P16 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have T20 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P16 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T17)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T19)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T18)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T18 + (-1) * (-1) * T20)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD21 : ∀ ℓ, s18Fc0111f0D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA22 : s18Fc0111f0A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0) - l0 * m3 * (κ 0 0) - 2 * l0 * m2 * (κ 0 1) - 2 * l0 * m3 * (κ 0 1)) * hz1)
      have P23 := s18Fc0111f0 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD21 hA22
      have T24 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P23.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l3 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1) - l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T25 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P23.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1) + l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T26 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P23.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T27 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P23.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T24 + (1) * (-1) * T26 + (1) * (-1) * T27)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T25 + (1) * (1) * T26 + (1) * (1) * T27)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T27)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T25 + (1) * (-1) * T27)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · have hD28 : ∀ ℓ, s18Fc0111f0D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA29 : s18Fc0111f0A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-2 * l0 * m2 * (κ 0 0) - 2 * l0 * m3 * (κ 0 0) - l0 * m2 * (κ 0 1) - l0 * m3 * (κ 0 1)) * hz2)
      have P30 := s18Fc0111f0 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD28 hA29
      have T31 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P30.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l3 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1) - l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T32 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P30.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2 + l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1) + l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T33 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P30.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T34 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P30.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T31 + (1) * (-1) * T33 + (1) * (-1) * T34)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T32 + (1) * (1) * T33 + (1) * (1) * T34)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T34)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T32 + (1) * (-1) * T34)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD35 : ∀ ℓ, s18Fc0001f3D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA36 : s18Fc0001f3A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-2 * l0 * m2 * (κ 0 0) - 2 * l1 * m2 * (κ 0 0) - 2 * l0 * m3 * (κ 0 0) - 2 * l1 * m3 * (κ 0 0) - l0 * m2 * (κ 1 0) - l1 * m2 * (κ 1 0) - l0 * m3 * (κ 1 0) - l1 * m3 * (κ 1 0)) * hz3)
        have P37 := s18Fc0001f3 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD35 hA36
        have T38 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P37 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T39 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P37 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T40 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P37 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have T41 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P37 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T38)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T40)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T39)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T39 + (-1) * (-1) * T41)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD42 : ∀ ℓ, s18Fc0111f1D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA43 : s18Fc0111f1A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P44 := s18Fc0111f1 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD42 hA43
        have T45 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P44 (s18exp 0 3 0)
          simp (config := {decide := true}) only [s18Fc0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD46 : ∀ ℓ, s18Fc0101f3D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA47 : s18Fc0101f3A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P48 := s18Fc0101f3 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD46 hA47
        have T49 : ((κ 1 0) * (κ' 0 0) - (κ 0 0) * (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P48 (s18exp 3 0 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l2) * (l0 + l1) * ((κ 1 0) * (κ' 0 0) - (κ 0 0) * (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hD50 : ∀ ℓ, s18Fc0100f3D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA51 : s18Fc0100f3A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0100f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P52 := s18Fc0100f3 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD50 hA51
        have T53 : ((κ 1 1) * (κ' 0 0) + (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P52 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l1) * ((κ 1 1) * (κ' 0 0) + (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)
        have T54 : (l0 * (κ 1 0) * (κ' 0 0) + l1 * (κ 0 0) * (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P48 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l0 + l1) * (l0 * (κ 1 0) * (κ' 0 0) + l1 * (κ 0 0) * (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * (l0 + l1) * ((κ 1 0)) ^ 2 * κ' 0 0 = 0 by linear_combination (-1) * (-l1 * (κ 0 0) * (κ 1 0)) * T49 + (-1) * (-(κ 0 0) * (κ 1 0)) * T54)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)))
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * (l0 + l1) * ((κ 1 0)) ^ 2 * κ' 0 1 = 0 by linear_combination (-1) * (l0 * (κ 1 0) ^ 2) * T49 + (-1) * (-(κ 1 0) ^ 2) * T54)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)))
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * (l0 + l1) * ((κ 1 0)) ^ 2 * κ' 1 0 = 0 by linear_combination (-1) * (-l0 * (κ 0 0) * (κ 1 0) ^ 2 - l1 * (κ 0 0) * (κ 1 0) ^ 2) * T45 + (-1) * (l1 * (κ 0 0) * (κ 1 0)) * T49 + (-1) * ((κ 0 0) * (κ 1 0)) * T54)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)))
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * (l0 + l1) * ((κ 1 0)) ^ 2 * κ' 1 1 = 0 by linear_combination (-1) * (l0 * (κ 0 0) * (κ 1 0) ^ 2 + l1 * (κ 0 0) * (κ 1 0) ^ 2) * T45 + (-1) * (-l1 * (κ 0 0) * (κ 1 0) + l1 * (κ 0 0) * (κ 1 1)) * T49 + (-1) * (-l0 * (κ 0 0) * (κ 1 0) - l1 * (κ 0 0) * (κ 1 0)) * T53 + (-1) * (-(κ 0 0) * (κ 1 0) + (κ 0 0) * (κ 1 1)) * T54)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)))
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

/-- Pattern `(N, 4)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPatN4 {l0 l1 l3 m0 m1 m3 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl1 : l1 ≠ 0) (hl01 : l0 + l1 ≠ 0) (hl3 : l3 ≠ 0) (hm3 : m3 ≠ 0)
    (hF : s18FRel ![l0, l1, 0, l3] ![m0, m1, 0, m3] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz3 : ((κ 0 1)) = 0
    · by_cases hz4 : ((κ 1 0)) = 0
      · by_cases hz6 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz3), (by linear_combination (1) * hz4), (by linear_combination (1) * hz6)⟩
        · have hD7 : ∀ ℓ, s18Fc0010f0D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA8 : s18Fc0010f0A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz1 - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz3 - (1) * (m3 * (κ 1 0) + 2 * m3 * (κ 1 1)) * hz4)
          have P9 := s18Fc0010f0 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD7 hA8
          have T10 : (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz3 - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T11 : (2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 1 0)) * hz1 - (-1) * (-l3 * (κ' 1 0)) * hz3 - (-1) * (l3 * (κ' 0 0) + l3 * (κ' 0 1) + l3 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T12 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0 + l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
          have T13 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T10 + (-1) * (1) * T11 + (-1) * (1) * T12 + (-1) * (-1) * T13)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T10 + (-1) * (-1) * T11 + (-1) * (-2) * T12 + (-1) * (2) * T13)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T11 + (-1) * (1) * T13)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T11 + (-1) * (-2) * T13)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz5 : ((κ 1 1)) = 0
        · have hD14 : ∀ ℓ, s18Fc0001f3D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA15 : s18Fc0001f3A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l0 * m3 * (κ 0 0) - l1 * m3 * (κ 0 0) - 2 * l0 * m3 * (κ 1 0) - 2 * l1 * m3 * (κ 1 0)) * hz1)
          have P16 := s18Fc0001f3 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD14 hA15
          have T17 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P16 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
          have T18 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P16 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
          have hD19 : ∀ ℓ, s18Fc0010f0D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA20 : s18Fc0010f0A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz1 - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz3 - (1) * (2 * m3 * (κ 1 0) + m3 * (κ 1 1)) * hz5)
          have P21 := s18Fc0010f0 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD19 hA20
          have T22 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P21.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 * (κ' 1 0)) * hz1 - (1) * (-l3 * (κ' 1 0)) * hz3 - (1) * (-2 * l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T23 : (2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P21.1 (s18exp 2 0 1)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * (2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 1 0)) * hz1 - (1) * (l3 * (κ' 1 0)) * hz3 - (1) * (2 * l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (1) * T17 + (-1) * (2) * T18 + (-1) * (-1) * T22 + (-1) * (-1) * T23)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T17)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T18 + (-1) * (-1) * T23)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-2) * T18 + (-1) * (1) * T23)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD24 : ∀ ℓ, s18Fc0001f3D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA25 : s18Fc0001f3A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l0 * m3 * (κ 0 0) - l1 * m3 * (κ 0 0) - 2 * l0 * m3 * (κ 1 0) - 2 * l1 * m3 * (κ 1 0)) * hz1)
          have P26 := s18Fc0001f3 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD24 hA25
          have T27 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P26 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
          have T28 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P26 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
          have hD29 : ∀ ℓ, s18Fc0010f2D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA30 : s18Fc0010f2A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l1 * m3 * (κ 1 1)) * hz1)
          have P31 := s18Fc0010f2 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD29 hA30
          have T32 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P31 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T33 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P31 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T32)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T27)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T32 + (-1) * (-1) * T33)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T28 + (-1) * (-1) * T32 + (-1) * (1) * T33)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD34 : ∀ ℓ, s18Fc0111f0D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA35 : s18Fc0111f0A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 * m3 * (κ 0 0) - 2 * l0 * m3 * (κ 0 1)) * hz1)
      have P36 := s18Fc0111f0 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD34 hA35
      have T37 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P36.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 0 1) - l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T38 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P36.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T39 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P36.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T40 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P36.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T37 + (1) * (-1) * T39 + (1) * (-1) * T40)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T38 + (1) * (1) * T39 + (1) * (1) * T40)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T40)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T38 + (1) * (-1) * T40)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · have hD41 : ∀ ℓ, s18Fc0111f0D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA42 : s18Fc0111f0A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-2 * l0 * m3 * (κ 0 0) - l0 * m3 * (κ 0 1)) * hz2)
      have P43 := s18Fc0111f0 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD41 hA42
      have T44 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P43.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 0 1) - l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T45 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P43.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T46 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P43.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T47 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P43.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T44 + (1) * (-1) * T46 + (1) * (-1) * T47)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T45 + (1) * (1) * T46 + (1) * (1) * T47)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T47)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T45 + (1) * (-1) * T47)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD48 : ∀ ℓ, s18Fc0110f2D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      have hA49 : s18Fc0110f2A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
        simp (config := {decide := true}) only [s18Fc0110f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P50 := s18Fc0110f2 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD48 hA49
      have T51 : ((κ' 0 0)) = 0 := by
        have E := s18coeff_eq_zero P50 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fc0110f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have T52 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P50 (s18exp 1 3 0)
        simp (config := {decide := true}) only [s18Fc0110f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have hD53 : ∀ ℓ, s18Fc0111f1D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA54 : s18Fc0111f1A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P55 := s18Fc0111f1 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD53 hA54
      have T56 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P55 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fc0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have T57 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P55 (s18exp 3 1 0)
        simp (config := {decide := true}) only [s18Fc0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T51)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T51 + (-1) * (-1) * T56 + (-1) * (1) * T57)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T51 + (-1) * (-1) * T52)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T51 + (-1) * (1) * T52 + (-1) * (-1) * T57)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

/-- Pattern `(N, 5)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPatN5 {l0 l1 l2 m0 m1 m2 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl1 : l1 ≠ 0) (hl01 : l0 + l1 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0)
    (hF : s18FRel ![l0, l1, l2, 0] ![m0, m1, m2, 0] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz3 : ((κ 1 0)) = 0
      · by_cases hz4 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz2), (by linear_combination (1) * hz3), (by linear_combination (1) * hz4)⟩
        · have hD5 : ∀ ℓ, s18Fc0001f0D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA6 : s18Fc0001f0A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz2 - (-1) * (-m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz3)
          have P7 := s18Fc0001f0 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD5 hA6
          have T8 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P7.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T9 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P7.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz2 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T10 : ((κ' 0 1) + (κ' 1 0) + 2 * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P7.1 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 1) + (κ' 1 0) + 2 * (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 1) + l2 * (κ' 1 0) + 2 * l2 * (κ' 1 1)) * hz2 - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T11 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P7.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz2 - (-1) * (-l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T9 + (1) * (-1) * T11)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (2) * T8 + (1) * (-2) * T9 + (1) * (-1) * T10 + (1) * (1) * T11)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T11)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T8 + (1) * (1) * T9 + (1) * (1) * T10 + (1) * (-1) * T11)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD12 : ∀ ℓ, s18Fc0001f3D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA13 : s18Fc0001f3A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0) - l1 * m2 * (κ 0 0) - 2 * l0 * m2 * (κ 1 0) - 2 * l1 * m2 * (κ 1 0)) * hz1)
        have P14 := s18Fc0001f3 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD12 hA13
        have T15 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T16 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T17 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have T18 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T15)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T17)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T16)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T16 + (-1) * (-1) * T18)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD19 : ∀ ℓ, s18Fc0011f2D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA20 : s18Fc0011f2A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
        simp (config := {decide := true}) only [s18Fc0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P21 := s18Fc0011f2 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD19 hA20
      have T22 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P21 (s18exp 3 1 0)
        simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have T23 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P21 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have hD24 : ∀ ℓ, s18Fc0111f0D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA25 : s18Fc0111f0A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0) - 2 * l0 * m2 * (κ 0 1)) * hz1)
      have P26 := s18Fc0111f0 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD24 hA25
      have T27 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P26.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T28 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P26.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T23 + (1) * (-1) * T27 + (1) * (-1) * T28)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T22 + (1) * (-1) * T23 + (1) * (1) * T27 + (1) * (1) * T28)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T28)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T22 + (1) * (1) * T23 + (1) * (-1) * T28)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · have hD29 : ∀ ℓ, s18Fc0111f3D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
    have hA30 : s18Fc0111f3A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
      have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
      simp (config := {decide := true}) only [s18Fc0111f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      linear_combination (1) * E)
    have P31 := s18Fc0111f3 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD29 hA30
    have T32 : ((κ 0 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P31 (s18exp 0 2 1)
      simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T33 : ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P31 (s18exp 0 2 0)
      simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l0) ^ 2 * ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T34 : ((κ 0 1) * (κ' 0 0) - (κ 0 0) * (κ' 0 1) + (κ 0 0) * (κ' 1 0) + (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P31 (s18exp 1 1 1)
      simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 1) * (κ' 0 0) - (κ 0 0) * (κ' 0 1) + (κ 0 0) * (κ' 1 0) + (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T35 : ((κ 0 0) * (κ' 0 0) - (κ 0 1) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) - (κ 0 0) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P31 (s18exp 2 1 0)
      simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 0) * (κ' 0 0) - (κ 0 1) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) - (κ 0 0) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 0 0 = 0 by linear_combination (1) * (-(κ 0 0) ^ 2 * (κ 0 1)) * T32 + (1) * (-(κ 0 0) ^ 2 * (κ 0 1)) * T33 + (1) * ((κ 0 0) ^ 3) * T34 + (1) * ((κ 0 0) ^ 3) * T35)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 0 1 = 0 by linear_combination (1) * (2 * (κ 0 0) ^ 2 * (κ 0 1) - (κ 0 0) * (κ 0 1) ^ 2) * T32 + (1) * ((κ 0 0) ^ 3 + 2 * (κ 0 0) ^ 2 * (κ 0 1) - (κ 0 0) * (κ 0 1) ^ 2) * T33 + (1) * (-(κ 0 0) ^ 3 + (κ 0 0) ^ 2 * (κ 0 1)) * T34 + (1) * ((κ 0 0) ^ 2 * (κ 0 1)) * T35)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 1 0 = 0 by linear_combination (1) * ((κ 0 0) ^ 3) * T32 + (1) * ((κ 0 0) ^ 3) * T33)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 1 1 = 0 by linear_combination (1) * (-(κ 0 0) ^ 3 + (κ 0 0) ^ 2 * (κ 0 1)) * T32 + (1) * ((κ 0 0) ^ 2 * (κ 0 1)) * T33)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

/-- Pattern `(N, 6)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPatN6 {l0 l1 l2 m0 m1 m2 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl1 : l1 ≠ 0) (hl01 : l0 + l1 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0)
    (hF : s18FRel ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz5 : ((κ 0 1)) = 0
    · by_cases hz6 : ((κ 1 0)) = 0
      · by_cases hz7 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz5), (by linear_combination (1) * hz6), (by linear_combination (1) * hz7)⟩
        · have hD8 : ∀ ℓ, s18Fc0001f1D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA9 : s18Fc0001f1A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m2 * (κ 0 1) + m2 * (κ 1 1)) * hz1 - (1) * (m2 * (κ 0 1) + m2 * (κ 1 0) + 2 * m2 * (κ 1 1)) * hz5 - (1) * (m2 * (κ 1 1)) * hz6)
          have P10 := s18Fc0001f1 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD8 hA9
          have T11 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P10 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T12 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P10 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz1 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz5 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T13 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P10 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz5 - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T14 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P10 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz1 - (1) * (l2 * (κ' 1 1)) * hz5 - (1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T11 + (1) * (-1) * T13 + (1) * (1) * T14)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T11 + (1) * (1) * T12 + (1) * (-1) * T14)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T13 + (1) * (-1) * T14)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T14)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD15 : ∀ ℓ, s18Fc0001f3D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA16 : s18Fc0001f3A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0) - l1 * m2 * (κ 0 0) - 2 * l0 * m2 * (κ 1 0) - 2 * l1 * m2 * (κ 1 0)) * hz1)
        have P17 := s18Fc0001f3 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD15 hA16
        have T18 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P17 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T19 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P17 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T20 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P17 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have T21 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P17 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T18)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T20)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T19)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T19 + (-1) * (-1) * T21)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD22 : ∀ ℓ, s18Fc0111f0D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA23 : s18Fc0111f0A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0) - 2 * l0 * m2 * (κ 0 1)) * hz1)
      have P24 := s18Fc0111f0 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD22 hA23
      have T25 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P24.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T26 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P24.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T27 : ((κ' 0 0) + (κ' 1 0) - (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P24.1 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 0) + (κ' 1 0) - (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0) - l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hD28 : ∀ ℓ, s18Fc0011f2D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA29 : s18Fc0011f2A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
        simp (config := {decide := true}) only [s18Fc0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P30 := s18Fc0011f2 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD28 hA29
      have T31 : ((κ 0 1) * (κ' 0 0) - (κ 1 1) * (κ' 0 1) + (κ 0 1) * (κ' 1 0) - (κ 1 1) * (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P30 (s18exp 0 3 0)
        simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (l2) * (l0 + l1) * ((κ 0 1) * (κ' 0 0) - (κ 1 1) * (κ' 0 1) + (κ 0 1) * (κ' 1 0) - (κ 1 1) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 0 0 = 0 by linear_combination (1) * ((κ 1 1)) * T25 + (1) * (-(κ 0 1)) * T26 + (1) * (1) * T31)).resolve_left (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 0 1 = 0 by linear_combination (1) * ((κ 0 1) - (κ 1 1)) * T25 + (1) * ((κ 0 1)) * T27 + (1) * (-1) * T31)).resolve_left (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 1 0 = 0 by linear_combination (1) * ((κ 0 1)) * T26)).resolve_left (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 1 1 = 0 by linear_combination (1) * ((κ 1 1)) * T25 + (1) * (-(κ 0 1)) * T27 + (1) * (1) * T31)).resolve_left (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · have hD32 : ∀ ℓ, s18Fc0111f0D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA33 : s18Fc0111f0A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-2 * l0 * m2 * (κ 0 0) - l0 * m2 * (κ 0 1)) * hz2)
      have P34 := s18Fc0111f0 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD32 hA33
      have T35 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P34.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T36 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P34.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T37 : ((κ' 0 0) + (κ' 1 0) - (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P34.1 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 0) + (κ' 1 0) - (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0) - l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hD38 : ∀ ℓ, s18Fc0011f3D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA39 : s18Fc0011f3A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
        simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P40 := s18Fc0011f3 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD38 hA39
      have T41 : ((κ 0 0) * (κ' 1 0) + (κ 1 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P40 (s18exp 0 3 0)
        simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (l2) * (l0 + l1) * ((κ 0 0) * (κ' 1 0) + (κ 1 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * l2 * (κ' 1 0) - l1 * l2 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 0 0 = 0 by linear_combination (1) * (-2 * (κ 0 0) - (κ 1 1)) * T36 + (1) * ((κ 0 0)) * T37 + (1) * (1) * T41)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 0 1 = 0 by linear_combination (1) * ((κ 0 0)) * T35 + (1) * ((κ 0 0) + (κ 1 1)) * T36 + (1) * (-1) * T41)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 1 0 = 0 by linear_combination (1) * ((κ 0 0)) * T36)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 1 1 = 0 by linear_combination (1) * (-(κ 0 0) - (κ 1 1)) * T36 + (1) * (1) * T41)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD42 : ∀ ℓ, s18Fc0001f3D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA43 : s18Fc0001f3A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-2 * l0 * m2 * (κ 0 0) - 2 * l1 * m2 * (κ 0 0) - l0 * m2 * (κ 1 0) - l1 * m2 * (κ 1 0)) * hz3)
        have P44 := s18Fc0001f3 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD42 hA43
        have T45 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P44 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T46 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P44 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T47 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P44 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have T48 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P44 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T45)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T47)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T46)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T46 + (-1) * (-1) * T48)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz4 : ((κ 1 1)) = 0
        · have hD49 : ∀ ℓ, s18Fc0001f2D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA50 : s18Fc0001f2A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz4)
          have P51 := s18Fc0001f2 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD49 hA50
          have T52 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P51 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hD53 : ∀ ℓ, s18Fc0010f1D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA54 : s18Fc0010f1A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m2 * (κ 0 1) + m2 * (κ 1 0) + m2 * (κ 1 1)) * hz4)
          have P55 := s18Fc0010f1 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD53 hA54
          have T56 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P55 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T57 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P55 (s18exp 2 0 1)
            simp (config := {decide := true}) only [s18Fc0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hD58 : ∀ ℓ, s18Fc0100f2D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA59 : s18Fc0100f2A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P60 := s18Fc0100f2 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD58 hA59
          have T61 : (2 * (κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P60 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * (2 * (κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (-1) * T56 + (1) * (1) * T61)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (2) * T56 + (1) * (-1) * T57 + (1) * (-1) * T61)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T52 + (1) * (1) * T56 + (1) * (-1) * T61)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T52 + (1) * (-1) * T56 + (1) * (1) * T57 + (1) * (1) * T61)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD62 : ∀ ℓ, s18Fc0010f2D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA63 : s18Fc0010f2A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P64 := s18Fc0010f2 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD62 hA63
          have T65 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P64 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0 + l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
          have hD66 : ∀ ℓ, s18Fc0011f3D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA67 : s18Fc0011f3A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P68 := s18Fc0011f3 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD66 hA67
          have T69 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P68 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
          have hD70 : ∀ ℓ, s18Fc0100f2D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA71 : s18Fc0100f2A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P72 := s18Fc0100f2 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD70 hA71
          have T73 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P72 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD74 : ∀ ℓ, s18Fc0100f3D ![l0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA75 : s18Fc0100f3A ![l0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0100f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P76 := s18Fc0100f3 (l := ![l0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD74 hA75
          have T77 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P76 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T65 + (-1) * (1) * T73 + (-1) * (1) * T77)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T65 + (-1) * (-1) * T69 + (-1) * (-1) * T73 + (-1) * (-1) * T77)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T77)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T65 + (-1) * (1) * T69 + (-1) * (1) * T77)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

end

end IntegrableSystems.CubeType.O2ConjS1
