module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstMPts

/-!
# S1.8 first pair: lower zero patterns `2` (Möbius exit), generated

Generated case analyses on `κ` (`scripts/cas/o2-conjS1/s18first/`, lane L17): for each lower zero
pattern, `κ′ = 0` or the lower rule is of type (L) (stated as polynomial conditions on `κ`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
/-- Pattern `(2, N)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPat2N {l0 l2 l3 m0 m1 m2 m3 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0) (hl23 : l2 + l3 ≠ 0) (hm2 : m2 ≠ 0) (hm3 : m3 ≠ 0) (hm23 : m2 + m3 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![l0, 0, l2, l3] ![m0, m1, m2, m3] p κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ (l2 * p + (κ 1 0)) = 0 ∧ (l3 * p + (κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz3 : ((κ 0 1)) = 0
    · by_cases hz4 : ((κ 1 0)) = 0
      · have hD7 : ∀ ℓ, s18Fm0001f3D ![l0, 0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA8 : s18Fm0001f3A ![l0, 0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m2 * p) * hz1 - (-1) * (-l0 ^ 2 * m2 * p) * hz4)
        have P9 := s18Fm0001f3 (l := ![l0, 0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD7 hA8
        have T10 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P9 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1 - (-1) * (-l2 * (κ' 0 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T11 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P9 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T12 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P9 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l0) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1)) * hz1 - (-1) * (-l0 * (κ' 0 1)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have T13 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P9 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l0) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz1 - (1) * (l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T10)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T12)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T11)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T11 + (-1) * (-1) * T13)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz5 : (l2 * p + (κ 1 0)) = 0
        · by_cases hz6 : (l3 * p + (κ 1 1)) = 0
          · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz3), (by linear_combination (1) * hz5), (by linear_combination (1) * hz6)⟩
          · have hD14 : ∀ ℓ, s18Fm0001f0D ![l0, 0, l2, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA15 : s18Fm0001f0A ![l0, 0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : (l3 * p + (κ 1 1)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
              simp (config := {decide := true}) only [s18Fm0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-2 * l2 * m2 * p - 2 * l3 * m2 * p - m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-2 * l2 * m2 * p - 2 * l3 * m2 * p - m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz3 - (-1) * (-l2 * m2 * p - 2 * l3 * m2 * p - m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz5)
            have P16 := s18Fm0001f0 (l := ![l0, 0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD14 hA15
            have T17 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P16.1 (s18exp 0 2 1)
              simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l3 * p + (κ 1 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz3 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : (l3 * p + (κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
            have T18 : ((κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P16.1 (s18exp 1 1 1)
              simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l3 * p + (κ 1 1)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz3 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : (l3 * p + (κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
            have T19 : ((κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P16.1 (s18exp 2 1 0)
              simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l3 * p + (κ 1 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 1 1)) * hz3 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : (l3 * p + (κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
            have T20 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P16.1 (s18exp 0 1 1)
              simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l3 * p + (κ 1 1)) * (l0) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 0 0) + l0 * (κ' 0 1) + l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz1 - (1) * (l0 * (κ' 0 0) + l0 * (κ' 0 1) + l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz3 - (1) * (l0 * (κ' 0 0) + l0 * (κ' 0 1) + l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : (l3 * p + (κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T17 + (1) * (-1) * T18)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T17 + (1) * (-1) * T19 + (1) * (1) * T20)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T18)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T19)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD21 : ∀ ℓ, s18Fm0001f3D ![l0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA22 : s18Fm0001f3A ![l0, 0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (fun h ↦ hz5 (by linear_combination (1) * h) : (l2 * p + (κ 1 0)) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l0 * l2 * m2 * p - l0 * l2 * m3 * p - l0 * m2 * (κ 0 0) - l0 * m3 * (κ 0 0) - 2 * l0 * m2 * (κ 1 0) - 2 * l0 * m3 * (κ 1 0)) * hz1)
          have P23 := s18Fm0001f3 (l := ![l0, 0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD21 hA22
          have T24 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P23 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l2) * (l2 * p + (κ 1 0)) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hz5 (by linear_combination (1) * h) : (l2 * p + (κ 1 0)) ≠ 0))
          have T25 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P23 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l2) * (l2 * p + (κ 1 0)) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hz5 (by linear_combination (1) * h) : (l2 * p + (κ 1 0)) ≠ 0))
          have T26 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P23 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l2 * p + (κ 1 0)) * (l0) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : (l2 * p + (κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T27 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P23 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l2 * p + (κ 1 0)) * (l0) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : (l2 * p + (κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T24)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T26)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T25)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T25 + (-1) * (-1) * T27)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD28 : ∀ ℓ, s18Fm0011f2D ![l0, 0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA29 : s18Fm0011f2A ![l0, 0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P30 := s18Fm0011f2 (l := ![l0, 0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD28 hA29
      have T31 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P30 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
      have T32 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P30 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
      have hD33 : ∀ ℓ, s18Fm0111f0D ![l0, 0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA34 : s18Fm0111f0A ![l0, 0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m2 * p) * hz1)
      have P35 := s18Fm0111f0 (l := ![l0, 0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD33 hA34
      have T36 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P35.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T37 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P35.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T32 + (1) * (-1) * T36 + (1) * (-1) * T37)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T31 + (1) * (-1) * T32 + (1) * (1) * T36 + (1) * (1) * T37)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T37)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T31 + (1) * (1) * T32 + (1) * (-1) * T37)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · have hD38 : ∀ ℓ, s18Fm0011f3D ![l0, 0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA39 : s18Fm0011f3A ![l0, 0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P40 := s18Fm0011f3 (l := ![l0, 0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD38 hA39
      have T41 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P40 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
      have T42 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P40 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
      have hD43 : ∀ ℓ, s18Fm0111f0D ![l0, 0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA44 : s18Fm0111f0A ![l0, 0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m2 * p) * hz2)
      have P45 := s18Fm0111f0 (l := ![l0, 0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD43 hA44
      have T46 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P45.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T47 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P45.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T41 + (1) * (1) * T42 + (1) * (-1) * T46 + (1) * (-1) * T47)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T42 + (1) * (1) * T46 + (1) * (1) * T47)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T47)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T42 + (1) * (-1) * T47)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD48 : ∀ ℓ, s18Fm0011f2D ![l0, 0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA49 : s18Fm0011f2A ![l0, 0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P50 := s18Fm0011f2 (l := ![l0, 0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD48 hA49
      have T51 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P50 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
      have T52 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P50 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
      have hD53 : ∀ ℓ, s18Fm0111f1D ![l0, 0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA54 : s18Fm0111f1A ![l0, 0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fm0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P55 := s18Fm0111f1 (l := ![l0, 0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD53 hA54
      have T56 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P55 (s18exp 0 3 0)
        simp (config := {decide := true}) only [s18Fm0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T57 : ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P55 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (l0) ^ 2 * ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 0 0 = 0 by linear_combination (1) * ((κ 0 0)) * T51 + (1) * (-(κ 0 0)) * T52 + (1) * ((κ 0 1)) * T56 + (1) * (1) * T57)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 0 1 = 0 by linear_combination (1) * (-(κ 0 0) + (κ 0 1)) * T51 + (1) * ((κ 0 0)) * T52 + (1) * (-(κ 0 1)) * T56 + (1) * (-1) * T57)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 1 0 = 0 by linear_combination (1) * (-(κ 0 0)) * T51 + (1) * ((κ 0 0)) * T52 + (1) * (-1) * T57)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 1 1 = 0 by linear_combination (1) * ((κ 0 0) - (κ 0 1)) * T51 + (1) * (-(κ 0 0) + (κ 0 1)) * T52 + (1) * (1) * T57)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(2, 4)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPat24 {l0 l3 m0 m1 m3 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl3 : l3 ≠ 0) (hm3 : m3 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![l0, 0, 0, l3] ![m0, m1, 0, m3] p κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ (l3 * p + (κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz6 : ((κ 0 1)) = 0
    · by_cases hz7 : ((κ 1 0)) = 0
      · by_cases hz10 : ((κ 1 1)) = 0
        · have hD11 : ∀ ℓ, s18Fm0011f0D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA12 : s18Fm0011f0A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0011f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (2 * l0 * l3 * m3 * p + l0 * m3 * (κ 0 0) + 2 * l0 * m3 * (κ 0 1) + l0 * m3 * (κ 1 0) + l0 * m3 * (κ 1 1)) * hz1 - (1) * (2 * l0 * l3 * m3 * p + l0 * m3 * (κ 0 1) + l0 * m3 * (κ 1 0) + l0 * m3 * (κ 1 1)) * hz6 - (1) * (l0 * l3 * m3 * p) * hz7 - (1) * (l0 * l3 * m3 * p) * hz10)
          have P13 := s18Fm0011f0 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD11 hA12
          have T14 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P13.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l0) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1)) * hz1 - (1) * (l0 * l3 * (κ' 0 0) + l0 * l3 * (κ' 1 0)) * hz6 - (1) * (-l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1)) * hz7 - (1) * (-l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1)) * hz10)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T15 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P13.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l0) * (l3) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l0 * l3 * (κ' 0 0) + l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1)) * hz1 - (-1) * (-l0 * l3 * (κ' 1 0) - 2 * l0 * l3 * (κ' 1 1)) * hz6 - (-1) * (-l0 * l3 * (κ' 1 1)) * hz7 - (-1) * (-l0 * l3 * (κ' 1 1)) * hz10)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T16 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P13.1 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) * (l0) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 0 0) - l0 ^ 2 * (κ' 0 1) - l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (-l0 ^ 2 * (κ' 0 0) - l0 ^ 2 * (κ' 0 1) - l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
          have T17 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P13.1 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) * (l0) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 ^ 2 * (κ' 1 0) + l0 ^ 2 * (κ' 1 1)) * hz1 - (1) * (l0 ^ 2 * (κ' 1 0) + l0 ^ 2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T14 + (1) * (1) * T15 + (1) * (-1) * T17)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T14 + (1) * (-1) * T15 + (1) * (1) * T16)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (-1) * T15 + (1) * (1) * T17)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T15)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD18 : ∀ ℓ, s18Fm0100f0D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA19 : s18Fm0100f0A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + 2 * m3 * (κ 1 1)) * hz7)
          have P20 := s18Fm0100f0 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD18 hA19
          have T21 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P20.1 (s18exp 1 3 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 ^ 2 * (κ' 0 0) - l3 ^ 2 * (κ' 0 1) - l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz6 - (1) * (l3 ^ 2 * (κ' 0 0) + l3 ^ 2 * (κ' 0 1) + l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T22 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P20.1 (s18exp 2 2 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 ^ 2 * (κ' 0 0) - l3 ^ 2 * (κ' 0 1) - l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz6 - (-1) * (-l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T23 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P20.2.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fm0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l3 * (κ' 0 0) + l3 * (κ' 0 1) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz6 - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T24 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P20.2.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz6 - (1) * (l3 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T23 + (-1) * (1) * T24)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T21 + (-1) * (1) * T22 + (-1) * (1) * T23 + (-1) * (-1) * T24)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T24)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T22 + (-1) * (1) * T24)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz8 : ((κ 1 1)) = 0
        · have hD25 : ∀ ℓ, s18Fm0001f3D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA26 : s18Fm0001f3A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l0 * m3 * (κ 0 0) - 2 * l0 * m3 * (κ 1 0)) * hz1)
          have P27 := s18Fm0001f3 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD25 hA26
          have T28 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P27 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T29 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P27 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hD30 : ∀ ℓ, s18Fm0010f1D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA31 : s18Fm0010f1A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0010f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m3 * (κ 1 0) - m3 * (κ 1 1)) * hz6 - (-1) * (-l3 * m3 * p - m3 * (κ 1 0) - m3 * (κ 1 1)) * hz8)
          have P32 := s18Fm0010f1 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD30 hA31
          have T33 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P32 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz6 - (-1) * (-2 * l3 * (κ' 0 0) - l3 * (κ' 0 1) - 2 * l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T34 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P32 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l0 * (κ' 1 0) - l0 * (κ' 1 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (-1) * T28 + (1) * (-1) * T29 + (1) * (1) * T34)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T28)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T28 + (1) * (1) * T29 + (1) * (1) * T33 + (1) * (-1) * T34)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T28 + (1) * (-1) * T33 + (1) * (1) * T34)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · by_cases hz9 : ((κ 1 0) + (κ 1 1)) = 0
          · have hD35 : ∀ ℓ, s18Fm0001f3D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA36 : s18Fm0001f3A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (-1) * h + (1) * hz9) : ((κ 1 1)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
              simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-l0 * m3 * (κ 0 0) - 2 * l0 * m3 * (κ 1 0)) * hz1 - (-1) * (-l0 * m3 * (κ 1 0) + l0 * m3 * (κ 1 1)) * hz9)
            have P37 := s18Fm0001f3 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD35 hA36
            have T38 : ((κ' 0 1)) = 0 := by
              have E := s18coeff_eq_zero P37 (s18exp 2 0 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (-l0 * (κ' 0 1)) * hz1 - (1) * (-l0 * (κ' 0 1)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (-1) * h + (1) * hz9) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have T39 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P37 (s18exp 0 2 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz1 - (-1) * (l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (-1) * h + (1) * hz9) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have hD40 : ∀ ℓ, s18Fm0011f0D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA41 : s18Fm0011f0A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
              simp (config := {decide := true}) only [s18Fm0011f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (1) * E - (1) * (2 * l0 * l3 * m3 * p + l0 * m3 * (κ 0 0) + 2 * l0 * m3 * (κ 0 1) + l0 * m3 * (κ 1 0) + l0 * m3 * (κ 1 1)) * hz1 - (1) * (2 * l0 * l3 * m3 * p + l0 * m3 * (κ 0 1) + l0 * m3 * (κ 1 0) + l0 * m3 * (κ 1 1)) * hz6 - (1) * (l0 * l3 * m3 * p) * hz9)
            have P42 := s18Fm0011f0 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD40 hA41
            have T43 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P42.1 (s18exp 0 3 0)
              simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (p) * (l0) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1)) * hz1 - (1) * (l0 * l3 * (κ' 0 0) + l0 * l3 * (κ' 1 0)) * hz6 - (1) * (-l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1)) * hz9)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
            have T44 : ((κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P42.1 (s18exp 2 1 0)
              simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (p) * (l0) * (l3) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l0 * l3 * (κ' 0 0) + l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1)) * hz1 - (-1) * (-l0 * l3 * (κ' 1 0) - 2 * l0 * l3 * (κ' 1 1)) * hz6 - (-1) * (-l0 * l3 * (κ' 1 1)) * hz9)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (-1) * T39 + (1) * (1) * T43 + (1) * (1) * T44)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T38)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T39 + (1) * (-1) * T44)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T44)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
          · have hD45 : ∀ ℓ, s18Fm0001f3D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA46 : s18Fm0001f3A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
              simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-l0 * m3 * (κ 0 0) - 2 * l0 * m3 * (κ 1 0)) * hz1)
            have P47 := s18Fm0001f3 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD45 hA46
            have T48 : ((κ' 0 1)) = 0 := by
              have E := s18coeff_eq_zero P47 (s18exp 2 0 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have T49 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P47 (s18exp 0 2 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have hD50 : ∀ ℓ, s18Fm0100f0D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            have hA51 : s18Fm0100f0A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
              simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (1) * E)
            have P52 := s18Fm0100f0 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD50 hA51
            have T53 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P52.1 (s18exp 1 3 0)
              simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 0) + (κ 1 1)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 ^ 2 * (κ' 0 0) - l3 ^ 2 * (κ' 0 1) - l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
            have T54 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P52.2.1 (s18exp 1 1 1)
              simp (config := {decide := true}) only [s18Fm0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 0) + (κ 1 1)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l3 * (κ' 0 0) + l3 * (κ' 0 1) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (1) * T48 + (-1) * (1) * T49 + (-1) * (-1) * T53)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T48)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T48 + (-1) * (-1) * T49 + (-1) * (1) * T53 + (-1) * (-1) * T54)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T48 + (-1) * (-1) * T53 + (-1) * (1) * T54)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD55 : ∀ ℓ, s18Fm0011f2D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA56 : s18Fm0011f2A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P57 := s18Fm0011f2 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD55 hA56
      have T58 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P57 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
      have T59 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P57 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
      have hD60 : ∀ ℓ, s18Fm0111f0D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA61 : s18Fm0111f0A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m3 * p) * hz1)
      have P62 := s18Fm0111f0 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD60 hA61
      have T63 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P62.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T64 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P62.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T59 + (1) * (-1) * T63 + (1) * (-1) * T64)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T58 + (1) * (-1) * T59 + (1) * (1) * T63 + (1) * (1) * T64)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T64)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T58 + (1) * (1) * T59 + (1) * (-1) * T64)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 0) + (κ 1 0)) = 0
    · by_cases hz3 : (l3 * p + (κ 0 1) + (κ 1 1)) = 0
      · by_cases hz4 : ((κ 1 1)) = 0
        · have hD65 : ∀ ℓ, s18Fm0011f2D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA66 : s18Fm0011f2A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
            simp (config := {decide := true}) only [s18Fm0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (-l0 ^ 2 * m3 * p) * hz3 - (1) * (l0 ^ 2 * m3 * p) * hz4)
          have P67 := s18Fm0011f2 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD65 hA66
          have T68 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P67 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) * (l0) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 0 0) - l0 ^ 2 * (κ' 0 1) - l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz2 - (-1) * (-l0 ^ 2 * (κ' 0 0)) * hz3 - (-1) * (l0 ^ 2 * (κ' 0 0) + l0 ^ 2 * (κ' 0 1)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
          have T69 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P67 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) * (l0) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 ^ 2 * (κ' 0 0) + l0 ^ 2 * (κ' 1 0)) * hz3 - (1) * (-l0 ^ 2 * (κ' 0 0) - l0 ^ 2 * (κ' 0 1) - l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
          have hD70 : ∀ ℓ, s18Fm0100f0D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA71 : s18Fm0100f0A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz2) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (2 * m3 * (κ 1 0) + m3 * (κ 1 1)) * hz4)
          have P72 := s18Fm0100f0 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD70 hA71
          have T73 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P72.2.1 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0) - l0 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz2) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T74 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P72.2.1 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fm0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz2) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T73 + (-1) * (1) * T74)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T68 + (-1) * (1) * T73 + (-1) * (-1) * T74)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T74)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T68 + (-1) * (-1) * T69 + (-1) * (1) * T74)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · by_cases hz5 : ((κ 1 0) + (κ 1 1)) = 0
          · have hD75 : ∀ ℓ, s18Fm0011f3D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA76 : s18Fm0011f3A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h + (1) * hz2 + (-1) * hz5) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
              simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m3 * p) * hz2 - (-1) * (l0 ^ 2 * m3 * p) * hz5)
            have P77 := s18Fm0011f3 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD75 hA76
            have T78 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
              have E := s18coeff_eq_zero P77 (s18exp 1 2 0)
              simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (l0) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l0 * l3 * (κ' 0 0) + l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1)) * hz2 - (1) * (-l0 * l3 * (κ' 0 0) - l0 * l3 * (κ' 0 1)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h + (1) * hz2 + (-1) * hz5) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have T79 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P77 (s18exp 0 3 0)
              simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (l0) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * l3 * (κ' 1 0) + l0 * l3 * (κ' 1 1)) * hz2 - (1) * (-l0 * l3 * (κ' 1 0) - l0 * l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h + (1) * hz2 + (-1) * hz5) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have hD80 : ∀ ℓ, s18Fm0111f0D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA81 : s18Fm0111f0A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
              simp (config := {decide := true}) only [s18Fm0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (1) * E - (1) * (-l0 ^ 2 * m3 * p) * hz2 - (1) * (-l0 ^ 2 * m3 * p) * hz3 - (1) * (l0 ^ 2 * m3 * p) * hz5)
            have P82 := s18Fm0111f0 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD80 hA81
            have T83 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P82.1 (s18exp 0 2 0)
              simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (p) * (l3) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2 - (1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz3 - (1) * (l0 * (κ' 0 1) + l0 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have T84 : ((κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P82.1 (s18exp 2 0 0)
              simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (p) * (l3) * (l0) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l0 * (κ' 1 0)) * hz2 - (-1) * (l0 * (κ' 1 0)) * hz3 - (-1) * (-l0 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T78 + (1) * (1) * T79 + (1) * (-1) * T83 + (1) * (-1) * T84)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T79 + (1) * (1) * T83 + (1) * (1) * T84)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T84)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T79 + (1) * (-1) * T84)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
          · have hD85 : ∀ ℓ, s18Fm0011f3D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA86 : s18Fm0011f3A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz2) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
              simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (1) * E - (1) * (-l0 ^ 2 * m3 * p) * hz2)
            have P87 := s18Fm0011f3 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD85 hA86
            have T88 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
              have E := s18coeff_eq_zero P87 (s18exp 1 2 0)
              simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * (l0) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (l0 * l3 * (κ' 0 0) + l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz2) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have T89 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P87 (s18exp 0 3 0)
              simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * (l0) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l0 * l3 * (κ' 1 0) + l0 * l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz2) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have hD90 : ∀ ℓ, s18Fm0100f0D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            have hA91 : s18Fm0100f0A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
              simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (1) * E)
            have P92 := s18Fm0100f0 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD90 hA91
            have T93 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P92.2.1 (s18exp 1 0 1)
              simp (config := {decide := true}) only [s18Fm0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 0) + (κ 1 1)) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have T94 : ((κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P92.2.1 (s18exp 2 0 0)
              simp (config := {decide := true}) only [s18Fm0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 1 0) + (κ 1 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T93 + (-1) * (1) * T94)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T88 + (-1) * (1) * T93 + (-1) * (-1) * T94)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T94)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T89 + (-1) * (1) * T94)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD95 : ∀ ℓ, s18Fm0011f0D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA96 : s18Fm0011f0A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hz3 (by linear_combination (1) * h) : (l3 * p + (κ 0 1) + (κ 1 1)) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0011f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E - (1) * (l0 ^ 2 * m3 * p) * hz2)
        have P97 := s18Fm0011f0 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD95 hA96
        have T98 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P97.1 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz2) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
        have T99 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P97.1 (s18exp 0 1 0)
          simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have T100 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P97.2.1 (s18exp 0 0 1)
          simp (config := {decide := true}) only [s18Fm0011f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have T101 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P97.2.1 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0011f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l0) ^ 3 * ((κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 3 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T100 + (1) * (-1) * T101)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T98 + (1) * (1) * T99 + (1) * (-1) * T100 + (1) * (1) * T101)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T101)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T98 + (1) * (-1) * T101)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD102 : ∀ ℓ, s18Fm0001f3D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA103 : s18Fm0001f3A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P104 := s18Fm0001f3 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD102 hA103
      have T105 : ((κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P104 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 1 0)) * (l0) * ((κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T106 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P104 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 1 0)) * (l0) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hD107 : ∀ ℓ, s18Fm0011f3D ![l0, 0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA108 : s18Fm0011f3A ![l0, 0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P109 := s18Fm0011f3 (l := ![l0, 0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD107 hA108
      have T110 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P109 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 1 0)) * (l0) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
      have T111 : ((κ' 0 0) + (κ' 0 1) - (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P104 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 1 0)) * (l0) * ((κ' 0 0) + (κ' 0 1) - (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (1) * T105 + (-1) * (-1) * T110)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T105)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T106 + (-1) * (1) * T110 + (-1) * (-1) * T111)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T110 + (-1) * (1) * T111)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(2, 5)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPat25 {l0 l2 m0 m1 m2 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![l0, 0, l2, 0] ![m0, m1, m2, 0] p κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ (l2 * p + (κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD5 : ∀ ℓ, s18Fm0001f3D ![l0, 0, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA6 : s18Fm0001f3A ![l0, 0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m2 * p) * hz1 - (-1) * (-l0 ^ 2 * m2 * p) * hz3)
        have P7 := s18Fm0001f3 (l := ![l0, 0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD5 hA6
        have T8 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P7 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1 - (-1) * (-l2 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T9 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P7 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T10 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P7 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l0) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1)) * hz1 - (-1) * (-l0 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have T11 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P7 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l0) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz1 - (1) * (l0 * (κ' 1 0) + l0 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T8)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T10)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T9)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T9 + (-1) * (-1) * T11)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz4 : ((κ 1 1)) = 0
        · have hD12 : ∀ ℓ, s18Fm0010f3D ![l0, 0, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA13 : s18Fm0010f3A ![l0, 0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0010f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P14 := s18Fm0010f3 (l := ![l0, 0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD12 hA13
          have T15 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P14 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T16 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P14 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hD17 : ∀ ℓ, s18Fm0100f0D ![l0, 0, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA18 : s18Fm0100f0A ![l0, 0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (2 * m2 * (κ 1 0) + m2 * (κ 1 1)) * hz4)
          have P19 := s18Fm0100f0 (l := ![l0, 0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD17 hA18
          have T20 : ((κ' 0 0) + 2 * (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P19.2.1 (s18exp 2 0 1)
            simp (config := {decide := true}) only [s18Fm0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0) + 2 * (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + 2 * l2 * (κ' 1 0) + 2 * l2 * (κ' 1 1)) * hz1 - (-1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz2 - (-1) * (-l2 * (κ' 0 0) - 2 * l2 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T21 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P19.2.1 (s18exp 1 0 2)
            simp (config := {decide := true}) only [s18Fm0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz1 - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz2 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (-1) * T20 + (1) * (2) * T21)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T15 + (1) * (1) * T20 + (1) * (-2) * T21)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T20 + (1) * (-1) * T21)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T16 + (1) * (-1) * T20 + (1) * (1) * T21)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD22 : ∀ ℓ, s18Fm0001f2D ![l0, 0, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA23 : s18Fm0001f2A ![l0, 0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 1)) * hz2)
          have P24 := s18Fm0001f2 (l := ![l0, 0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD22 hA23
          have T25 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P24 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T26 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P24 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T27 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P24 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0) - l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hD28 : ∀ ℓ, s18Fm0010f3D ![l0, 0, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA29 : s18Fm0010f3A ![l0, 0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0010f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P30 := s18Fm0010f3 (l := ![l0, 0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD28 hA29
          have T31 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P30 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T27 + (-1) * (1) * T31)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T25 + (-1) * (1) * T27 + (-1) * (-1) * T31)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T31)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T25 + (-1) * (-1) * T26 + (-1) * (1) * T31)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD32 : ∀ ℓ, s18Fm0011f2D ![l0, 0, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA33 : s18Fm0011f2A ![l0, 0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
        simp (config := {decide := true}) only [s18Fm0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P34 := s18Fm0011f2 (l := ![l0, 0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD32 hA33
      have T35 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P34 (s18exp 3 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have T36 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P34 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have hD37 : ∀ ℓ, s18Fm0111f0D ![l0, 0, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA38 : s18Fm0111f0A ![l0, 0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m2 * p) * hz1)
      have P39 := s18Fm0111f0 (l := ![l0, 0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD37 hA38
      have T40 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P39.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T41 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P39.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T36 + (1) * (-1) * T40 + (1) * (-1) * T41)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T35 + (1) * (-1) * T36 + (1) * (1) * T40 + (1) * (1) * T41)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T41)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T35 + (1) * (1) * T36 + (1) * (-1) * T41)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · have hD42 : ∀ ℓ, s18Fm0111f3D ![l0, 0, l2, 0] ℓ ≠ 0 := s18forall4
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
    have hA43 : s18Fm0111f3A ![l0, 0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
      have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
      simp (config := {decide := true}) only [s18Fm0111f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      linear_combination (1) * E)
    have P44 := s18Fm0111f3 (l := ![l0, 0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD42 hA43
    have T45 : ((κ 0 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P44 (s18exp 0 2 1)
      simp (config := {decide := true}) only [s18Fm0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T46 : ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P44 (s18exp 0 2 0)
      simp (config := {decide := true}) only [s18Fm0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l0) ^ 2 * ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T47 : ((κ 0 1) * (κ' 0 0) - (κ 0 0) * (κ' 0 1) + (κ 0 0) * (κ' 1 0) + (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P44 (s18exp 1 1 1)
      simp (config := {decide := true}) only [s18Fm0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 1) * (κ' 0 0) - (κ 0 0) * (κ' 0 1) + (κ 0 0) * (κ' 1 0) + (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T48 : ((κ 0 0) * (κ' 0 0) - (κ 0 1) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) - (κ 0 0) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P44 (s18exp 2 1 0)
      simp (config := {decide := true}) only [s18Fm0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 0) * (κ' 0 0) - (κ 0 1) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) - (κ 0 0) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 0 0 = 0 by linear_combination (1) * (-(κ 0 0) ^ 2 * (κ 0 1)) * T45 + (1) * (-(κ 0 0) ^ 2 * (κ 0 1)) * T46 + (1) * ((κ 0 0) ^ 3) * T47 + (1) * ((κ 0 0) ^ 3) * T48)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 0 1 = 0 by linear_combination (1) * (2 * (κ 0 0) ^ 2 * (κ 0 1) - (κ 0 0) * (κ 0 1) ^ 2) * T45 + (1) * ((κ 0 0) ^ 3 + 2 * (κ 0 0) ^ 2 * (κ 0 1) - (κ 0 0) * (κ 0 1) ^ 2) * T46 + (1) * (-(κ 0 0) ^ 3 + (κ 0 0) ^ 2 * (κ 0 1)) * T47 + (1) * ((κ 0 0) ^ 2 * (κ 0 1)) * T48)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 1 0 = 0 by linear_combination (1) * ((κ 0 0) ^ 3) * T45 + (1) * ((κ 0 0) ^ 3) * T46)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 1 1 = 0 by linear_combination (1) * (-(κ 0 0) ^ 3 + (κ 0 0) ^ 2 * (κ 0 1)) * T45 + (1) * ((κ 0 0) ^ 2 * (κ 0 1)) * T46)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

end

end IntegrableSystems.CubeType.O2ConjS1
