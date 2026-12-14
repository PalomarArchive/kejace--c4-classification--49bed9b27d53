module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstCPts

/-!
# S1.8 first pair: lower zero patterns 3 (constant exit), generated

Generated case analyses on `κ` (lane-L17 scripts): for each lower zero pattern, `κ′ = 0` or the lower
rule is of type (L) (stated as polynomial conditions on `κ`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
/-- Pattern `(3, N)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPat3N {l0 l2 l3 m0 m1 m2 m3 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0) (hl23 : l2 + l3 ≠ 0) (hm2 : m2 ≠ 0) (hm3 : m3 ≠ 0) (hm23 : m2 + m3 ≠ 0)
    (hF : s18FRel ![l0, -l0, l2, l3] ![m0, m1, m2, m3] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz3 : ((κ 0 1)) = 0
    · by_cases hz4 : ((κ 1 0)) = 0
      · by_cases hz5 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz3), (by linear_combination (1) * hz4), (by linear_combination (1) * hz5)⟩
        · have hD6 : ∀ ℓ, s18Fc0001f0D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA7 : s18Fc0001f0A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz3 - (-1) * (-m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz4)
          have P8 := s18Fc0001f0 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD6 hA7
          have T9 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P8.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz3 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T10 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P8.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz3 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T11 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P8.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 1 1)) * hz3 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T12 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P8.2.2 (s18exp 1 1 2)
            simp (config := {decide := true}) only [s18Fc0001f0K3, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * l3 * (κ' 0 0) + l3 ^ 2 * (κ' 0 0) + l2 * l3 * (κ' 0 1) + l3 ^ 2 * (κ' 0 1) + l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) + l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (-l2 ^ 2 * (κ' 0 0) - l2 * l3 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1) - l2 * l3 * (κ' 0 1) - l2 ^ 2 * (κ' 1 0) - l2 * l3 * (κ' 1 0) - l2 ^ 2 * (κ' 1 1) - l2 * l3 * (κ' 1 1)) * hz3 - (-1) * (l2 * l3 * (κ' 0 0) + l3 ^ 2 * (κ' 0 0) + l2 * l3 * (κ' 0 1) + l3 ^ 2 * (κ' 0 1) + l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) + l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T9 + (1) * (-1) * T10)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T9 + (1) * (-1) * T11 + (1) * (1) * T12)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T10)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T11)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD13 : ∀ ℓ, s18Fc0010f3D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA14 : s18Fc0010f3A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fc0010f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P15 := s18Fc0010f3 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD13 hA14
        have T16 : (2 * (κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P15 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * (2 * (κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T17 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P15 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD18 : ∀ ℓ, s18Fc0101f3D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA19 : s18Fc0101f3A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (l2 * m2 * (κ 0 0) + l2 * m3 * (κ 0 0)) * hz1)
        have P20 := s18Fc0101f3 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD18 hA19
        have T21 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P20 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have hD22 : ∀ ℓ, s18Fc0110f3D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA23 : s18Fc0110f3A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fc0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E - (1) * (l0 * m2 * (κ 1 0)) * hz1)
        have P24 := s18Fc0110f3 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD22 hA23
        have T25 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P24 (s18exp 1 2 1)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 ^ 2 * (κ' 1 0)) * hz1 - (-1) * (-l2 ^ 2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T17)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T16 + (1) * (-2) * T17)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T25)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T21 + (1) * (-1) * T25)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD26 : ∀ ℓ, s18Fc0111f0D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA27 : s18Fc0111f0A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0) - l0 * m3 * (κ 0 0) - 2 * l0 * m2 * (κ 0 1) - 2 * l0 * m3 * (κ 0 1)) * hz1)
      have P28 := s18Fc0111f0 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD26 hA27
      have T29 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P28.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l3 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1) - l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T30 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P28.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1) + l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T31 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P28.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T32 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P28.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T29 + (1) * (-1) * T31 + (1) * (-1) * T32)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T30 + (1) * (1) * T31 + (1) * (1) * T32)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T32)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T30 + (1) * (-1) * T32)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · have hD33 : ∀ ℓ, s18Fc0111f0D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA34 : s18Fc0111f0A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-2 * l0 * m2 * (κ 0 0) - 2 * l0 * m3 * (κ 0 0) - l0 * m2 * (κ 0 1) - l0 * m3 * (κ 0 1)) * hz2)
      have P35 := s18Fc0111f0 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD33 hA34
      have T36 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P35.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l3 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1) - l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T37 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P35.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2 + l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1) + l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T38 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P35.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T39 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P35.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T36 + (1) * (-1) * T38 + (1) * (-1) * T39)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T37 + (1) * (1) * T38 + (1) * (1) * T39)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T39)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T37 + (1) * (-1) * T39)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD40 : ∀ ℓ, s18Fc0111f1D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA41 : s18Fc0111f1A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P42 := s18Fc0111f1 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD40 hA41
      have T43 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P42 (s18exp 0 3 0)
        simp (config := {decide := true}) only [s18Fc0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hD44 : ∀ ℓ, s18Fc0111f2D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      have hA45 : s18Fc0111f2A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P46 := s18Fc0111f2 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD44 hA45
      have T47 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P46 (s18exp 3 0 0)
        simp (config := {decide := true}) only [s18Fc0111f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * (l0) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T48 : ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P42 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (l0) ^ 2 * ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hD49 : ∀ ℓ, s18Fc0111f3D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      have hA50 : s18Fc0111f3A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P51 := s18Fc0111f3 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD49 hA50
      have T52 : (l2 * (κ 0 0) * (κ' 0 0) - l2 * (κ 0 1) * (κ' 0 0) + l2 * (κ 0 0) * (κ' 0 1) - l3 * (κ 0 0) * (κ' 0 1) - l2 * (κ 0 0) * (κ' 1 0) - l2 * (κ 0 0) * (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P51 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (l0) * (l2 * (κ 0 0) * (κ' 0 0) - l2 * (κ 0 1) * (κ' 0 0) + l2 * (κ 0 0) * (κ' 0 1) - l3 * (κ 0 0) * (κ' 0 1) - l2 * (κ 0 0) * (κ' 1 0) - l2 * (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show (l3) * ((κ 0 0)) ^ 2 * κ' 0 0 = 0 by linear_combination (1) * (l2 * (κ 0 0) * (κ 0 1)) * T43 + (1) * (-l2 * (κ 0 0) ^ 2 + l3 * (κ 0 0) ^ 2) * T47 + (1) * (l2 * (κ 0 0)) * T48 + (1) * ((κ 0 0)) * T52)).resolve_left (mul_ne_zero (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)))
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show (l3) * ((κ 0 0)) ^ 2 * κ' 0 1 = 0 by linear_combination (1) * (-l2 * (κ 0 0) * (κ 0 1)) * T43 + (1) * (l2 * (κ 0 0) ^ 2) * T47 + (1) * (-l2 * (κ 0 0)) * T48 + (1) * (-(κ 0 0)) * T52)).resolve_left (mul_ne_zero (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)))
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show (l3) * ((κ 0 0)) ^ 2 * κ' 1 0 = 0 by linear_combination (1) * (l3 * (κ 0 0) ^ 2 - l2 * (κ 0 0) * (κ 0 1)) * T43 + (1) * (l2 * (κ 0 0) ^ 2 - l3 * (κ 0 0) ^ 2) * T47 + (1) * (-l2 * (κ 0 0)) * T48 + (1) * (-(κ 0 0)) * T52)).resolve_left (mul_ne_zero (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)))
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show (l3) * ((κ 0 0)) ^ 2 * κ' 1 1 = 0 by linear_combination (1) * (-l3 * (κ 0 0) ^ 2 + l2 * (κ 0 0) * (κ 0 1) + l3 * (κ 0 0) * (κ 0 1) - l2 * (κ 0 1) ^ 2) * T43 + (1) * (-l2 * (κ 0 0) ^ 2 + l3 * (κ 0 0) ^ 2 + l2 * (κ 0 0) * (κ 0 1) - l3 * (κ 0 0) * (κ 0 1)) * T47 + (1) * (l2 * (κ 0 0) + l3 * (κ 0 0) - l2 * (κ 0 1)) * T48 + (1) * ((κ 0 0) - (κ 0 1)) * T52)).resolve_left (mul_ne_zero (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)))
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(3, 4)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPat34 {l0 l3 m0 m1 m3 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl3 : l3 ≠ 0) (hm3 : m3 ≠ 0)
    (hF : s18FRel ![l0, -l0, 0, l3] ![m0, m1, 0, m3] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz3 : ((κ 0 1)) = 0
    · by_cases hz4 : ((κ 1 0)) = 0
      · by_cases hz6 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz3), (by linear_combination (1) * hz4), (by linear_combination (1) * hz6)⟩
        · have hD7 : ∀ ℓ, s18Fc0010f0D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA8 : s18Fc0010f0A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz1 - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz3 - (1) * (m3 * (κ 1 0) + 2 * m3 * (κ 1 1)) * hz4)
          have P9 := s18Fc0010f0 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD7 hA8
          have T10 : (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz3 - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T11 : (2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 1 0)) * hz1 - (-1) * (-l3 * (κ' 1 0)) * hz3 - (-1) * (l3 * (κ' 0 0) + l3 * (κ' 0 1) + l3 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T12 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0) - l0 * (κ' 1 0)) * hz1 - (-1) * (-l0 * (κ' 0 0) - l0 * (κ' 1 0)) * hz3 - (-1) * (-l0 * (κ' 0 0) - l0 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T13 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1 - (1) * (l0 * (κ' 1 0)) * hz3 - (1) * (l0 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T12 + (-1) * (1) * T13)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T10 + (-1) * (1) * T11 + (-1) * (2) * T12 + (-1) * (-2) * T13)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T13)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T11 + (-1) * (2) * T13)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz5 : ((κ 1 1)) = 0
        · have hD14 : ∀ ℓ, s18Fc0010f0D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA15 : s18Fc0010f0A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz1 - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz3 - (1) * (2 * m3 * (κ 1 0) + m3 * (κ 1 1)) * hz5)
          have P16 := s18Fc0010f0 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD14 hA15
          have T17 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P16.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 * (κ' 1 0)) * hz1 - (1) * (-l3 * (κ' 1 0)) * hz3 - (1) * (-2 * l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T18 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P16.1 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz3 - (1) * (2 * l3 * (κ' 0 0) + l3 * (κ' 0 1) + 2 * l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T19 : (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P16.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz3 - (-1) * (-2 * l3 * (κ' 0 0) - l3 * (κ' 0 1) - 2 * l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T20 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P16.1 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T17 + (-1) * (-2) * T18 + (-1) * (1) * T19)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T17 + (-1) * (3) * T18 + (-1) * (-2) * T19 + (-1) * (1) * T20)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T17 + (-1) * (1) * T18 + (-1) * (-1) * T19)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T17 + (-1) * (-1) * T18 + (-1) * (1) * T19 + (-1) * (-1) * T20)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD21 : ∀ ℓ, s18Fc0011f1D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA22 : s18Fc0011f1A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0011f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (l3 * m3 * (κ 0 1) + l3 * m3 * (κ 1 1)) * hz1 - (-1) * (-l3 * m3 * (κ 1 1)) * hz3)
          have P23 := s18Fc0011f1 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD21 hA22
          have T24 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P23 (s18exp 1 3 0)
            simp (config := {decide := true}) only [s18Fc0011f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T25 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P23 (s18exp 2 2 0)
            simp (config := {decide := true}) only [s18Fc0011f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 ^ 2 * (κ' 0 0) + l3 ^ 2 * (κ' 0 1) + l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have hD26 : ∀ ℓ, s18Fc0100f1D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA27 : s18Fc0100f1A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0100f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (l3 * m3 * (κ 1 1)) * hz1 - (-1) * (l3 * m3 * (κ 1 1)) * hz3)
          have P28 := s18Fc0100f1 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD26 hA27
          have T29 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P28 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T30 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P28 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T24 + (1) * (-1) * T29 + (1) * (-1) * T30)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T25 + (1) * (1) * T29 + (1) * (1) * T30)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T30)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T25 + (1) * (-1) * T30)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD31 : ∀ ℓ, s18Fc0111f0D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA32 : s18Fc0111f0A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 * m3 * (κ 0 0) - 2 * l0 * m3 * (κ 0 1)) * hz1)
      have P33 := s18Fc0111f0 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD31 hA32
      have T34 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P33.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 0 1) - l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T35 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P33.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T36 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P33.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T37 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P33.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T34 + (1) * (-1) * T36 + (1) * (-1) * T37)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T35 + (1) * (1) * T36 + (1) * (1) * T37)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T37)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T35 + (1) * (-1) * T37)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · have hD38 : ∀ ℓ, s18Fc0111f0D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA39 : s18Fc0111f0A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-2 * l0 * m3 * (κ 0 0) - l0 * m3 * (κ 0 1)) * hz2)
      have P40 := s18Fc0111f0 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD38 hA39
      have T41 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P40.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 0 1) - l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T42 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P40.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T43 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P40.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T44 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P40.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T41 + (1) * (-1) * T43 + (1) * (-1) * T44)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T42 + (1) * (1) * T43 + (1) * (1) * T44)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T44)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T42 + (1) * (-1) * T44)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD45 : ∀ ℓ, s18Fc0110f2D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      have hA46 : s18Fc0110f2A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
        simp (config := {decide := true}) only [s18Fc0110f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P47 := s18Fc0110f2 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD45 hA46
      have T48 : ((κ' 0 0)) = 0 := by
        have E := s18coeff_eq_zero P47 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fc0110f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have T49 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P47 (s18exp 1 3 0)
        simp (config := {decide := true}) only [s18Fc0110f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have hD50 : ∀ ℓ, s18Fc0111f1D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA51 : s18Fc0111f1A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P52 := s18Fc0111f1 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD50 hA51
      have T53 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P52 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fc0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have T54 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P52 (s18exp 3 1 0)
        simp (config := {decide := true}) only [s18Fc0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T48)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T48 + (-1) * (-1) * T53 + (-1) * (1) * T54)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T48 + (-1) * (-1) * T49)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T48 + (-1) * (1) * T49 + (-1) * (-1) * T54)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(3, 5)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPat35 {l0 l2 m0 m1 m2 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0)
    (hF : s18FRel ![l0, -l0, l2, 0] ![m0, m1, m2, 0] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz3 : ((κ 1 0)) = 0
      · by_cases hz4 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz2), (by linear_combination (1) * hz3), (by linear_combination (1) * hz4)⟩
        · have hD5 : ∀ ℓ, s18Fc0001f0D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA6 : s18Fc0001f0A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz2 - (-1) * (-m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz3)
          have P7 := s18Fc0001f0 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD5 hA6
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
      · have hD12 : ∀ ℓ, s18Fc0010f3D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA13 : s18Fc0010f3A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fc0010f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P14 := s18Fc0010f3 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD12 hA13
        have T15 : (2 * (κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * (2 * (κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T16 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD17 : ∀ ℓ, s18Fc0101f3D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA18 : s18Fc0101f3A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (l2 * m2 * (κ 0 0)) * hz1)
        have P19 := s18Fc0101f3 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD17 hA18
        have T20 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P19 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have hD21 : ∀ ℓ, s18Fc0110f3D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA22 : s18Fc0110f3A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fc0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E - (1) * (l0 * m2 * (κ 1 0)) * hz1)
        have P23 := s18Fc0110f3 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD21 hA22
        have T24 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P23 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 ^ 2 * (κ' 1 0)) * hz1 - (1) * (l2 ^ 2 * (κ' 0 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T16)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T15 + (1) * (-2) * T16)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T24)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T20 + (1) * (-1) * T24)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD25 : ∀ ℓ, s18Fc0011f2D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA26 : s18Fc0011f2A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
        simp (config := {decide := true}) only [s18Fc0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P27 := s18Fc0011f2 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD25 hA26
      have T28 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P27 (s18exp 3 1 0)
        simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have T29 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P27 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have hD30 : ∀ ℓ, s18Fc0111f0D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA31 : s18Fc0111f0A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0) - 2 * l0 * m2 * (κ 0 1)) * hz1)
      have P32 := s18Fc0111f0 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD30 hA31
      have T33 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P32.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T34 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P32.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T29 + (1) * (-1) * T33 + (1) * (-1) * T34)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T28 + (1) * (-1) * T29 + (1) * (1) * T33 + (1) * (1) * T34)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T34)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T28 + (1) * (1) * T29 + (1) * (-1) * T34)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · have hD35 : ∀ ℓ, s18Fc0111f3D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
    have hA36 : s18Fc0111f3A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
      have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
      simp (config := {decide := true}) only [s18Fc0111f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      linear_combination (1) * E)
    have P37 := s18Fc0111f3 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD35 hA36
    have T38 : ((κ 0 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P37 (s18exp 0 2 1)
      simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T39 : ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P37 (s18exp 0 2 0)
      simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l0) ^ 2 * ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T40 : ((κ 0 1) * (κ' 0 0) - (κ 0 0) * (κ' 0 1) + (κ 0 0) * (κ' 1 0) + (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P37 (s18exp 1 1 1)
      simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 1) * (κ' 0 0) - (κ 0 0) * (κ' 0 1) + (κ 0 0) * (κ' 1 0) + (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T41 : ((κ 0 0) * (κ' 0 0) - (κ 0 1) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) - (κ 0 0) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P37 (s18exp 2 1 0)
      simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 0) * (κ' 0 0) - (κ 0 1) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) - (κ 0 0) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 0 0 = 0 by linear_combination (1) * (-(κ 0 0) ^ 2 * (κ 0 1)) * T38 + (1) * (-(κ 0 0) ^ 2 * (κ 0 1)) * T39 + (1) * ((κ 0 0) ^ 3) * T40 + (1) * ((κ 0 0) ^ 3) * T41)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 0 1 = 0 by linear_combination (1) * (2 * (κ 0 0) ^ 2 * (κ 0 1) - (κ 0 0) * (κ 0 1) ^ 2) * T38 + (1) * ((κ 0 0) ^ 3 + 2 * (κ 0 0) ^ 2 * (κ 0 1) - (κ 0 0) * (κ 0 1) ^ 2) * T39 + (1) * (-(κ 0 0) ^ 3 + (κ 0 0) ^ 2 * (κ 0 1)) * T40 + (1) * ((κ 0 0) ^ 2 * (κ 0 1)) * T41)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 1 0 = 0 by linear_combination (1) * ((κ 0 0) ^ 3) * T38 + (1) * ((κ 0 0) ^ 3) * T39)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 1 1 = 0 by linear_combination (1) * (-(κ 0 0) ^ 3 + (κ 0 0) ^ 2 * (κ 0 1)) * T38 + (1) * ((κ 0 0) ^ 2 * (κ 0 1)) * T39)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(3, 6)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPat36 {l0 l2 m0 m1 m2 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0)
    (hF : s18FRel ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz7 : ((κ 0 1)) = 0
    · by_cases hz9 : ((κ 1 0)) = 0
      · by_cases hz10 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz7), (by linear_combination (1) * hz9), (by linear_combination (1) * hz10)⟩
        · have hD11 : ∀ ℓ, s18Fc0001f2D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA12 : s18Fc0001f2A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 1)) * hz7)
          have P13 := s18Fc0001f2 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD11 hA12
          have T14 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P13 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 1)) * hz1 - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1)) * hz7 - (-1) * (-l2 * (κ' 0 1)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T15 : (2 * (κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P13 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * (2 * (κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 1) + l2 * (κ' 1 1)) * hz1 - (1) * (2 * l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz7 - (1) * (l2 * (κ' 0 1) + l2 * (κ' 1 1)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T16 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P13 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T17 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P13 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 1)) * hz1 - (1) * (l2 * (κ' 0 1)) * hz7 - (1) * (l2 * (κ' 0 1)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T14 + (-1) * (1) * T17)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T17)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T14 + (-1) * (-1) * T16 + (-1) * (-1) * T17)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T14 + (-1) * (-1) * T15 + (-1) * (1) * T16)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD18 : ∀ ℓ, s18Fc0010f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA19 : s18Fc0010f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fc0010f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P20 := s18Fc0010f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD18 hA19
        have T21 : (2 * (κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P20 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * (2 * (κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T22 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P20 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD23 : ∀ ℓ, s18Fc0101f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA24 : s18Fc0101f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P25 := s18Fc0101f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD23 hA24
        have T26 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P25 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have hD27 : ∀ ℓ, s18Fc0110f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA28 : s18Fc0110f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 1 0)) * hz1)
        have P29 := s18Fc0110f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD27 hA28
        have T30 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P29 (s18exp 1 3 0)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 ^ 2 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T22)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T21 + (1) * (-2) * T22)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T30)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T26 + (1) * (-1) * T30)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz8 : ((κ 1 0)) = 0
      · have hD31 : ∀ ℓ, s18Fc0011f2D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA32 : s18Fc0011f2A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l2 * m2 * (κ 0 1)) * hz1 - (-1) * (-l2 * m2 * (κ 0 1)) * hz8)
        have P33 := s18Fc0011f2 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD31 hA32
        have T34 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P33 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1)) * hz1 - (-1) * (-l2 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hD35 : ∀ ℓ, s18Fc0111f0D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA36 : s18Fc0111f0A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0) - 2 * l0 * m2 * (κ 0 1)) * hz1)
        have P37 := s18Fc0111f0 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD35 hA36
        have T38 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P37.1 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have T39 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P37.1 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have T40 : ((κ 0 1) * (κ' 0 0) - (κ 1 1) * (κ' 0 1) + (κ 0 1) * (κ' 1 0) - (κ 1 1) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P33 (s18exp 1 3 0)
          simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l2) ^ 2 * ((κ 0 1) * (κ' 0 0) - (κ 1 1) * (κ' 0 1) + (κ 0 1) * (κ' 1 0) - (κ 1 1) * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 1 0)) * hz1 - (-1) * (-l2 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 1 0)) * hz8)).resolve_left (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 0 0 = 0 by linear_combination (1) * ((κ 1 1)) * T38 + (1) * (-(κ 0 1)) * T39 + (1) * (1) * T40)).resolve_left (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 0 1 = 0 by linear_combination (1) * ((κ 0 1)) * T34 + (1) * (-(κ 1 1)) * T38 + (1) * ((κ 0 1)) * T39 + (1) * (-1) * T40)).resolve_left (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 1 0 = 0 by linear_combination (1) * ((κ 0 1)) * T39)).resolve_left (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * κ' 1 1 = 0 by linear_combination (1) * (-(κ 0 1)) * T34 + (1) * ((κ 0 1) + (κ 1 1)) * T38 + (1) * (-(κ 0 1)) * T39 + (1) * (1) * T40)).resolve_left (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD41 : ∀ ℓ, s18Fc0010f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA42 : s18Fc0010f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fc0010f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P43 := s18Fc0010f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD41 hA42
        have T44 : (2 * (κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P43 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * (2 * (κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T45 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P43 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD46 : ∀ ℓ, s18Fc0101f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA47 : s18Fc0101f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P48 := s18Fc0101f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD46 hA47
        have T49 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P48 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have hD50 : ∀ ℓ, s18Fc0110f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA51 : s18Fc0110f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 1 0)) * hz1)
        have P52 := s18Fc0110f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD50 hA51
        have T53 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P52 (s18exp 1 2 1)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 ^ 2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T45)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T44 + (1) * (-2) * T45)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T53)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T49 + (1) * (-1) * T53)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz6 : ((κ 1 0)) = 0
      · have hD54 : ∀ ℓ, s18Fc0011f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA55 : s18Fc0011f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0)) * hz6)
        have P56 := s18Fc0011f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD54 hA55
        have T57 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P56 (s18exp 3 0 0)
          simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * (l0) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * l2 * (κ' 0 0) - l0 * l2 * (κ' 0 1)) * hz6)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD58 : ∀ ℓ, s18Fc0111f0D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA59 : s18Fc0111f0A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-2 * l0 * m2 * (κ 0 0) - l0 * m2 * (κ 0 1)) * hz2)
        have P60 := s18Fc0111f0 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD58 hA59
        have T61 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P60.1 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have T62 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P60.1 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have T63 : ((κ 1 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P56 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 1 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * l2 * (κ' 1 0)) * hz2 - (-1) * (l0 * l2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 0 0 = 0 by linear_combination (-1) * (-(κ 0 0)) * T57 + (-1) * ((κ 0 0)) * T61 + (-1) * (-(κ 1 1)) * T62 + (-1) * (1) * T63)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 0 1 = 0 by linear_combination (-1) * (-(κ 0 0)) * T61 + (-1) * ((κ 1 1)) * T62 + (-1) * (-1) * T63)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 1 0 = 0 by linear_combination (-1) * (-(κ 0 0)) * T62)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 1 1 = 0 by linear_combination (-1) * (-(κ 1 1)) * T62 + (-1) * (1) * T63)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD64 : ∀ ℓ, s18Fc0011f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA65 : s18Fc0011f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P66 := s18Fc0011f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD64 hA65
        have T67 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P66 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hD68 : ∀ ℓ, s18Fc0111f0D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA69 : s18Fc0111f0A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-2 * l0 * m2 * (κ 0 0) - l0 * m2 * (κ 0 1)) * hz2)
        have P70 := s18Fc0111f0 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD68 hA69
        have T71 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P70.1 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have T72 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P70.1 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD73 : ∀ ℓ, s18Fc0100f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA74 : s18Fc0100f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0100f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P75 := s18Fc0100f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD73 hA74
        have T76 : ((κ 1 1) * (κ' 1 0) - (κ 1 0) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P75 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l2) * ((κ 1 1) * (κ' 1 0) - (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 0 0 = 0 by linear_combination (-1) * (-(κ 1 0)) * T67 + (-1) * ((κ 1 0)) * T71 + (-1) * (-(κ 1 1)) * T72 + (-1) * (1) * T76)).resolve_left (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 0 1 = 0 by linear_combination (-1) * (-(κ 1 0)) * T71 + (-1) * ((κ 1 1)) * T72 + (-1) * (-1) * T76)).resolve_left (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 1 0 = 0 by linear_combination (-1) * (-(κ 1 0)) * T72)).resolve_left (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 1 1 = 0 by linear_combination (-1) * (-(κ 1 1)) * T72 + (-1) * (1) * T76)).resolve_left (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 0)) = 0
      · by_cases hz5 : ((κ 1 1)) = 0
        · have hD77 : ∀ ℓ, s18Fc0001f2D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA78 : s18Fc0001f2A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz5)
          have P79 := s18Fc0001f2 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD77 hA78
          have T80 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P79 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hD81 : ∀ ℓ, s18Fc0011f2D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA82 : s18Fc0011f2A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 1)) * hz3)
          have P83 := s18Fc0011f2 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD81 hA82
          have T84 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P83 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * (l0) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * l2 * (κ' 0 0) - l0 * l2 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hD85 : ∀ ℓ, s18Fc0110f2D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA86 : s18Fc0110f2A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0110f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (l2 * m2 * (κ 0 0) - l2 * m2 * (κ 0 1) - l2 * m2 * (κ 1 1)) * hz5)
          have P87 := s18Fc0110f2 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD85 hA86
          have T88 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P87 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fc0110f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 ^ 2 * (κ' 0 1)) * hz3 - (-1) * (l2 ^ 2 * (κ' 0 0) + l2 ^ 2 * (κ' 0 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
          have hD89 : ∀ ℓ, s18Fc0011f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA90 : s18Fc0011f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 0)) * hz3)
          have P91 := s18Fc0011f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD89 hA90
          have T92 : ((κ 0 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P91 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l0 * l2 * (κ' 1 1)) * hz3 - (-1) * (-l0 * l2 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 0 0 = 0 by linear_combination (1) * ((κ 0 0)) * T88)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 0 1 = 0 by linear_combination (1) * ((κ 0 0)) * T84 + (1) * (-(κ 0 0)) * T88)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 1 0 = 0 by linear_combination (1) * ((κ 0 0)) * T80 + (1) * (-(κ 0 0)) * T88)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) * κ' 1 1 = 0 by linear_combination (1) * ((κ 0 1)) * T80 + (1) * (-(κ 0 1)) * T88 + (1) * (-1) * T92)).resolve_left (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD93 : ∀ ℓ, s18Fc0010f2D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA94 : s18Fc0010f2A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (l0 * m2 * (κ 1 1)) * hz3)
          have P95 := s18Fc0010f2 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD93 hA94
          have T96 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P95 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T97 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P95 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 0 0) + l0 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hD98 : ∀ ℓ, s18Fc0011f2D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA99 : s18Fc0011f2A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 1)) * hz3)
          have P100 := s18Fc0011f2 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD98 hA99
          have T101 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P100 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * (l0) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * l2 * (κ' 0 0) - l0 * l2 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hD102 : ∀ ℓ, s18Fc0101f1D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA103 : s18Fc0101f1A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0101f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 1)) * hz3)
          have P104 := s18Fc0101f1 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD102 hA103
          have T105 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P104 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T96)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T96 + (-1) * (-1) * T101)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T96 + (-1) * (-1) * T97)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T96 + (-1) * (1) * T97 + (-1) * (-1) * T105)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz4 : ((κ 1 1)) = 0
        · have hD106 : ∀ ℓ, s18Fc0001f2D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA107 : s18Fc0001f2A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz4)
          have P108 := s18Fc0001f2 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD106 hA107
          have T109 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P108 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hD110 : ∀ ℓ, s18Fc0010f1D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA111 : s18Fc0010f1A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m2 * (κ 0 1) + m2 * (κ 1 0) + m2 * (κ 1 1)) * hz4)
          have P112 := s18Fc0010f1 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD110 hA111
          have T113 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P112 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T114 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P112 (s18exp 2 0 1)
            simp (config := {decide := true}) only [s18Fc0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T115 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P112 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T109 + (-1) * (1) * T115)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T109 + (-1) * (-1) * T113 + (-1) * (1) * T114 + (-1) * (-1) * T115)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T115)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T114 + (-1) * (1) * T115)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD116 : ∀ ℓ, s18Fc0011f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA117 : s18Fc0011f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P118 := s18Fc0011f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD116 hA117
          have T119 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P118 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
          have hD120 : ∀ ℓ, s18Fc0100f2D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA121 : s18Fc0100f2A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P122 := s18Fc0100f2 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD120 hA121
          have T123 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P122 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hD124 : ∀ ℓ, s18Fc0100f3D ![l0, -l0, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA125 : s18Fc0100f3A ![l0, -l0, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0100f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P126 := s18Fc0100f3 (l := ![l0, -l0, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD124 hA125
          have T127 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P126 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T128 : ((κ 1 1) * (κ' 1 0) - (κ 1 0) * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P126 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l2) * ((κ 1 1) * (κ' 1 0) - (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 0 0 = 0 by linear_combination (-1) * (-(κ 1 0)) * T119 + (-1) * ((κ 1 0)) * T123 + (-1) * (-(κ 1 1)) * T127 + (-1) * (1) * T128)).resolve_left (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 0 1 = 0 by linear_combination (-1) * (-(κ 1 0)) * T123 + (-1) * ((κ 1 1)) * T127 + (-1) * (-1) * T128)).resolve_left (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 1 0 = 0 by linear_combination (-1) * (-(κ 1 0)) * T127)).resolve_left (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 1 1 = 0 by linear_combination (-1) * (-(κ 1 1)) * T127 + (-1) * (1) * T128)).resolve_left (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

end

end IntegrableSystems.CubeType.O2ConjS1
