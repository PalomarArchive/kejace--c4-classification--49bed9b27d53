module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstCPts

/-!
# S1.8 first pair: lower zero patterns A (constant exit), generated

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
/-- Pattern `(A, N)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPatAN {l2 l3 m2 m3 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0) (hl23 : l2 + l3 ≠ 0) (hm2 : m2 ≠ 0) (hm3 : m3 ≠ 0) (hm23 : m2 + m3 ≠ 0)
    (hF : s18FRel ![0, 0, l2, l3] ![0, 0, m2, m3] 0 κ κ' J) : κ' = 0 ∨ ((l3 * (κ 0 0) - l2 * (κ 0 1)) = 0 ∧ (l3 * (κ 1 0) - l2 * (κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz25 : ((κ 0 1)) = 0
    · by_cases hz28 : ((κ 1 0)) = 0
      · by_cases hz30 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (l3) * hz1 + (-l2) * hz25), (by linear_combination (l3) * hz28 + (-l2) * hz30)⟩
        · have hD31 : ∀ ℓ, s18Fc0001f0D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA32 : s18Fc0001f0A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz30 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz25 - (-1) * (-m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz28)
          have P33 := s18Fc0001f0 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD31 hA32
          have T34 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P33.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz25 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz28)).resolve_left (mul_ne_zero (fun h ↦ hz30 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T35 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P33.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz25 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz28)).resolve_left (mul_ne_zero (fun h ↦ hz30 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T36 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P33.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 1 1)) * hz25 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz28)).resolve_left (mul_ne_zero (fun h ↦ hz30 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T37 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P33.2.2 (s18exp 1 1 2)
            simp (config := {decide := true}) only [s18Fc0001f0K3, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * l3 * (κ' 0 0) + l3 ^ 2 * (κ' 0 0) + l2 * l3 * (κ' 0 1) + l3 ^ 2 * (κ' 0 1) + l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) + l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (-l2 ^ 2 * (κ' 0 0) - l2 * l3 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1) - l2 * l3 * (κ' 0 1) - l2 ^ 2 * (κ' 1 0) - l2 * l3 * (κ' 1 0) - l2 ^ 2 * (κ' 1 1) - l2 * l3 * (κ' 1 1)) * hz25 - (-1) * (l2 * l3 * (κ' 0 0) + l3 ^ 2 * (κ' 0 0) + l2 * l3 * (κ' 0 1) + l3 ^ 2 * (κ' 0 1) + l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) + l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz28)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz30 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T34 + (1) * (-1) * T35)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T34 + (1) * (-1) * T36 + (1) * (1) * T37)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T35)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T36)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz29 : ((κ 1 1)) = 0
        · have hD38 : ∀ ℓ, s18Fc0001f0D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA39 : s18Fc0001f0A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz28 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz25 - (-1) * (-2 * m2 * (κ 1 0) - m2 * (κ 1 1)) * hz29)
          have P40 := s18Fc0001f0 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD38 hA39
          have T41 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P40.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz25 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz29)).resolve_left (mul_ne_zero (fun h ↦ hz28 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T42 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P40.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 1) + l3 * (κ' 1 1)) * hz1 - (1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1)) * hz25 - (1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1)) * hz29)).resolve_left (mul_ne_zero (fun h ↦ hz28 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T43 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P40.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz25 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz29)).resolve_left (mul_ne_zero (fun h ↦ hz28 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T44 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P40.2.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 1 1)) * hz1 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1)) * hz25 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1)) * hz29)).resolve_left (mul_ne_zero (fun h ↦ hz28 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T41 + (1) * (-1) * T43)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T42 + (1) * (-1) * T44)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T43)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T44)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD45 : ∀ ℓ, s18Fc0001f2D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA46 : s18Fc0001f2A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz29 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 1)) * hz25)
          have P47 := s18Fc0001f2 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD45 hA46
          have T48 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P47 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz25)).resolve_left (mul_ne_zero (fun h ↦ hz29 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hD49 : ∀ ℓ, s18Fc0010f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA50 : s18Fc0010f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz28 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0010f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P51 := s18Fc0010f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD49 hA50
          have T52 : (2 * (κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P51 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * (2 * (κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz28 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hD53 : ∀ ℓ, s18Fc0011f1D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA54 : s18Fc0011f1A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz29 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0011f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (l3 * m2 * (κ 0 1) + l3 * m3 * (κ 0 1) + l3 * m2 * (κ 1 1) + l3 * m3 * (κ 1 1)) * hz1 - (-1) * (-l2 * m2 * (κ 0 1) - l2 * m3 * (κ 0 1) - 2 * l2 * m2 * (κ 1 1) - l3 * m2 * (κ 1 1) - 2 * l2 * m3 * (κ 1 1) - l3 * m3 * (κ 1 1)) * hz25)
          have P55 := s18Fc0011f1 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD53 hA54
          have T56 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P55 (s18exp 1 2 1)
            simp (config := {decide := true}) only [s18Fc0011f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 ^ 2 * (κ' 0 0) - l3 ^ 2 * (κ' 0 1) - l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz1 - (1) * (l2 * l3 * (κ' 0 0) + l2 * l3 * (κ' 0 1) + l2 * l3 * (κ' 1 0) + l2 * l3 * (κ' 1 1)) * hz25)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz29 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T57 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P55 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fc0011f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (l2) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz1 - (1) * (l2 * l3 * (κ' 1 0) + l2 * l3 * (κ' 1 1)) * hz25)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz29 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T52 + (1) * (-1) * T56 + (1) * (1) * T57)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T52 + (1) * (2) * T56 + (1) * (-2) * T57)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T48 + (1) * (-1) * T52 + (1) * (1) * T56 + (1) * (-1) * T57)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T48 + (1) * (1) * T52 + (1) * (-1) * T56 + (1) * (2) * T57)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz26 : ((κ 1 0)) = 0
      · by_cases hz27 : ((κ 1 1)) = 0
        · have hD58 : ∀ ℓ, s18Fc0001f0D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA59 : s18Fc0001f0A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz25 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz26 - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz27)
          have P60 := s18Fc0001f0 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD58 hA59
          have T61 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P60.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz26 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz27)).resolve_left (mul_ne_zero (fun h ↦ hz25 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T62 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P60.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz26 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz27)).resolve_left (mul_ne_zero (fun h ↦ hz25 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T63 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P60.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz1 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz26 - (-1) * (-l2 * (κ' 1 1)) * hz27)).resolve_left (mul_ne_zero (fun h ↦ hz25 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T64 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P60.2.2 (s18exp 1 1 2)
            simp (config := {decide := true}) only [s18Fc0001f0K3, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * l3 * (κ' 0 0) + l3 ^ 2 * (κ' 0 0) + l2 * l3 * (κ' 0 1) + l3 ^ 2 * (κ' 0 1) + l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) + l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (l2 * l3 * (κ' 0 0) + l3 ^ 2 * (κ' 0 0) + l2 * l3 * (κ' 0 1) + l3 ^ 2 * (κ' 0 1) + l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) + l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz26 - (-1) * (-l2 ^ 2 * (κ' 0 0) - l2 * l3 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1) - l2 * l3 * (κ' 0 1) - l2 ^ 2 * (κ' 1 0) - l2 * l3 * (κ' 1 0) - l2 ^ 2 * (κ' 1 1) - l2 * l3 * (κ' 1 1)) * hz27)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz25 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T61 + (1) * (-1) * T62)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T61 + (1) * (-1) * T63 + (1) * (1) * T64)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T62)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T63)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD65 : ∀ ℓ, s18Fc0010f2D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA66 : s18Fc0010f2A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz27 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l3 * m2 * (κ 1 1)) * hz1 - (-1) * (-l3 * m2 * (κ 1 1)) * hz26)
          have P67 := s18Fc0010f2 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD65 hA66
          have T68 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P67 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0)) * hz1 - (1) * (l3 * (κ' 0 0)) * hz26)).resolve_left (mul_ne_zero (fun h ↦ hz27 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T69 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P67 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz26)).resolve_left (mul_ne_zero (fun h ↦ hz27 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hD70 : ∀ ℓ, s18Fc0100f0D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA71 : s18Fc0100f0A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz27 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m2 * (κ 1 0) + m3 * (κ 1 0) + 2 * m2 * (κ 1 1) + 2 * m3 * (κ 1 1)) * hz26)
          have P72 := s18Fc0100f0 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD70 hA71
          have T73 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P72.2.1 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fc0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1) - l3 * (κ' 1 1)) * hz1 - (1) * (l2 * (κ' 1 0)) * hz26)).resolve_left (mul_ne_zero (fun h ↦ hz27 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T74 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P72.2.2 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0100f0K3, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 0 1) + l3 * (κ' 0 1) + l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1) + l3 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz26)).resolve_left (mul_ne_zero (fun h ↦ hz27 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (-1) * T73 + (1) * (1) * T74)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T68 + (1) * (1) * T73 + (1) * (-1) * T74)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T73)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T68 + (1) * (1) * T69 + (1) * (-1) * T73)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD75 : ∀ ℓ, s18Fc0010f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA76 : s18Fc0010f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz26 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fc0010f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P77 := s18Fc0010f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD75 hA76
        have T78 : (2 * (κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P77 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * (2 * (κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz26 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hD79 : ∀ ℓ, s18Fc0100f2D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA80 : s18Fc0100f2A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz26 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz25 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P81 := s18Fc0100f2 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD79 hA80
        have T82 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P81 (s18exp 3 0 0)
          simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz26 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hD83 : ∀ ℓ, s18Fc0111f1D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA84 : s18Fc0111f1A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz25 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P85 := s18Fc0111f1 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD83 hA84
        have T86 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P85 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fc0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l3 ^ 2 * (κ' 0 0) + l3 ^ 2 * (κ' 0 1) + l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz25 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hD87 : ∀ ℓ, s18Fc0101f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA88 : s18Fc0101f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz26 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (l2 * m2 * (κ 0 0) + l2 * m3 * (κ 0 0)) * hz1)
        have P89 := s18Fc0101f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD87 hA88
        have T90 : (l3 * (κ 1 0) * (κ' 0 0) + l2 * (κ 1 1) * (κ' 0 0) + l3 * (κ 1 0) * (κ' 0 1) + 2 * l2 * (κ 1 0) * (κ' 1 0) + l2 * (κ 1 0) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P89 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l2) * (l3 * (κ 1 0) * (κ' 0 0) + l2 * (κ 1 1) * (κ' 0 0) + l3 * (κ 1 0) * (κ' 0 1) + 2 * l2 * (κ 1 0) * (κ' 1 0) + l2 * (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * l3 * (κ' 0 0) - l2 ^ 2 * (κ' 1 0)) * hz1)).resolve_left (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * κ' 0 0 = 0 by linear_combination (-1) * (-l2 * (κ 1 0)) * T78 + (-1) * (l2 * (κ 1 0)) * T82)).resolve_left (mul_ne_zero (fun h ↦ hz26 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * κ' 0 1 = 0 by linear_combination (-1) * (l2 * (κ 1 0)) * T78 + (-1) * (-2 * l2 * (κ 1 0)) * T82)).resolve_left (mul_ne_zero (fun h ↦ hz26 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * κ' 1 0 = 0 by linear_combination (-1) * (l2 * (κ 1 1)) * T78 + (-1) * (-l2 * (κ 1 0) + l3 * (κ 1 0) - l2 * (κ 1 1)) * T82 + (-1) * (l2 * (κ 1 0)) * T86 + (-1) * (-1) * T90)).resolve_left (mul_ne_zero (fun h ↦ hz26 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * κ' 1 1 = 0 by linear_combination (-1) * (-l2 * (κ 1 1)) * T78 + (-1) * (2 * l2 * (κ 1 0) - l3 * (κ 1 0) + l2 * (κ 1 1)) * T82 + (-1) * (-2 * l2 * (κ 1 0)) * T86 + (-1) * (1) * T90)).resolve_left (mul_ne_zero (fun h ↦ hz26 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz23 : ((κ 1 0)) = 0
      · by_cases hz24 : ((κ 1 1)) = 0
        · have hD91 : ∀ ℓ, s18Fc0001f0D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA92 : s18Fc0001f0A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * m2 * (κ 0 0) - m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz2 - (-1) * (-2 * m2 * (κ 0 0) - m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz23 - (-1) * (-2 * m2 * (κ 0 0) - m2 * (κ 1 1)) * hz24)
          have P93 := s18Fc0001f0 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD91 hA92
          have T94 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P93.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz2 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz23 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz24)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T95 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P93.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1)) * hz2 - (1) * (l3 * (κ' 0 1) + l3 * (κ' 1 1)) * hz23 - (1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1)) * hz24)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T96 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P93.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz2 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz23 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz24)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T97 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P93.2.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1)) * hz2 - (-1) * (-l3 * (κ' 1 1)) * hz23 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1)) * hz24)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T94 + (1) * (-1) * T96)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T95 + (1) * (-1) * T97)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T96)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T97)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD98 : ∀ ℓ, s18Fc0001f2D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA99 : s18Fc0001f2A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz24 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 1)) * hz2)
          have P100 := s18Fc0001f2 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD98 hA99
          have T101 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P100 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz24 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hD102 : ∀ ℓ, s18Fc0010f1D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA103 : s18Fc0010f1A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz24 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m3 * (κ 1 0) - m3 * (κ 1 1)) * hz2 - (-1) * (-m3 * (κ 1 1)) * hz23)
          have P104 := s18Fc0010f1 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD102 hA103
          have T105 : (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P104 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz24 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T106 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P104 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fc0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0)) * hz2 - (1) * (l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz23)).resolve_left (mul_ne_zero (fun h ↦ hz24 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T107 : (l2 * (κ' 1 0) + 2 * l3 * (κ' 1 0) + l3 * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P104 (s18exp 2 0 1)
            simp (config := {decide := true}) only [s18Fc0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 * (κ' 1 0) + 2 * l3 * (κ' 1 0) + l3 * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz2 - (-1) * (-l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz23)).resolve_left (fun h ↦ hz24 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show (l3) * κ' 0 0 = 0 by linear_combination (1) * (l3) * T101 + (1) * (-l3) * T106)).resolve_left (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show (l3) * κ' 0 1 = 0 by linear_combination (1) * (-2 * l3) * T101 + (1) * (l3) * T105 + (1) * (l2 + 2 * l3) * T106 + (1) * (-1) * T107)).resolve_left (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show (l3) * κ' 1 0 = 0 by linear_combination (1) * (l3) * T106)).resolve_left (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show (l3) * κ' 1 1 = 0 by linear_combination (1) * (-l2 - 2 * l3) * T106 + (1) * (1) * T107)).resolve_left (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD108 : ∀ ℓ, s18Fc0011f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA109 : s18Fc0011f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz23 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P110 := s18Fc0011f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD108 hA109
        have T111 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P110 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz23 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hD112 : ∀ ℓ, s18Fc0110f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA113 : s18Fc0110f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz23 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P114 := s18Fc0110f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD112 hA113
        have T115 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P114 (s18exp 1 3 0)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * (l2) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 ^ 2 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz23 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hD116 : ∀ ℓ, s18Fc0111f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA117 : s18Fc0111f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0111f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P118 := s18Fc0111f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD116 hA117
        have T119 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P118 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 ^ 2 * (κ' 0 0)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hD120 : ∀ ℓ, s18Fc0100f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA121 : s18Fc0100f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz23 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0100f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P122 := s18Fc0100f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD120 hA121
        have T123 : (l2 * (κ 1 1) * (κ' 1 0) + l3 * (κ 1 0) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P122 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show 1 * (l2 * (κ 1 1) * (κ' 1 0) + l3 * (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (one_ne_zero)
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * κ' 0 0 = 0 by linear_combination (1) * (l3 * (κ 1 0)) * T119)).resolve_left (mul_ne_zero (fun h ↦ hz23 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * κ' 0 1 = 0 by linear_combination (1) * (l3 * (κ 1 0)) * T111 + (1) * (-l3 * (κ 1 0)) * T119)).resolve_left (mul_ne_zero (fun h ↦ hz23 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * κ' 1 0 = 0 by linear_combination (1) * (l3 * (κ 1 0)) * T115)).resolve_left (mul_ne_zero (fun h ↦ hz23 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * κ' 1 1 = 0 by linear_combination (1) * (-l2 * (κ 1 1)) * T115 + (1) * (1) * T123)).resolve_left (mul_ne_zero (fun h ↦ hz23 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 0)) = 0
      · by_cases hz21 : ((κ 1 1)) = 0
        · by_cases hz22 : ((κ 0 0) + (κ 0 1)) = 0
          · have hD124 : ∀ ℓ, s18Fc0001f2D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            have hA125 : s18Fc0001f2A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz22) : ((κ 0 1)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
              simp (config := {decide := true}) only [s18Fc0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz21)
            have P126 := s18Fc0001f2 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD124 hA125
            have T127 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
              have E := s18coeff_eq_zero P126 (s18exp 1 1 1)
              simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (-l3 * (κ' 0 1)) * hz3 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 0 1)) * hz21 - (1) * (-l3 * (κ' 0 1)) * hz22)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz22) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
            have T128 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P126 (s18exp 0 2 1)
              simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l3 * (κ' 0 1) + l3 * (κ' 1 1)) * hz3 - (-1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1)) * hz21 - (-1) * (l3 * (κ' 0 1) + l3 * (κ' 1 1)) * hz22)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz22) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
            have T129 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P126 (s18exp 0 3 0)
              simp (config := {decide := true}) only [s18Fc0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz21)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz22) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
            have hD130 : ∀ ℓ, s18Fc0101f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
              (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            have hA131 : s18Fc0101f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz22) : ((κ 0 1)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
              simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (1) * E - (1) * (-l2 * m2 * (κ 1 0)) * hz3 - (1) * (l2 * m2 * (κ 0 0) + l2 * m3 * (κ 0 0) - l2 * m2 * (κ 0 1) - l2 * m3 * (κ 0 1)) * hz22)
            have P132 := s18Fc0101f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD130 hA131
            have T133 : ((κ' 0 0)) = 0 := by
              have E := s18coeff_eq_zero P132 (s18exp 3 1 0)
              simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E - (1) * (-2 * l2 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1)) * hz3 - (1) * (-l2 ^ 2 * (κ' 0 0)) * hz22)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz22) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T133)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T127 + (1) * (-1) * T133)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T129 + (1) * (-1) * T133)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T127 + (1) * (1) * T128 + (1) * (-1) * T129 + (1) * (1) * T133)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
          · have hD134 : ∀ ℓ, s18Fc0001f0D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA135 : s18Fc0001f0A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz22 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
              simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-2 * m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz3 - (-1) * (-2 * m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz21)
            have P136 := s18Fc0001f0 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD134 hA135
            have T137 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P136.1 (s18exp 0 2 1)
              simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 0 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz3 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz21)).resolve_left (mul_ne_zero (fun h ↦ hz22 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
            have T138 : ((κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P136.1 (s18exp 1 1 1)
              simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 0 1)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz3 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz21)).resolve_left (mul_ne_zero (fun h ↦ hz22 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
            have hD139 : ∀ ℓ, s18Fc0101f0D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0101f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0101f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0101f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0101f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA140 : s18Fc0101f0A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz22 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
              simp (config := {decide := true}) only [s18Fc0101f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (1) * E - (1) * (2 * l2 * m2 * (κ 0 0) + 2 * l3 * m2 * (κ 0 0) + 2 * l2 * m2 * (κ 0 1) + 2 * l3 * m2 * (κ 0 1) - l2 * m3 * (κ 1 0) - l3 * m3 * (κ 1 0) - 2 * l2 * m3 * (κ 1 1) - 2 * l3 * m3 * (κ 1 1)) * hz3 - (1) * (2 * l2 * m2 * (κ 0 0) + 2 * l3 * m2 * (κ 0 0) + 2 * l2 * m2 * (κ 0 1) + 2 * l3 * m2 * (κ 0 1) - l2 * m3 * (κ 1 1) - l3 * m3 * (κ 1 1)) * hz21)
            have P141 := s18Fc0101f0 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD139 hA140
            have T142 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P141.1 (s18exp 1 2 1)
              simp (config := {decide := true}) only [s18Fc0101f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 0 1)) * (l2 + l3) ^ 2 * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-2 * l2 ^ 2 * (κ' 0 0) - 4 * l2 * l3 * (κ' 0 0) - 2 * l3 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1) - 2 * l2 * l3 * (κ' 0 1) - l3 ^ 2 * (κ' 0 1) - 2 * l2 ^ 2 * (κ' 1 0) - 4 * l2 * l3 * (κ' 1 0) - 2 * l3 ^ 2 * (κ' 1 0) - l2 ^ 2 * (κ' 1 1) - 2 * l2 * l3 * (κ' 1 1) - l3 ^ 2 * (κ' 1 1)) * hz3 - (1) * (-2 * l2 ^ 2 * (κ' 0 0) - 4 * l2 * l3 * (κ' 0 0) - 2 * l3 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1) - 2 * l2 * l3 * (κ' 0 1) - l3 ^ 2 * (κ' 0 1) - 2 * l2 ^ 2 * (κ' 1 0) - 4 * l2 * l3 * (κ' 1 0) - 2 * l3 ^ 2 * (κ' 1 0) - l2 ^ 2 * (κ' 1 1) - 2 * l2 * l3 * (κ' 1 1) - l3 ^ 2 * (κ' 1 1)) * hz21)).resolve_left (mul_ne_zero (fun h ↦ hz22 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)))
            have T143 : ((κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P141.1 (s18exp 3 1 0)
              simp (config := {decide := true}) only [s18Fc0101f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 0 1)) * (l2) * (l2 + l3) * ((κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-2 * l2 ^ 2 * (κ' 1 0) - 3 * l2 * l3 * (κ' 1 0) - l3 ^ 2 * (κ' 1 0) - l2 ^ 2 * (κ' 1 1) - 2 * l2 * l3 * (κ' 1 1) - l3 ^ 2 * (κ' 1 1)) * hz3 - (1) * (-l2 ^ 2 * (κ' 1 0) - l2 * l3 * (κ' 1 0)) * hz21)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz22 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T137 + (-1) * (1) * T138)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T142 + (-1) * (1) * T143)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T138)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T143)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD144 : ∀ ℓ, s18Fc0101f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA145 : s18Fc0101f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (-l2 * m2 * (κ 1 0)) * hz3)
          have P146 := s18Fc0101f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD144 hA145
          have T147 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P146 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-2 * l2 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
          have T148 : (l3 * (κ 0 0) * (κ' 0 0) + l2 * (κ 1 1) * (κ' 0 0) + l2 * (κ 0 0) * (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P146 (s18exp 2 2 0)
            simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l2) * (l3 * (κ 0 0) * (κ' 0 0) + l2 * (κ 1 1) * (κ' 0 0) + l2 * (κ 0 0) * (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * l3 * (κ' 0 0) - l2 * l3 * (κ' 0 1) - 2 * l2 ^ 2 * (κ' 1 0) - l2 ^ 2 * (κ' 1 1)) * hz3)).resolve_left (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)
          have hD149 : ∀ ℓ, s18Fc0100f0D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA150 : s18Fc0100f0A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz21 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m2 * (κ 1 0) + m3 * (κ 1 0) + 2 * m2 * (κ 1 1) + 2 * m3 * (κ 1 1)) * hz3)
          have P151 := s18Fc0100f0 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD149 hA150
          have T152 : (l2 * (κ 0 0) * (κ' 1 0) + l3 * (κ 0 0) * (κ' 1 0) - l2 * (κ 1 1) * (κ' 1 0) + l2 * (κ 0 0) * (κ' 1 1) + l3 * (κ 0 0) * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P151.2.1 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fc0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show 1 * (l2 * (κ 0 0) * (κ' 1 0) + l3 * (κ 0 0) * (κ' 1 0) - l2 * (κ 1 1) * (κ' 1 0) + l2 * (κ 0 0) * (κ' 1 1) + l3 * (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 1 0)) * hz3)).resolve_left (one_ne_zero)
          have T153 : (l2 * (κ 0 1) * (κ' 0 0) + l3 * (κ 0 1) * (κ' 0 0) - l3 * (κ 1 1) * (κ' 0 0) + l2 * (κ 0 1) * (κ' 0 1) + l3 * (κ 0 1) * (κ' 0 1) + l2 * (κ 0 1) * (κ' 1 0) + l3 * (κ 0 1) * (κ' 1 0) - l3 * (κ 1 1) * (κ' 1 0) + l2 * (κ 0 1) * (κ' 1 1) + l3 * (κ 0 1) * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P151.2.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show 1 * (l2 * (κ 0 1) * (κ' 0 0) + l3 * (κ 0 1) * (κ' 0 0) - l3 * (κ 1 1) * (κ' 0 0) + l2 * (κ 0 1) * (κ' 0 1) + l3 * (κ 0 1) * (κ' 0 1) + l2 * (κ 0 1) * (κ' 1 0) + l3 * (κ 0 1) * (κ' 1 0) - l3 * (κ 1 1) * (κ' 1 0) + l2 * (κ 0 1) * (κ' 1 1) + l3 * (κ 0 1) * (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz3)).resolve_left (one_ne_zero)
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ 0 0)) ^ 2 * (l2 + l3) ^ 2 * κ' 0 0 = 0 by linear_combination (1) * (l2 ^ 3 * (κ 0 0) ^ 2 * (κ 0 1) + 2 * l2 ^ 2 * l3 * (κ 0 0) ^ 2 * (κ 0 1) + l2 * l3 ^ 2 * (κ 0 0) ^ 2 * (κ 0 1)) * T147)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)))
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ 0 0)) ^ 2 * (l2 + l3) ^ 2 * κ' 0 1 = 0 by linear_combination (1) * (-l2 ^ 3 * (κ 0 0) ^ 2 * (κ 0 1) - 2 * l2 ^ 2 * l3 * (κ 0 0) ^ 2 * (κ 0 1) - l2 * l3 ^ 2 * (κ 0 0) ^ 2 * (κ 0 1) + l2 ^ 2 * l3 * (κ 0 0) ^ 2 * (κ 1 1) - l3 ^ 3 * (κ 0 0) ^ 2 * (κ 1 1) + l2 ^ 2 * l3 * (κ 0 0) * (κ 0 1) * (κ 1 1) + l2 * l3 ^ 2 * (κ 0 0) * (κ 0 1) * (κ 1 1) - l2 ^ 2 * l3 * (κ 0 0) * (κ 1 1) ^ 2 - l2 * l3 ^ 2 * (κ 0 0) * (κ 1 1) ^ 2 + l2 ^ 3 * (κ 0 1) * (κ 1 1) ^ 2 + l2 ^ 2 * l3 * (κ 0 1) * (κ 1 1) ^ 2) * T147 + (1) * (l2 * l3 * (κ 0 0) * (κ 1 1) + l3 ^ 2 * (κ 0 0) * (κ 1 1) - l2 ^ 2 * (κ 0 1) * (κ 1 1) - l2 * l3 * (κ 0 1) * (κ 1 1)) * T148 + (1) * (-l2 ^ 2 * (κ 0 0) * (κ 0 1) - l2 * l3 * (κ 0 0) * (κ 0 1)) * T152 + (1) * (l2 ^ 2 * (κ 0 0) ^ 2 + l2 * l3 * (κ 0 0) ^ 2) * T153)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)))
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ 0 0)) ^ 2 * (l2 + l3) ^ 2 * κ' 1 0 = 0 by linear_combination (1) * (-l2 ^ 2 * l3 * (κ 0 0) ^ 2 * (κ 0 1) - 2 * l2 * l3 ^ 2 * (κ 0 0) ^ 2 * (κ 0 1) - l3 ^ 3 * (κ 0 0) ^ 2 * (κ 0 1) - l2 ^ 3 * (κ 0 0) * (κ 0 1) * (κ 1 1) - 2 * l2 ^ 2 * l3 * (κ 0 0) * (κ 0 1) * (κ 1 1) - l2 * l3 ^ 2 * (κ 0 0) * (κ 0 1) * (κ 1 1)) * T147 + (1) * (l2 ^ 2 * (κ 0 0) * (κ 0 1) + 2 * l2 * l3 * (κ 0 0) * (κ 0 1) + l3 ^ 2 * (κ 0 0) * (κ 0 1)) * T148)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)))
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ 0 0)) ^ 2 * (l2 + l3) ^ 2 * κ' 1 1 = 0 by linear_combination (1) * (l2 ^ 2 * l3 * (κ 0 0) ^ 2 * (κ 0 1) + 2 * l2 * l3 ^ 2 * (κ 0 0) ^ 2 * (κ 0 1) + l3 ^ 3 * (κ 0 0) ^ 2 * (κ 0 1) + l2 ^ 3 * (κ 0 0) * (κ 0 1) * (κ 1 1) + l2 ^ 2 * l3 * (κ 0 0) * (κ 0 1) * (κ 1 1) - l2 ^ 3 * (κ 0 1) * (κ 1 1) ^ 2 - l2 ^ 2 * l3 * (κ 0 1) * (κ 1 1) ^ 2) * T147 + (1) * (-l2 ^ 2 * (κ 0 0) * (κ 0 1) - 2 * l2 * l3 * (κ 0 0) * (κ 0 1) - l3 ^ 2 * (κ 0 0) * (κ 0 1) + l2 ^ 2 * (κ 0 1) * (κ 1 1) + l2 * l3 * (κ 0 1) * (κ 1 1)) * T148 + (1) * (l2 ^ 2 * (κ 0 0) * (κ 0 1) + l2 * l3 * (κ 0 0) * (κ 0 1)) * T152)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)))
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz15 : ((κ 0 0) + (κ 1 0)) = 0
        · by_cases hz19 : ((κ 0 1) + (κ 1 1)) = 0
          · by_cases hz20 : ((κ 1 0) + (κ 1 1)) = 0
            · have hD154 : ∀ ℓ, s18Fc0010f2D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
                (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
                (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
                (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
              have hA155 : s18Fc0010f2A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h + (1) * hz15 + (-1) * hz20) : ((κ 1 1)) ≠ 0))) (by
                have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
                simp (config := {decide := true}) only [s18Fc0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                linear_combination (-1) * E - (-1) * (-l3 * m2 * (κ 1 1)) * hz15)
              have P156 := s18Fc0010f2 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD154 hA155
              have T157 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
                have E := s18coeff_eq_zero P156 (s18exp 2 1 0)
                simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0)) * hz15)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h + (1) * hz15 + (-1) * hz20) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have T158 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P156 (s18exp 1 2 0)
                simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz15)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h + (1) * hz15 + (-1) * hz20) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have hD159 : ∀ ℓ, s18Fc0100f2D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
                (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
                (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
                (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
              have hA160 : s18Fc0100f2A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h + (1) * hz15 + (-1) * hz20) : ((κ 1 1)) ≠ 0))) (by
                have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
                simp (config := {decide := true}) only [s18Fc0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                linear_combination (-1) * E - (-1) * (-m3 * (κ 1 0)) * hz19 - (-1) * (m3 * (κ 1 1)) * hz20)
              have P161 := s18Fc0100f2 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD159 hA160
              have T162 : ((κ' 0 0)) = 0 := by
                have E := s18coeff_eq_zero P161 (s18exp 2 0 1)
                simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 0 1)) * hz20)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h + (1) * hz15 + (-1) * hz20) : ((κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
              have T163 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
                have E := s18coeff_eq_zero P161 (s18exp 1 1 1)
                simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1)) * hz20)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h + (1) * hz15 + (-1) * hz20) : ((κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
              have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T162)).resolve_left (one_ne_zero)
              have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T157 + (-1) * (1) * T162)).resolve_left (one_ne_zero)
              have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T162 + (-1) * (-1) * T163)).resolve_left (one_ne_zero)
              have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T157 + (-1) * (-1) * T158 + (-1) * (-1) * T162 + (-1) * (1) * T163)).resolve_left (one_ne_zero)
              left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
            · have hD164 : ∀ ℓ, s18Fc0010f2D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
                (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
                (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
                (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
              have hA165 : s18Fc0010f2A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (-1) * h + (1) * hz19) : ((κ 1 1)) ≠ 0))) (by
                have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
                simp (config := {decide := true}) only [s18Fc0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                linear_combination (-1) * E - (-1) * (-l3 * m2 * (κ 1 1)) * hz15)
              have P166 := s18Fc0010f2 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD164 hA165
              have T167 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
                have E := s18coeff_eq_zero P166 (s18exp 2 1 0)
                simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0)) * hz15)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (-1) * h + (1) * hz19) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have T168 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P166 (s18exp 1 2 0)
                simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz15)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (-1) * h + (1) * hz19) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have hD169 : ∀ ℓ, s18Fc0100f0D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
                (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              have hA170 : s18Fc0100f0A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz20 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0))) (by
                have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
                simp (config := {decide := true}) only [s18Fc0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                linear_combination (1) * E)
              have P171 := s18Fc0100f0 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD169 hA170
              have T172 : (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P171.2.1 (s18exp 1 0 2)
                simp (config := {decide := true}) only [s18Fc0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 0) + (κ 1 1)) * (l2 + l3) * (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l3 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1) - l3 * (κ' 1 1)) * hz15 - (1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l3 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1) - l3 * (κ' 1 1)) * hz19)).resolve_left (mul_ne_zero (fun h ↦ hz20 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
              have T173 : (2 * l2 * (κ 1 0) * (κ' 1 0) + l3 * (κ 1 0) * (κ' 1 0) + l2 * (κ 1 1) * (κ' 1 0) + l2 * (κ 1 0) * (κ' 1 1) + l3 * (κ 1 0) * (κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P171.2.1 (s18exp 3 0 0)
                simp (config := {decide := true}) only [s18Fc0100f0K2, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show 1 * (2 * l2 * (κ 1 0) * (κ' 1 0) + l3 * (κ 1 0) * (κ' 1 0) + l2 * (κ 1 1) * (κ' 1 0) + l2 * (κ 1 0) * (κ' 1 1) + l3 * (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1) - l3 * (κ' 1 1)) * hz15)).resolve_left (one_ne_zero)
              have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0) + (κ 1 1)) * (l2) * κ' 0 0 = 0 by linear_combination (-1) * (l2 * (κ 1 0) + l3 * (κ 1 0)) * T167 + (-1) * (-l3 * (κ 1 0) + l2 * (κ 1 1)) * T168 + (-1) * (-l2 * (κ 1 0) - l2 * (κ 1 1)) * T172 + (-1) * (1) * T173)).resolve_left (mul_ne_zero (fun h ↦ hz20 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0) + (κ 1 1)) * (l2) * κ' 0 1 = 0 by linear_combination (-1) * (-2 * l2 * (κ 1 0) - l3 * (κ 1 0) - l2 * (κ 1 1)) * T167 + (-1) * (l3 * (κ 1 0) - l2 * (κ 1 1)) * T168 + (-1) * (l2 * (κ 1 0) + l2 * (κ 1 1)) * T172 + (-1) * (-1) * T173)).resolve_left (mul_ne_zero (fun h ↦ hz20 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0) + (κ 1 1)) * (l2) * κ' 1 0 = 0 by linear_combination (-1) * (-l2 * (κ 1 0) - l3 * (κ 1 0)) * T167 + (-1) * (l2 * (κ 1 0) + l3 * (κ 1 0)) * T168 + (-1) * (-1) * T173)).resolve_left (mul_ne_zero (fun h ↦ hz20 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0) + (κ 1 1)) * (l2) * κ' 1 1 = 0 by linear_combination (-1) * (2 * l2 * (κ 1 0) + l3 * (κ 1 0) + l2 * (κ 1 1)) * T167 + (-1) * (-2 * l2 * (κ 1 0) - l3 * (κ 1 0) - l2 * (κ 1 1)) * T168 + (-1) * (1) * T173)).resolve_left (mul_ne_zero (fun h ↦ hz20 (by linear_combination (1) * h) : ((κ 1 0) + (κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
          · have hD174 : ∀ ℓ, s18Fc0001f0D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA175 : s18Fc0001f0A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz19 (by linear_combination (1) * h) : ((κ 0 1) + (κ 1 1)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
              simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz15)
            have P176 := s18Fc0001f0 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD174 hA175
            have T177 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P176.1 (s18exp 0 2 1)
              simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 1) + (κ 1 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz15)).resolve_left (mul_ne_zero (fun h ↦ hz19 (by linear_combination (1) * h) : ((κ 0 1) + (κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
            have T178 : ((κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P176.1 (s18exp 1 1 1)
              simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 1) + (κ 1 1)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz15)).resolve_left (mul_ne_zero (fun h ↦ hz19 (by linear_combination (1) * h) : ((κ 0 1) + (κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
            have T179 : ((κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P176.1 (s18exp 2 1 0)
              simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 1) + (κ 1 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz15)).resolve_left (mul_ne_zero (fun h ↦ hz19 (by linear_combination (1) * h) : ((κ 0 1) + (κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
            have T180 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P176.2.2 (s18exp 1 1 2)
              simp (config := {decide := true}) only [s18Fc0001f0K3, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 1) + (κ 1 1)) * (l2) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * l3 * (κ' 0 0) + l3 ^ 2 * (κ' 0 0) + l2 * l3 * (κ' 0 1) + l3 ^ 2 * (κ' 0 1) + l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) + l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz15)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz19 (by linear_combination (1) * h) : ((κ 0 1) + (κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T177 + (1) * (-1) * T178)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T177 + (1) * (-1) * T179 + (1) * (1) * T180)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T178)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T179)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD181 : ∀ ℓ, s18Fc0011f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA182 : s18Fc0011f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P183 := s18Fc0011f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD181 hA182
          have T184 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P183 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
          have hD185 : ∀ ℓ, s18Fc0110f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA186 : s18Fc0110f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P187 := s18Fc0110f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD185 hA186
          have T188 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P187 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 1 0)) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz15 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
          have hD189 : ∀ ℓ, s18Fc0100f3D ![0, 0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA190 : s18Fc0100f3A ![0, 0, l2, l3] ![0, 0, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0100f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P191 := s18Fc0100f3 (l := ![0, 0, l2, l3]) (μ := ![0, 0, m2, m3]) hF hD189 hA190
          have T192 : (l2 * (κ 1 1) * (κ' 1 0) + l3 * (κ 1 0) * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P191 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show 1 * (l2 * (κ 1 1) * (κ' 1 0) + l3 * (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (one_ne_zero)
          have T193 : (l2 * (κ 0 1) * (κ' 0 0) + l3 * (κ 1 0) * (κ' 0 0) + l2 * (κ 0 0) * (κ' 1 0) + l2 * (κ 1 0) * (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P187 (s18exp 2 2 0)
            simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l2) * (l2 * (κ 0 1) * (κ' 0 0) + l3 * (κ 1 0) * (κ' 0 0) + l2 * (κ 0 0) * (κ' 1 0) + l2 * (κ 1 0) * (κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * ((κ 0 0) + (κ 1 0)) * (l3) * (l2) * κ' 0 0 = 0 by linear_combination (1) * (l2 * l3 * (κ 0 0) * (κ 1 0) + l2 * l3 * (κ 1 0) ^ 2) * T188)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz15 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * ((κ 0 0) + (κ 1 0)) * (l3) * (l2) * κ' 0 1 = 0 by linear_combination (1) * (l2 * l3 * (κ 0 0) * (κ 1 0) + l2 * l3 * (κ 1 0) ^ 2) * T184 + (1) * (-l2 * l3 * (κ 0 0) * (κ 1 0) - l2 * l3 * (κ 1 0) ^ 2) * T188)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz15 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * ((κ 0 0) + (κ 1 0)) * (l3) * (l2) * κ' 1 0 = 0 by linear_combination (1) * (-l2 * l3 * (κ 0 1) * (κ 1 0) - l3 ^ 2 * (κ 1 0) ^ 2) * T188 + (1) * (l3 * (κ 1 0)) * T193)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz15 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * ((κ 0 0) + (κ 1 0)) * (l3) * (l2) * κ' 1 1 = 0 by linear_combination (1) * (l2 ^ 2 * (κ 0 1) * (κ 1 1) + l2 * l3 * (κ 1 0) * (κ 1 1)) * T188 + (1) * (l2 * (κ 0 0) + l2 * (κ 1 0)) * T192 + (1) * (-l2 * (κ 1 1)) * T193)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz15 (by linear_combination (1) * h) : ((κ 0 0) + (κ 1 0)) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

end

end IntegrableSystems.CubeType.O2ConjS1
