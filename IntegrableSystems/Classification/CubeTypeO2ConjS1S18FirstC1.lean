module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstCPts

/-!
# S1.8 first pair: lower zero patterns 1 (constant exit), generated

Generated case analyses on `κ` (lane-L17 scripts): for each lower zero pattern, `κ′ = 0` or the lower
rule is of type (L) (stated as polynomial conditions on `κ`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-- Pattern `(1, N)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPat1N {l1 l2 l3 m0 m1 m2 m3 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0) (hl23 : l2 + l3 ≠ 0) (hm2 : m2 ≠ 0) (hm3 : m3 ≠ 0) (hm23 : m2 + m3 ≠ 0)
    (hF : s18FRel ![0, l1, l2, l3] ![m0, m1, m2, m3] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz4 : ((κ 0 1)) = 0
    · by_cases hz7 : ((κ 1 0)) = 0
      · by_cases hz8 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz4), (by linear_combination (1) * hz7), (by linear_combination (1) * hz8)⟩
        · have hD9 : ∀ ℓ, s18Fc0001f0D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA10 : s18Fc0001f0A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz4 - (-1) * (-m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz7)
          have P11 := s18Fc0001f0 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD9 hA10
          have T12 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P11.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz4 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T13 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P11.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz4 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T14 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P11.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 1 1)) * hz4 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T15 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P11.1 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1 - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz4 - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T12 + (1) * (-1) * T13)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T12 + (1) * (-1) * T14 + (1) * (1) * T15)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T13)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T14)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD16 : ∀ ℓ, s18Fc0001f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA17 : s18Fc0001f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 0 0) - l1 * m3 * (κ 0 0) - 2 * l1 * m2 * (κ 1 0) - 2 * l1 * m3 * (κ 1 0)) * hz1)
        have P18 := s18Fc0001f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD16 hA17
        have T19 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T20 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T21 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T22 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T19)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T21)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T20)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T20 + (-1) * (-1) * T22)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz5 : ((κ 1 0)) = 0
      · by_cases hz6 : ((κ 1 1)) = 0
        · have hD23 : ∀ ℓ, s18Fc0001f0D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA24 : s18Fc0001f0A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz5 - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz6)
          have P25 := s18Fc0001f0 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD23 hA24
          have T26 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P25.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz5 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T27 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P25.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz5 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have T28 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P25.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz1 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz5 - (-1) * (-l2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T29 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P25.1 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1 - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz5 - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T26 + (1) * (-1) * T27)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T26 + (1) * (-1) * T28 + (1) * (1) * T29)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T27)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T28)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD30 : ∀ ℓ, s18Fc0010f2D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA31 : s18Fc0010f2A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l3 * m2 * (κ 1 1)) * hz1 - (-1) * (-l3 * m2 * (κ 1 1)) * hz5)
          have P32 := s18Fc0010f2 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD30 hA31
          have T33 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P32 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0)) * hz1 - (1) * (l3 * (κ' 0 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T34 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P32 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz1 - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hD35 : ∀ ℓ, s18Fc0100f0D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA36 : s18Fc0100f0A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m2 * (κ 1 0) + m3 * (κ 1 0) + 2 * m2 * (κ 1 1) + 2 * m3 * (κ 1 1)) * hz5)
          have P37 := s18Fc0100f0 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD35 hA36
          have T38 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P37.1 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fc0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * (l1) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l1 * l2 * (κ' 1 0) - l1 * l3 * (κ' 1 0) - l1 * l2 * (κ' 1 1) - l1 * l3 * (κ' 1 1)) * hz1 - (1) * (l1 * l2 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T39 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P37.2.2 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0100f0K3, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 0 1) + l3 * (κ' 0 1) + l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1) + l3 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (-1) * T38 + (1) * (1) * T39)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T33 + (1) * (1) * T38 + (1) * (-1) * T39)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T38)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T33 + (1) * (1) * T34 + (1) * (-1) * T38)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD40 : ∀ ℓ, s18Fc0001f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA41 : s18Fc0001f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 0 0) - l1 * m3 * (κ 0 0) - 2 * l1 * m2 * (κ 1 0) - 2 * l1 * m3 * (κ 1 0)) * hz1)
        have P42 := s18Fc0001f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD40 hA41
        have T43 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T44 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T45 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T46 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T43)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T45)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T44)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T44 + (-1) * (-1) * T46)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · have hD47 : ∀ ℓ, s18Fc0011f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      have hA48 : s18Fc0011f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
        simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P49 := s18Fc0011f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD47 hA48
      have T50 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P49 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
      have T51 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P49 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
      have hD52 : ∀ ℓ, s18Fc0111f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      have hA53 : s18Fc0111f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P54 := s18Fc0111f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD52 hA53
      have T55 : ((κ' 0 0)) = 0 := by
        have E := s18coeff_eq_zero P54 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 ^ 2 * (κ' 0 0)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
      have T56 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P54 (s18exp 1 3 0)
        simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 ^ 2 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T55)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T50 + (-1) * (1) * T55)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T56)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T51 + (-1) * (1) * T56)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD57 : ∀ ℓ, s18Fc0001f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA58 : s18Fc0001f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-2 * l1 * m2 * (κ 0 0) - 2 * l1 * m3 * (κ 0 0) - l1 * m2 * (κ 1 0) - l1 * m3 * (κ 1 0)) * hz3)
        have P59 := s18Fc0001f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD57 hA58
        have T60 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P59 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T61 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P59 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T62 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P59 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T63 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P59 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T60)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T62)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T61)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T61 + (-1) * (-1) * T63)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD64 : ∀ ℓ, s18Fc0011f2D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA65 : s18Fc0011f2A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fc0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P66 := s18Fc0011f2 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD64 hA65
        have T67 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P66 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T68 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P66 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD69 : ∀ ℓ, s18Fc0101f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA70 : s18Fc0101f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P71 := s18Fc0101f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD69 hA70
        have T72 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P71 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T73 : ((κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P71 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T67 + (-1) * (1) * T72)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T72)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T67 + (-1) * (-1) * T68 + (-1) * (1) * T73)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T73)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

/-- Pattern `(1, 4)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPat14 {l1 l3 m0 m1 m3 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl1 : l1 ≠ 0) (hl3 : l3 ≠ 0) (hm3 : m3 ≠ 0)
    (hF : s18FRel ![0, l1, 0, l3] ![m0, m1, 0, m3] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 1)) = 0
  · by_cases hz6 : ((κ 0 0)) = 0
    · by_cases hz9 : ((κ 1 0)) = 0
      · by_cases hz11 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz6), (by linear_combination (1) * hz1), (by linear_combination (1) * hz9), (by linear_combination (1) * hz11)⟩
        · have hD12 : ∀ ℓ, s18Fc0010f0D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA13 : s18Fc0010f0A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz1 - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz6 - (1) * (m3 * (κ 1 0) + 2 * m3 * (κ 1 1)) * hz9)
          have P14 := s18Fc0010f0 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD12 hA13
          have T15 : (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P14.1 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz1 - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz6 - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T16 : (2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P14.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 1 0)) * hz1 - (-1) * (-l3 * (κ' 1 0)) * hz6 - (-1) * (l3 * (κ' 0 0) + l3 * (κ' 0 1) + l3 * (κ' 1 1)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T17 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P14.1 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T18 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P14.1 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 1 0)) * hz1 - (-1) * (-l1 * (κ' 1 0)) * hz6 - (-1) * (-2 * l1 * (κ' 1 0) - l1 * (κ' 1 1)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T15 + (1) * (-1) * T17 + (1) * (-1) * T18)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T15 + (1) * (-1) * T16 + (1) * (2) * T17 + (1) * (2) * T18)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T18)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T16 + (1) * (-2) * T18)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz10 : ((κ 1 1)) = 0
        · have hD19 : ∀ ℓ, s18Fc0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA20 : s18Fc0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l1 * m3 * (κ 0 0) - 2 * l1 * m3 * (κ 1 0)) * hz6)
          have P21 := s18Fc0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD19 hA20
          have T22 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P21 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T23 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P21 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD24 : ∀ ℓ, s18Fc0010f0D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA25 : s18Fc0010f0A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz1 - (1) * (m3 * (κ 1 0) + m3 * (κ 1 1)) * hz6 - (1) * (2 * m3 * (κ 1 0) + m3 * (κ 1 1)) * hz10)
          have P26 := s18Fc0010f0 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD24 hA25
          have T27 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P26.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 * (κ' 1 0)) * hz1 - (1) * (-l3 * (κ' 1 0)) * hz6 - (1) * (-2 * l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz10)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T28 : (2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P26.1 (s18exp 2 0 1)
            simp (config := {decide := true}) only [s18Fc0010f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * (2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 1 0)) * hz1 - (1) * (l3 * (κ' 1 0)) * hz6 - (1) * (2 * l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz10)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (1) * T22 + (-1) * (2) * T23 + (-1) * (-1) * T27 + (-1) * (-1) * T28)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T22)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T23 + (-1) * (-1) * T28)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-2) * T23 + (-1) * (1) * T28)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD29 : ∀ ℓ, s18Fc0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA30 : s18Fc0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l1 * m3 * (κ 0 0) - 2 * l1 * m3 * (κ 1 0)) * hz6)
          have P31 := s18Fc0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD29 hA30
          have T32 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P31 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T33 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P31 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD34 : ∀ ℓ, s18Fc0010f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA35 : s18Fc0010f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l1 * m3 * (κ 1 1)) * hz6)
          have P36 := s18Fc0010f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD34 hA35
          have T37 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P36 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T38 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P36 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T37)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T32)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T37 + (-1) * (-1) * T38)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T33 + (-1) * (-1) * T37 + (-1) * (1) * T38)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz7 : ((κ 1 0)) = 0
      · by_cases hz8 : ((κ 1 1)) = 0
        · have hD39 : ∀ ℓ, s18Fc0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA40 : s18Fc0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * l1 * m3 * (κ 0 0) - l1 * m3 * (κ 1 0)) * hz7)
          have P41 := s18Fc0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD39 hA40
          have T42 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P41 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T43 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P41 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD44 : ∀ ℓ, s18Fc0011f0D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA45 : s18Fc0011f0A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0011f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (2 * l1 * m3 * (κ 0 0) + l1 * m3 * (κ 0 1) + l1 * m3 * (κ 1 0) + l1 * m3 * (κ 1 1)) * hz1 - (1) * (l1 * m3 * (κ 0 0)) * hz7 - (1) * (l1 * m3 * (κ 0 0)) * hz8)
          have P46 := s18Fc0011f0 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD44 hA45
          have T47 : ((κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + 2 * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P46.1 (s18exp 2 2 0)
            simp (config := {decide := true}) only [s18Fc0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + 2 * (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz7 - (1) * (l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T48 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P46.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l1 * l3 * (κ' 1 1)) * hz1 - (1) * (l1 * l3 * (κ' 1 0)) * hz7 - (1) * (l1 * l3 * (κ' 1 0)) * hz8)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (1) * T42 + (-1) * (2) * T43 + (-1) * (-1) * T47)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T42)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-2) * T43 + (-1) * (1) * T47 + (-1) * (-1) * T48)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T43 + (-1) * (-1) * T47 + (-1) * (1) * T48)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD49 : ∀ ℓ, s18Fc0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA50 : s18Fc0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * l1 * m3 * (κ 0 0) - l1 * m3 * (κ 1 0)) * hz7)
          have P51 := s18Fc0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD49 hA50
          have T52 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P51 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T53 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P51 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD54 : ∀ ℓ, s18Fc0010f1D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA55 : s18Fc0010f1A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0010f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m3 * (κ 1 0) - m3 * (κ 1 1)) * hz1 - (-1) * (-m3 * (κ 1 1)) * hz7)
          have P56 := s18Fc0010f1 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD54 hA55
          have T57 : (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P56 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T58 : ((κ' 0 0) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P56 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + 2 * (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 1 0)) * hz1 - (-1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (1) * T52 + (-1) * (-1) * T57 + (-1) * (1) * T58)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T52)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T52 + (-1) * (1) * T53 + (-1) * (1) * T57 + (-1) * (-2) * T58)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T52 + (-1) * (-2) * T53 + (-1) * (-1) * T57 + (-1) * (2) * T58)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD59 : ∀ ℓ, s18Fc0110f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA60 : s18Fc0110f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P61 := s18Fc0110f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD59 hA60
        have T62 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P61 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T63 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P61 (s18exp 0 3 0)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T64 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P61 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T65 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P61 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l1 ^ 2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T64)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T62)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T65)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T63 + (-1) * (1) * T65)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 0)) = 0
    · by_cases hz4 : ((κ 1 0)) = 0
      · by_cases hz5 : ((κ 1 1)) = 0
        · have hD66 : ∀ ℓ, s18Fc0011f0D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA67 : s18Fc0011f0A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0011f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (l1 * m3 * (κ 0 0) + 2 * l1 * m3 * (κ 0 1) + l1 * m3 * (κ 1 0) + l1 * m3 * (κ 1 1)) * hz2 - (1) * (l1 * m3 * (κ 0 1)) * hz4 - (1) * (l1 * m3 * (κ 0 1)) * hz5)
          have P68 := s18Fc0011f0 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD66 hA67
          have T69 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P68.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * (l1) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz2 - (1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz4 - (1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T70 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P68.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * (l1) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l1 * l3 * (κ' 0 0) + l1 * l3 * (κ' 0 1) + l1 * l3 * (κ' 1 0)) * hz2 - (-1) * (l1 * l3 * (κ' 1 0)) * hz4 - (-1) * (l1 * l3 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T71 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P68.1 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
          have T72 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P68.1 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l1 ^ 2 * (κ' 0 0) + l1 ^ 2 * (κ' 0 1) + l1 ^ 2 * (κ' 1 0) + l1 ^ 2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T69 + (1) * (1) * T70 + (1) * (-1) * T72)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T69 + (1) * (-1) * T70 + (1) * (1) * T71)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (-1) * T70 + (1) * (1) * T72)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T70)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD73 : ∀ ℓ, s18Fc0100f0D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA74 : s18Fc0100f0A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + 2 * m3 * (κ 1 1)) * hz4)
          have P75 := s18Fc0100f0 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD73 hA74
          have T76 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P75.1 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
          have T77 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P75.1 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l1 ^ 2 * (κ' 0 0) - l1 ^ 2 * (κ' 0 1) - l1 ^ 2 * (κ' 1 0) - l1 ^ 2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
          have hD78 : ∀ ℓ, s18Fc0100f1D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA79 : s18Fc0100f1A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fc0100f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (l1 * m3 * (κ 1 1)) * hz2)
          have P80 := s18Fc0100f1 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD78 hA79
          have T81 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P80 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T82 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P80 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fc0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T76 + (1) * (-1) * T81 + (1) * (-1) * T82)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T77 + (1) * (1) * T81 + (1) * (1) * T82)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T82)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T77 + (1) * (-1) * T82)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD83 : ∀ ℓ, s18Fc0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA84 : s18Fc0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m3 * (κ 0 0) - 2 * l1 * m3 * (κ 1 0)) * hz2)
        have P85 := s18Fc0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD83 hA84
        have T86 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P85 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T87 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P85 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hD88 : ∀ ℓ, s18Fc0100f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA89 : s18Fc0100f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P90 := s18Fc0100f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD88 hA89
        have T91 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P90 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have T92 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P90 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T91)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T86)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T91 + (-1) * (-1) * T92)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T87 + (-1) * (-1) * T91 + (-1) * (1) * T92)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD93 : ∀ ℓ, s18Fc0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA94 : s18Fc0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-2 * l1 * m3 * (κ 0 0) - l1 * m3 * (κ 1 0)) * hz3)
        have P95 := s18Fc0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD93 hA94
        have T96 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P95 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T97 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P95 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hD98 : ∀ ℓ, s18Fc0111f1D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA99 : s18Fc0111f1A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P100 := s18Fc0111f1 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD98 hA99
        have T101 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P100 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fc0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
        have T102 : ((κ' 0 0) + (κ' 0 1) - (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P95 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 0) + (κ' 0 1) - (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) - l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (1) * T96 + (-1) * (1) * T97 + (-1) * (-1) * T101)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T96)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-2) * T97 + (-1) * (1) * T101 + (-1) * (-1) * T102)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T97 + (-1) * (-1) * T101 + (-1) * (1) * T102)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD103 : ∀ ℓ, s18Fc0100f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA104 : s18Fc0100f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P105 := s18Fc0100f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD103 hA104
        have T106 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P105 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have T107 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P105 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have T108 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P105 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hD109 : ∀ ℓ, s18Fc0101f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fc0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA110 : s18Fc0101f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0101f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P111 := s18Fc0101f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD109 hA110
        have T112 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P111 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T106)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T106 + (-1) * (-1) * T108)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T106 + (-1) * (-1) * T107)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T106 + (-1) * (1) * T108 + (-1) * (-1) * T112)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

/-- Pattern `(1, 5)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPat15 {l1 l2 m0 m1 m2 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0)
    (hF : s18FRel ![0, l1, l2, 0] ![m0, m1, m2, 0] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz4 : ((κ 0 1)) = 0
    · by_cases hz7 : ((κ 1 0)) = 0
      · by_cases hz8 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz4), (by linear_combination (1) * hz7), (by linear_combination (1) * hz8)⟩
        · have hD9 : ∀ ℓ, s18Fc0001f0D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA10 : s18Fc0001f0A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz4 - (-1) * (-m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz7)
          have P11 := s18Fc0001f0 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD9 hA10
          have T12 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P11.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T13 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P11.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz4 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T14 : ((κ' 0 1) + (κ' 1 0) + 2 * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P11.1 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 1) + (κ' 1 0) + 2 * (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 1) + l2 * (κ' 1 0) + 2 * l2 * (κ' 1 1)) * hz4 - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T15 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P11.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz4 - (-1) * (-l2 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T13 + (1) * (-1) * T15)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (2) * T12 + (1) * (-2) * T13 + (1) * (-1) * T14 + (1) * (1) * T15)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T15)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T12 + (1) * (1) * T13 + (1) * (1) * T14 + (1) * (-1) * T15)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD16 : ∀ ℓ, s18Fc0001f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA17 : s18Fc0001f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 0 0) - 2 * l1 * m2 * (κ 1 0)) * hz1)
        have P18 := s18Fc0001f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD16 hA17
        have T19 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T20 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T21 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T22 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T19)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T21)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T20)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T20 + (-1) * (-1) * T22)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz5 : ((κ 1 0)) = 0
      · by_cases hz6 : ((κ 1 1)) = 0
        · have hD23 : ∀ ℓ, s18Fc0001f0D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA24 : s18Fc0001f0A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz1 - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz5 - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz6)
          have P25 := s18Fc0001f0 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD23 hA24
          have T26 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P25.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T27 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P25.1 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz1 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz5 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T28 : ((κ' 0 1) + (κ' 1 0) + 2 * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P25.1 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 0 1) + (κ' 1 0) + 2 * (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz1 - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz5 - (1) * (l2 * (κ' 0 1) + l2 * (κ' 1 0) + 2 * l2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T29 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P25.1 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz5 - (-1) * (-l2 * (κ' 1 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T27 + (1) * (-1) * T29)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (2) * T26 + (1) * (-2) * T27 + (1) * (-1) * T28 + (1) * (1) * T29)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T29)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T26 + (1) * (1) * T27 + (1) * (1) * T28 + (1) * (-1) * T29)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD30 : ∀ ℓ, s18Fc0010f2D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA31 : s18Fc0010f2A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P32 := s18Fc0010f2 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD30 hA31
          have T33 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P32 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T34 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P32 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hD35 : ∀ ℓ, s18Fc0100f0D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA36 : s18Fc0100f0A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m2 * (κ 1 0) + 2 * m2 * (κ 1 1)) * hz5)
          have P37 := s18Fc0100f0 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD35 hA36
          have T38 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P37.1 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fc0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * (l1) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l1 * l2 * (κ' 1 0) - l1 * l2 * (κ' 1 1)) * hz1 - (1) * (l1 * l2 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T39 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P37.2.2 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0100f0K3, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (-1) * T38 + (1) * (1) * T39)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T33 + (1) * (1) * T38 + (1) * (-1) * T39)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T38)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T33 + (1) * (1) * T34 + (1) * (-1) * T38)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD40 : ∀ ℓ, s18Fc0001f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA41 : s18Fc0001f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 0 0) - 2 * l1 * m2 * (κ 1 0)) * hz1)
        have P42 := s18Fc0001f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD40 hA41
        have T43 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T44 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T45 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T46 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T43)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T45)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T44)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T44 + (-1) * (-1) * T46)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD47 : ∀ ℓ, s18Fc0001f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA48 : s18Fc0001f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-2 * l1 * m2 * (κ 0 0) - l1 * m2 * (κ 1 0)) * hz3)
        have P49 := s18Fc0001f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD47 hA48
        have T50 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P49 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T51 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P49 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T52 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P49 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T53 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P49 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T50)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T52)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T51)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T51 + (-1) * (-1) * T53)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD54 : ∀ ℓ, s18Fc0011f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA55 : s18Fc0011f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P56 := s18Fc0011f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD54 hA55
        have T57 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P56 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T58 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P56 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD59 : ∀ ℓ, s18Fc0110f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA60 : s18Fc0110f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P61 := s18Fc0110f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD59 hA60
        have T62 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P61 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T63 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P61 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l1 ^ 2 * (κ' 0 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T62)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T57 + (-1) * (1) * T62)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T63)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T58 + (-1) * (1) * T63)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD64 : ∀ ℓ, s18Fc0011f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      have hA65 : s18Fc0011f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
        simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P66 := s18Fc0011f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD64 hA65
      have T67 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P66 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
      have T68 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P66 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
      have hD69 : ∀ ℓ, s18Fc0111f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      have hA70 : s18Fc0111f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fc0111f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P71 := s18Fc0111f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD69 hA70
      have T72 : ((κ' 0 0)) = 0 := by
        have E := s18coeff_eq_zero P71 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have T73 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P71 (s18exp 1 3 0)
        simp (config := {decide := true}) only [s18Fc0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T72)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T67 + (-1) * (1) * T72)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T73)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T68 + (-1) * (1) * T73)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

/-- Pattern `(1, 6)` (level one, level two) of the first pair (constant exit). -/
theorem s18FcPat16 {l1 l2 m0 m1 m2 : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0)
    (hF : s18FRel ![0, l1, l2, -l2] ![m0, m1, m2, -m2] 0 κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz5 : ((κ 0 1)) = 0
    · by_cases hz8 : ((κ 1 0)) = 0
      · by_cases hz9 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz5), (by linear_combination (1) * hz8), (by linear_combination (1) * hz9)⟩
        · have hD10 : ∀ ℓ, s18Fc0001f1D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA11 : s18Fc0001f1A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m2 * (κ 0 1) + m2 * (κ 1 1)) * hz1 - (1) * (m2 * (κ 0 1) + m2 * (κ 1 0) + 2 * m2 * (κ 1 1)) * hz5 - (1) * (m2 * (κ 1 1)) * hz8)
          have P12 := s18Fc0001f1 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD10 hA11
          have T13 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P12 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T14 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P12 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz1 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz5 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T15 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P12 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz5 - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T16 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P12 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz1 - (1) * (l2 * (κ' 1 1)) * hz5 - (1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T13 + (1) * (-1) * T15 + (1) * (1) * T16)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T13 + (1) * (1) * T14 + (1) * (-1) * T16)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T15 + (1) * (-1) * T16)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T16)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD17 : ∀ ℓ, s18Fc0001f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA18 : s18Fc0001f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 0 0) - 2 * l1 * m2 * (κ 1 0)) * hz1)
        have P19 := s18Fc0001f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD17 hA18
        have T20 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P19 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T21 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P19 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T22 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P19 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T23 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P19 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T20)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T22)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T21)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T21 + (-1) * (-1) * T23)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz6 : ((κ 1 0)) = 0
      · by_cases hz7 : ((κ 1 1)) = 0
        · have hD24 : ∀ ℓ, s18Fc0001f1D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA25 : s18Fc0001f1A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0001f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m2 * (κ 0 1) + m2 * (κ 1 1)) * hz1 - (1) * (m2 * (κ 0 1) + m2 * (κ 1 1)) * hz6 - (1) * (2 * m2 * (κ 0 1) + m2 * (κ 1 1)) * hz7)
          have P26 := s18Fc0001f1 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD24 hA25
          have T27 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P26 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T28 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P26 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz1 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz6 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T29 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P26 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz1 - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz6 - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T30 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P26 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz1 - (1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz6 - (1) * (l2 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T27 + (1) * (-1) * T29 + (1) * (1) * T30)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T27 + (1) * (1) * T28 + (1) * (-1) * T30)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T29 + (1) * (-1) * T30)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T30)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD31 : ∀ ℓ, s18Fc0010f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA32 : s18Fc0010f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fc0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (l2 * m2 * (κ 1 1)) * hz1 - (-1) * (l2 * m2 * (κ 1 1)) * hz6)
          have P33 := s18Fc0010f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD31 hA32
          have T34 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P33 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 0)) * hz1 - (1) * (-l2 * (κ' 0 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T35 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P33 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fc0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz1 - (-1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hD36 : ∀ ℓ, s18Fc0101f1D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA37 : s18Fc0101f1A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fc0101f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (l1 * m2 * (κ 0 1)) * hz6)
          have P38 := s18Fc0101f1 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD36 hA37
          have T39 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P38 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fc0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
          have T40 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P38 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fc0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T34 + (-1) * (1) * T39 + (-1) * (-1) * T40)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T39 + (-1) * (1) * T40)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T34 + (-1) * (-1) * T35 + (-1) * (1) * T40)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T40)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD41 : ∀ ℓ, s18Fc0001f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA42 : s18Fc0001f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 0 0) - 2 * l1 * m2 * (κ 1 0)) * hz1)
        have P43 := s18Fc0001f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD41 hA42
        have T44 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P43 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T45 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P43 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T46 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P43 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T47 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P43 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T44)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T46)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T45)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T45 + (-1) * (-1) * T47)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz4 : ((κ 1 0)) = 0
      · have hD48 : ∀ ℓ, s18Fc0001f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA49 : s18Fc0001f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-2 * l1 * m2 * (κ 0 0) - l1 * m2 * (κ 1 0)) * hz4)
        have P50 := s18Fc0001f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD48 hA49
        have T51 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P50 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T52 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P50 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T53 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P50 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T54 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P50 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T51)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T53)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T52)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T52 + (-1) * (-1) * T54)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD55 : ∀ ℓ, s18Fc0011f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA56 : s18Fc0011f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P57 := s18Fc0011f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD55 hA56
        have T58 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P57 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T59 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P57 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD60 : ∀ ℓ, s18Fc0101f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA61 : s18Fc0101f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P62 := s18Fc0101f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD60 hA61
        have T63 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P62 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T64 : ((κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P62 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T58 + (-1) * (1) * T63)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T63)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T59 + (-1) * (1) * T64)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T64)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD65 : ∀ ℓ, s18Fc0001f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA66 : s18Fc0001f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fc0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-2 * l1 * m2 * (κ 0 0) - l1 * m2 * (κ 1 0)) * hz3)
        have P67 := s18Fc0001f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD65 hA66
        have T68 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P67 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T69 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P67 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T70 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P67 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T71 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P67 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T68)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T70)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T69)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T69 + (-1) * (-1) * T71)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD72 : ∀ ℓ, s18Fc0011f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA73 : s18Fc0011f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fc0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P74 := s18Fc0011f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD72 hA73
        have T75 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P74 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T76 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P74 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fc0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD77 : ∀ ℓ, s18Fc0101f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fc0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA78 : s18Fc0101f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fc0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P79 := s18Fc0101f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD77 hA78
        have T80 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P79 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T81 : ((κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P79 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fc0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T75 + (-1) * (1) * T80)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T80)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T75 + (-1) * (-1) * T76 + (-1) * (1) * T81)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T81)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

end

end IntegrableSystems.CubeType.O2ConjS1
