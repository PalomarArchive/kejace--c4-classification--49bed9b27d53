module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstMPts

/-!
# S1.8 first pair: lower zero patterns `3` (Möbius exit), generated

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
/-- Pattern `(3, N)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPat3N {l0 l2 l3 m0 m1 m2 m3 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0) (hl23 : l2 + l3 ≠ 0) (hm2 : m2 ≠ 0) (hm3 : m3 ≠ 0) (hm23 : m2 + m3 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![l0, -l0, l2, l3] ![m0, m1, m2, m3] p κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz4 : ((κ 0 1)) = 0
    · by_cases hz5 : ((κ 1 0)) = 0
      · by_cases hz6 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz4), (by linear_combination (1) * hz5), (by linear_combination (1) * hz6)⟩
        · have hD7 : ∀ ℓ, s18Fm0010f2D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA8 : s18Fm0010f2A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
            simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m2 * p) * hz1 - (-1) * (-l0 ^ 2 * m2 * p) * hz5)
          have P9 := s18Fm0010f2 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD7 hA8
          have T10 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P9 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l2) * (l0) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0)) * hz1 - (-1) * (-l0 * (κ' 0 0)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T11 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P9 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l2) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 0 0) + l0 * (κ' 1 0)) * hz1 - (1) * (l0 * (κ' 0 0) + l0 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hD12 : ∀ ℓ, s18Fm0100f0D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA13 : s18Fm0100f0A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m2 * (κ 1 0) + m3 * (κ 1 0) + 2 * m2 * (κ 1 1) + 2 * m3 * (κ 1 1)) * hz5)
          have P14 := s18Fm0100f0 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD12 hA13
          have T15 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P14.1 (s18exp 1 2 1)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2 + l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 ^ 2 * (κ' 0 0) + 2 * l2 * l3 * (κ' 0 0) + l3 ^ 2 * (κ' 0 0) + l2 ^ 2 * (κ' 0 1) + 2 * l2 * l3 * (κ' 0 1) + l3 ^ 2 * (κ' 0 1) + l2 ^ 2 * (κ' 1 0) + 2 * l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) + l2 ^ 2 * (κ' 1 1) + 2 * l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (l2 ^ 2 * (κ' 0 0) + 2 * l2 * l3 * (κ' 0 0) + l3 ^ 2 * (κ' 0 0) + l2 ^ 2 * (κ' 0 1) + 2 * l2 * l3 * (κ' 0 1) + l3 ^ 2 * (κ' 0 1) + l2 ^ 2 * (κ' 1 0) + 2 * l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) + l2 ^ 2 * (κ' 1 1) + 2 * l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz4 - (-1) * (-l2 ^ 2 * (κ' 0 0) - 2 * l2 * l3 * (κ' 0 0) - l3 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1) - 2 * l2 * l3 * (κ' 0 1) - l3 ^ 2 * (κ' 0 1) - l2 ^ 2 * (κ' 1 0) - 2 * l2 * l3 * (κ' 1 0) - l3 ^ 2 * (κ' 1 0) - l2 ^ 2 * (κ' 1 1) - 2 * l2 * l3 * (κ' 1 1) - l3 ^ 2 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)))
          have T16 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P14.1 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * (l2 + l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 ^ 2 * (κ' 1 0) + 2 * l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) + l2 ^ 2 * (κ' 1 1) + 2 * l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (-l2 ^ 2 * (κ' 1 0) - l2 * l3 * (κ' 1 0) - l2 ^ 2 * (κ' 1 1) - l2 * l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T10)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T10 + (-1) * (-1) * T15 + (-1) * (1) * T16)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T10 + (-1) * (-1) * T11)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T10 + (-1) * (1) * T11 + (-1) * (-1) * T16)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD17 : ∀ ℓ, s18Fm0110f3D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA18 : s18Fm0110f3A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E - (1) * (l0 * m2 * (κ 1 0)) * hz1)
        have P19 := s18Fm0110f3 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD17 hA18
        have T20 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P19 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2 + l3) * (l0) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 0 0)) * hz1 - (-1) * (-l0 ^ 2 * (κ' 0 0)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have T21 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P19 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2 + l3) * (l0) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 1 0)) * hz1 - (-1) * (-l0 ^ 2 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have T22 : (l2 * (κ' 0 0) * p - (κ 1 0) * (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P19 (s18exp 3 0 0)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l2) * (l0) * (l2 * (κ' 0 0) * p - (κ 1 0) * (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD23 : ∀ ℓ, s18Fm0101f3D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA24 : s18Fm0101f3A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (l2 * m2 * (κ 0 0) + l2 * m3 * (κ 0 0)) * hz1)
        have P25 := s18Fm0101f3 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD23 hA24
        have T26 : (l2 * (κ' 1 0) * p + (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P25 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l0) ^ 2 * (l2 * (κ' 1 0) * p + (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 0 0 = 0 by linear_combination (1) * ((κ 1 0) ^ 2) * T20)).resolve_left (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 0 1 = 0 by linear_combination (1) * (l2 * (κ 1 0) * p) * T20 + (1) * (-(κ 1 0)) * T22)).resolve_left (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 1 0 = 0 by linear_combination (1) * ((κ 1 0) ^ 2) * T21)).resolve_left (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 1 1 = 0 by linear_combination (1) * (-l2 * (κ 1 0) * p - (κ 1 0) ^ 2) * T21 + (1) * ((κ 1 0)) * T26)).resolve_left (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD27 : ∀ ℓ, s18Fm0111f0D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA28 : s18Fm0111f0A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m2 * p) * hz1)
      have P29 := s18Fm0111f0 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD27 hA28
      have T30 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P29.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l3 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1) - l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T31 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P29.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2 + l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1) + l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T32 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P29.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T33 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P29.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T30 + (1) * (-1) * T32 + (1) * (-1) * T33)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T31 + (1) * (1) * T32 + (1) * (1) * T33)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T33)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T31 + (1) * (-1) * T33)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · have hD34 : ∀ ℓ, s18Fm0111f0D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA35 : s18Fm0111f0A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m2 * p) * hz2)
      have P36 := s18Fm0111f0 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD34 hA35
      have T37 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P36.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2 + l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l3 * (κ' 0 0) - l2 * (κ' 0 1) - l3 * (κ' 0 1) - l2 * (κ' 1 0) - l3 * (κ' 1 0) - l2 * (κ' 1 1) - l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T38 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P36.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2 + l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l2 * (κ' 1 1) + l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
      have T39 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P36.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T40 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P36.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T37 + (1) * (-1) * T39 + (1) * (-1) * T40)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T38 + (1) * (1) * T39 + (1) * (1) * T40)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T40)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T38 + (1) * (-1) * T40)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 1)) = 0
      · have hD41 : ∀ ℓ, s18Fm0111f1D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA42 : s18Fm0111f1A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P43 := s18Fm0111f1 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD41 hA42
        have T44 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P43 (s18exp 0 3 0)
          simp (config := {decide := true}) only [s18Fm0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD45 : ∀ ℓ, s18Fm0111f2D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA46 : s18Fm0111f2A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0111f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P47 := s18Fm0111f2 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD45 hA46
        have T48 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P47 (s18exp 3 0 0)
          simp (config := {decide := true}) only [s18Fm0111f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * (l0) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have T49 : ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P43 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l0) ^ 2 * ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD50 : ∀ ℓ, s18Fm0101f1D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA51 : s18Fm0101f1A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0101f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 * m2 * (κ 0 1) - l0 * m3 * (κ 0 1)) * hz3)
        have P52 := s18Fm0101f1 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD50 hA51
        have T53 : (l3 * (κ' 0 0) * p + l3 * (κ' 1 0) * p + (κ 0 1) * (κ' 0 0) + (κ 0 1) * (κ' 0 1) + (κ 0 1) * (κ' 1 0) + (κ 0 1) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P52 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l0) ^ 2 * (l3 * (κ' 0 0) * p + l3 * (κ' 1 0) * p + (κ 0 1) * (κ' 0 0) + (κ 0 1) * (κ' 0 1) + (κ 0 1) * (κ' 1 0) + (κ 0 1) * (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 ^ 2 * (κ' 0 0) + l0 ^ 2 * (κ' 0 1) + l0 ^ 2 * (κ' 1 0) + l0 ^ 2 * (κ' 1 1)) * hz3)).resolve_left (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) ^ 2 * κ' 0 0 = 0 by linear_combination (-1) * (-l3 * (κ 0 0) * p - (κ 0 1) ^ 2) * T44 + (-1) * (-(κ 0 0) * (κ 0 1)) * T48 + (-1) * (-(κ 0 1)) * T49 + (-1) * ((κ 0 0)) * T53)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) ^ 2 * κ' 0 1 = 0 by linear_combination (-1) * (l3 * (κ 0 0) * p + (κ 0 1) ^ 2) * T44 + (-1) * ((κ 0 0) * (κ 0 1) - (κ 0 1) ^ 2) * T48 + (-1) * ((κ 0 1)) * T49 + (-1) * (-(κ 0 0)) * T53)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) ^ 2 * κ' 1 0 = 0 by linear_combination (-1) * (l3 * (κ 0 0) * p) * T44 + (-1) * ((κ 0 0) * (κ 0 1)) * T48 + (-1) * ((κ 0 1)) * T49 + (-1) * (-(κ 0 0)) * T53)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 1)) ^ 2 * κ' 1 1 = 0 by linear_combination (-1) * (-l3 * (κ 0 0) * p + l3 * (κ 0 1) * p) * T44 + (-1) * (-(κ 0 0) * (κ 0 1) + (κ 0 1) ^ 2) * T48 + (-1) * (-(κ 0 1)) * T49 + (-1) * ((κ 0 0) - (κ 0 1)) * T53)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD54 : ∀ ℓ, s18Fm0100f1D ![l0, -l0, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA55 : s18Fm0100f1A ![l0, -l0, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0100f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P56 := s18Fm0100f1 (l := ![l0, -l0, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD54 hA55
        have T57 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P56 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have T58 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P56 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have T59 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P56 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have T60 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P56 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T57 + (1) * (-1) * T59 + (1) * (-1) * T60)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T58 + (1) * (1) * T59 + (1) * (1) * T60)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T60)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T58 + (1) * (-1) * T60)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(3, 4)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPat34 {l0 l3 m0 m1 m3 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl3 : l3 ≠ 0) (hm3 : m3 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![l0, -l0, 0, l3] ![m0, m1, 0, m3] p κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz3 : ((κ 0 1)) = 0
    · by_cases hz4 : ((κ 1 0)) = 0
      · by_cases hz6 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz3), (by linear_combination (1) * hz4), (by linear_combination (1) * hz6)⟩
        · have hD7 : ∀ ℓ, s18Fm0100f0D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA8 : s18Fm0100f0A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + 2 * m3 * (κ 1 1)) * hz4)
          have P9 := s18Fm0100f0 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD7 hA8
          have T10 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 1 3 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 ^ 2 * (κ' 0 0) - l3 ^ 2 * (κ' 0 1) - l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz3 - (1) * (l3 ^ 2 * (κ' 0 0) + l3 ^ 2 * (κ' 0 1) + l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T11 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 2 2 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 ^ 2 * (κ' 0 0) - l3 ^ 2 * (κ' 0 1) - l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz3 - (-1) * (-l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T12 : (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (l0) * (2 * (κ' 0 0) + (κ' 0 1) + 2 * (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l0 * l3 * (κ' 0 0) - l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 0) - l0 * l3 * (κ' 1 1)) * hz1 - (1) * (-l0 * l3 * (κ' 0 0) - l0 * l3 * (κ' 0 1)) * hz3 - (1) * (2 * l0 * l3 * (κ' 0 0) + l0 * l3 * (κ' 0 1) + 2 * l0 * l3 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T13 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P9.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l0 * l3 * (κ' 0 0) - l0 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 0) - l0 * l3 * (κ' 1 1)) * hz3 - (1) * (l0 * l3 * (κ' 0 1) + l0 * l3 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-3) * T10 + (-1) * (1) * T11 + (-1) * (1) * T12 + (-1) * (2) * T13)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (2) * T10 + (-1) * (-1) * T12 + (-1) * (-2) * T13)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (2) * T10 + (-1) * (-1) * T11 + (-1) * (-1) * T12 + (-1) * (-1) * T13)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-2) * T10 + (-1) * (1) * T12 + (-1) * (1) * T13)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz5 : ((κ 1 1)) = 0
        · have hD14 : ∀ ℓ, s18Fm0010f1D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0010f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA15 : s18Fm0010f1A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0010f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m3 * (κ 1 0) - m3 * (κ 1 1)) * hz3 - (-1) * (-l3 * m3 * p - m3 * (κ 1 0) - m3 * (κ 1 1)) * hz5)
          have P16 := s18Fm0010f1 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD14 hA15
          have T17 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P16 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz3 - (-1) * (-2 * l3 * (κ' 0 0) - l3 * (κ' 0 1) - 2 * l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T18 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P16 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fm0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T19 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P16 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fm0010f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) * (l0) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 1 0)) * hz3 - (-1) * (-l0 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hD20 : ∀ ℓ, s18Fm0100f0D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA21 : s18Fm0100f0A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (2 * m3 * (κ 1 0) + m3 * (κ 1 1)) * hz5)
          have P22 := s18Fm0100f0 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD20 hA21
          have T23 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P22.1 (s18exp 1 3 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l3 ^ 2 * (κ' 0 0) - l3 ^ 2 * (κ' 0 1) - l3 ^ 2 * (κ' 1 0) - l3 ^ 2 * (κ' 1 1)) * hz3 - (1) * (l3 ^ 2 * (κ' 0 0) + l3 ^ 2 * (κ' 0 1) + l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T17 + (-1) * (1) * T19)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T17 + (-1) * (1) * T18 + (-1) * (-1) * T19 + (-1) * (-1) * T23)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T19)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T18 + (-1) * (1) * T19)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD24 : ∀ ℓ, s18Fm0100f1D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA25 : s18Fm0100f1A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0100f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (-l0 * l3 * m3 * p) * hz1 - (1) * (-l0 * l3 * m3 * p) * hz3)
          have P26 := s18Fm0100f1 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD24 hA25
          have T27 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P26 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T28 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P26 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T29 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P26 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T30 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P26 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T27 + (1) * (-1) * T29 + (1) * (-1) * T30)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T28 + (1) * (1) * T29 + (1) * (1) * T30)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T30)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T28 + (1) * (-1) * T30)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD31 : ∀ ℓ, s18Fm0111f0D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA32 : s18Fm0111f0A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m3 * p) * hz1)
      have P33 := s18Fm0111f0 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD31 hA32
      have T34 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P33.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 0 1) - l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T35 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P33.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T36 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P33.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T37 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P33.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T34 + (1) * (-1) * T36 + (1) * (-1) * T37)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T35 + (1) * (1) * T36 + (1) * (1) * T37)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T37)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T35 + (1) * (-1) * T37)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · have hD38 : ∀ ℓ, s18Fm0111f0D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA39 : s18Fm0111f0A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0111f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m3 * p) * hz2)
      have P40 := s18Fm0111f0 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD38 hA39
      have T41 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P40.1 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 0 1) - l3 * (κ' 1 0) - l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T42 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P40.1 (s18exp 2 1 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
      have T43 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P40.1 (s18exp 0 2 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l0 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have T44 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P40.1 (s18exp 2 0 0)
        simp (config := {decide := true}) only [s18Fm0111f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l0) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T41 + (1) * (-1) * T43 + (1) * (-1) * T44)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T42 + (1) * (1) * T43 + (1) * (1) * T44)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T44)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T42 + (1) * (-1) * T44)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD45 : ∀ ℓ, s18Fm0110f2D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0110f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      have hA46 : s18Fm0110f2A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
        simp (config := {decide := true}) only [s18Fm0110f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P47 := s18Fm0110f2 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD45 hA46
      have T48 : ((κ' 0 0)) = 0 := by
        have E := s18coeff_eq_zero P47 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fm0110f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have T49 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P47 (s18exp 1 3 0)
        simp (config := {decide := true}) only [s18Fm0110f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have hD50 : ∀ ℓ, s18Fm0111f1D ![l0, -l0, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA51 : s18Fm0111f1A ![l0, -l0, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
        simp (config := {decide := true}) only [s18Fm0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P52 := s18Fm0111f1 (l := ![l0, -l0, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD50 hA51
      have T53 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P52 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fm0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have T54 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P52 (s18exp 3 1 0)
        simp (config := {decide := true}) only [s18Fm0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T48)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T48 + (-1) * (-1) * T53 + (-1) * (1) * T54)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T48 + (-1) * (-1) * T49)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T48 + (-1) * (1) * T49 + (-1) * (-1) * T54)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(3, 5)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPat35 {l0 l2 m0 m1 m2 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![l0, -l0, l2, 0] ![m0, m1, m2, 0] p κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz3 : ((κ 1 0)) = 0
      · by_cases hz4 : ((κ 1 1)) = 0
        · exact Or.inr ⟨(by linear_combination (1) * hz1), (by linear_combination (1) * hz2), (by linear_combination (1) * hz3), (by linear_combination (1) * hz4)⟩
        · have hD5 : ∀ ℓ, s18Fm0010f2D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA6 : s18Fm0010f2A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P7 := s18Fm0010f2 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD5 hA6
          have T8 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P7 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T9 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P7 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T10 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P7 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l2) * (l0) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 0)) * hz1 - (-1) * (-l0 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have T11 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P7 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l2) * (l0) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 0 0) + l0 * (κ' 1 0)) * hz1 - (1) * (l0 * (κ' 0 0) + l0 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T10)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T8 + (-1) * (1) * T10)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T10 + (-1) * (-1) * T11)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T8 + (-1) * (-1) * T9 + (-1) * (-1) * T10 + (-1) * (1) * T11)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD12 : ∀ ℓ, s18Fm0110f3D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA13 : s18Fm0110f3A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E - (1) * (l0 * m2 * (κ 1 0)) * hz1)
        have P14 := s18Fm0110f3 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD12 hA13
        have T15 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l0) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 0 0)) * hz1 - (-1) * (-l0 ^ 2 * (κ' 0 0)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have T16 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l0) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 1 0)) * hz1 - (-1) * (-l0 ^ 2 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)))
        have T17 : (l2 * (κ' 0 0) * p - (κ 1 0) * (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 3 0 0)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l2) * (l0) * (l2 * (κ' 0 0) * p - (κ 1 0) * (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * l2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hD18 : ∀ ℓ, s18Fm0101f3D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA19 : s18Fm0101f3A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (l2 * m2 * (κ 0 0)) * hz1)
        have P20 := s18Fm0101f3 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD18 hA19
        have T21 : (l2 * (κ' 1 0) * p + (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P20 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l0) ^ 2 * (l2 * (κ' 1 0) * p + (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 0 0 = 0 by linear_combination (1) * ((κ 1 0) ^ 2) * T15)).resolve_left (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 0 1 = 0 by linear_combination (1) * (l2 * (κ 1 0) * p) * T15 + (1) * (-(κ 1 0)) * T17)).resolve_left (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 1 0 = 0 by linear_combination (1) * ((κ 1 0) ^ 2) * T16)).resolve_left (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 1 1 = 0 by linear_combination (1) * (-l2 * (κ 1 0) * p - (κ 1 0) ^ 2) * T16 + (1) * ((κ 1 0)) * T21)).resolve_left (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD22 : ∀ ℓ, s18Fm0011f2D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA23 : s18Fm0011f2A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
        simp (config := {decide := true}) only [s18Fm0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P24 := s18Fm0011f2 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD22 hA23
      have T25 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P24 (s18exp 3 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have T26 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P24 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have hD27 : ∀ ℓ, s18Fm0101f1D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      have hA28 : s18Fm0101f1A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0101f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P29 := s18Fm0101f1 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD27 hA28
      have T30 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P29 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * (l0) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hD31 : ∀ ℓ, s18Fm0110f1D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0110f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA32 : s18Fm0110f1A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
        simp (config := {decide := true}) only [s18Fm0110f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P33 := s18Fm0110f1 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD31 hA32
      have T34 : ((κ' 1 0)) = 0 := by
        have E := s18coeff_eq_zero P33 (s18exp 3 0 0)
        simp (config := {decide := true}) only [s18Fm0110f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * (l0) * ((κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T26 + (1) * (-1) * T30 + (1) * (-1) * T34)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T25 + (1) * (-1) * T26 + (1) * (1) * T30 + (1) * (1) * T34)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T34)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T25 + (1) * (1) * T26 + (1) * (-1) * T34)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · have hD35 : ∀ ℓ, s18Fm0111f3D ![l0, -l0, l2, 0] ℓ ≠ 0 := s18forall4
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
    have hA36 : s18Fm0111f3A ![l0, -l0, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
      have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
      simp (config := {decide := true}) only [s18Fm0111f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      linear_combination (1) * E)
    have P37 := s18Fm0111f3 (l := ![l0, -l0, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD35 hA36
    have T38 : ((κ 0 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P37 (s18exp 0 2 1)
      simp (config := {decide := true}) only [s18Fm0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 1) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T39 : ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P37 (s18exp 0 2 0)
      simp (config := {decide := true}) only [s18Fm0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l0) ^ 2 * ((κ 0 0) * (κ' 1 0) - (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (pow_ne_zero 2 (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T40 : ((κ 0 1) * (κ' 0 0) - (κ 0 0) * (κ' 0 1) + (κ 0 0) * (κ' 1 0) + (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P37 (s18exp 1 1 1)
      simp (config := {decide := true}) only [s18Fm0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 1) * (κ' 0 0) - (κ 0 0) * (κ' 0 1) + (κ 0 0) * (κ' 1 0) + (κ 0 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have T41 : ((κ 0 0) * (κ' 0 0) - (κ 0 1) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) - (κ 0 0) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P37 (s18exp 2 1 0)
      simp (config := {decide := true}) only [s18Fm0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (l2) * (l0) * ((κ 0 0) * (κ' 0 0) - (κ 0 1) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) - (κ 0 0) * (κ' 1 0) - (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0))
    have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 0 0 = 0 by linear_combination (1) * (-(κ 0 0) ^ 2 * (κ 0 1)) * T38 + (1) * (-(κ 0 0) ^ 2 * (κ 0 1)) * T39 + (1) * ((κ 0 0) ^ 3) * T40 + (1) * ((κ 0 0) ^ 3) * T41)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 0 1 = 0 by linear_combination (1) * (2 * (κ 0 0) ^ 2 * (κ 0 1) - (κ 0 0) * (κ 0 1) ^ 2) * T38 + (1) * ((κ 0 0) ^ 3 + 2 * (κ 0 0) ^ 2 * (κ 0 1) - (κ 0 0) * (κ 0 1) ^ 2) * T39 + (1) * (-(κ 0 0) ^ 3 + (κ 0 0) ^ 2 * (κ 0 1)) * T40 + (1) * ((κ 0 0) ^ 2 * (κ 0 1)) * T41)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 1 0 = 0 by linear_combination (1) * ((κ 0 0) ^ 3) * T38 + (1) * ((κ 0 0) ^ 3) * T39)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 0 0)) ^ 4 * κ' 1 1 = 0 by linear_combination (1) * (-(κ 0 0) ^ 3 + (κ 0 0) ^ 2 * (κ 0 1)) * T38 + (1) * ((κ 0 0) ^ 2 * (κ 0 1)) * T39)).resolve_left (pow_ne_zero 4 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))
    left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

end

end IntegrableSystems.CubeType.O2ConjS1
