module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstMPts

/-!
# S1.8 first pair: lower zero patterns `N` (Möbius exit), generated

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
/-- Pattern `(N, N)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPatNN {l0 l1 l2 l3 m0 m1 m2 m3 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl1 : l1 ≠ 0) (hl01 : l0 + l1 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0) (hl23 : l2 + l3 ≠ 0) (hm2 : m2 ≠ 0) (hm3 : m3 ≠ 0) (hm23 : m2 + m3 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![l0, l1, l2, l3] ![m0, m1, m2, m3] p κ κ' J) : κ' = 0 ∨ ((1) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD4 : ∀ ℓ, s18Fm0001f3D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA5 : s18Fm0001f3A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m2 * p - 2 * l0 * l1 * m2 * p - l1 ^ 2 * m2 * p) * hz1 - (-1) * (-l0 ^ 2 * m2 * p - 2 * l0 * l1 * m2 * p - l1 ^ 2 * m2 * p) * hz3)
        have P6 := s18Fm0001f3 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD4 hA5
        have T7 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P6 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1 - (-1) * (-l2 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T8 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P6 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T9 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P6 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz1 - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have T10 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P6 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz1 - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T7)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T9)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T8)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T8 + (-1) * (-1) * T10)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD11 : ∀ ℓ, s18Fm0101f2D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA12 : s18Fm0101f2A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P13 := s18Fm0101f2 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD11 hA12
        have T14 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P13 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2 + l3) * (l1) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l0 * l1 * (κ' 0 1) + l1 ^ 2 * (κ' 0 1)) * hz1 - (1) * (l0 * l1 * (κ' 0 1) + l1 ^ 2 * (κ' 0 1)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have T15 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P13 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2 + l3) * (l1) * (l0 + l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * l1 * (κ' 0 1) - l1 ^ 2 * (κ' 0 1) - l0 * l1 * (κ' 1 1) - l1 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (-l0 * l1 * (κ' 0 1) - l1 ^ 2 * (κ' 0 1) - l0 * l1 * (κ' 1 1) - l1 ^ 2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hD16 : ∀ ℓ, s18Fm0110f3D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA17 : s18Fm0110f3A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 1 0)) * hz1)
        have P18 := s18Fm0110f3 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD16 hA17
        have T19 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2 + l3) * (l1) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 0 0)) * hz1 - (-1) * (-l1 ^ 2 * (κ' 0 0)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T20 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2 + l3) * (l1) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 1 0)) * hz1 - (-1) * (-l1 ^ 2 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T19)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T14)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T20)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T14 + (-1) * (-1) * T15)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD21 : ∀ ℓ, s18Fm0011f2D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA22 : s18Fm0011f2A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P23 := s18Fm0011f2 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD21 hA22
      have T24 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P23 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) * (l0 + l1) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
      have T25 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P23 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) * (l0 + l1) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
      have hD26 : ∀ ℓ, s18Fm0101f1D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA27 : s18Fm0101f1A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0101f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P28 := s18Fm0101f1 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD26 hA27
      have T29 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P28 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
      have T30 : ((κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P28 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T24 + (-1) * (1) * T29 + (-1) * (-1) * T30)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T29 + (-1) * (1) * T30)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T24 + (-1) * (-1) * T25 + (-1) * (1) * T30)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T30)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · have hD31 : ∀ ℓ, s18Fm0011f3D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
    have hA32 : s18Fm0011f3A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
      have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
      simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      linear_combination (-1) * E)
    have P33 := s18Fm0011f3 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD31 hA32
    have T34 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
      have E := s18coeff_eq_zero P33 (s18exp 1 0 0)
      simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (p) * (l0) * (l0 + l1) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
    have T35 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P33 (s18exp 0 1 0)
      simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (p) * (l0) * (l0 + l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
    have hD36 : ∀ ℓ, s18Fm0101f3D ![l0, l1, l2, l3] ℓ ≠ 0 := s18forall4
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
    have hA37 : s18Fm0101f3A ![l0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
      have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
      simp (config := {decide := true}) only [s18Fm0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      linear_combination (-1) * E)
    have P38 := s18Fm0101f3 (l := ![l0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD36 hA37
    have T39 : ((κ' 0 1)) = 0 := by
      have E := s18coeff_eq_zero P38 (s18exp 1 0 0)
      simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
    have T40 : ((κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P38 (s18exp 0 1 0)
      simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
    have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T34 + (-1) * (1) * T39)).resolve_left (one_ne_zero)
    have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T39)).resolve_left (one_ne_zero)
    have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T35 + (-1) * (1) * T40)).resolve_left (one_ne_zero)
    have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T40)).resolve_left (one_ne_zero)
    left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(N, 4)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPatN4 {l0 l1 l3 m0 m1 m3 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl1 : l1 ≠ 0) (hl01 : l0 + l1 ≠ 0) (hl3 : l3 ≠ 0) (hm3 : m3 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![l0, l1, 0, l3] ![m0, m1, 0, m3] p κ κ' J) : κ' = 0 ∨ ((1) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz3 : ((κ 1 0)) = 0
      · by_cases hz4 : ((κ 1 1)) = 0
        · have hD5 : ∀ ℓ, s18Fm0011f0D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA6 : s18Fm0011f0A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0011f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (2 * l0 * l3 * m3 * p + 2 * l1 * l3 * m3 * p + l0 * m3 * (κ 0 0) + l1 * m3 * (κ 0 0) + 2 * l0 * m3 * (κ 0 1) + 2 * l1 * m3 * (κ 0 1) + l0 * m3 * (κ 1 0) + l1 * m3 * (κ 1 0) + l0 * m3 * (κ 1 1) + l1 * m3 * (κ 1 1)) * hz1 - (1) * (2 * l0 * l3 * m3 * p + 2 * l1 * l3 * m3 * p + l0 * m3 * (κ 0 1) + l1 * m3 * (κ 0 1) + l0 * m3 * (κ 1 0) + l1 * m3 * (κ 1 0) + l0 * m3 * (κ 1 1) + l1 * m3 * (κ 1 1)) * hz2 - (1) * (l0 * l3 * m3 * p + l1 * l3 * m3 * p) * hz3 - (1) * (l0 * l3 * m3 * p + l1 * l3 * m3 * p) * hz4)
          have P7 := s18Fm0011f0 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD5 hA6
          have T8 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P7.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l0 + l1) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l0 * l3 * (κ' 0 1) - l1 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1) - l1 * l3 * (κ' 1 1)) * hz1 - (1) * (l0 * l3 * (κ' 0 0) + l1 * l3 * (κ' 0 0) + l0 * l3 * (κ' 1 0) + l1 * l3 * (κ' 1 0)) * hz2 - (1) * (-l0 * l3 * (κ' 0 1) - l1 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1) - l1 * l3 * (κ' 1 1)) * hz3 - (1) * (-l0 * l3 * (κ' 0 1) - l1 * l3 * (κ' 0 1) - l0 * l3 * (κ' 1 1) - l1 * l3 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T9 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P7.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l0 + l1) * (l3) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l0 * l3 * (κ' 0 0) + l1 * l3 * (κ' 0 0) + l0 * l3 * (κ' 0 1) + l1 * l3 * (κ' 0 1) + l1 * l3 * (κ' 1 0) - l0 * l3 * (κ' 1 1)) * hz1 - (-1) * (-l0 * l3 * (κ' 1 0) - 2 * l0 * l3 * (κ' 1 1) - l1 * l3 * (κ' 1 1)) * hz2 - (-1) * (l1 * l3 * (κ' 1 0) - l0 * l3 * (κ' 1 1)) * hz3 - (-1) * (l1 * l3 * (κ' 1 0) - l0 * l3 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T10 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P7.1 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) * (l0 + l1) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 ^ 2 * (κ' 0 0) - 2 * l0 * l1 * (κ' 0 0) - l1 ^ 2 * (κ' 0 0) - l0 ^ 2 * (κ' 0 1) - 2 * l0 * l1 * (κ' 0 1) - l1 ^ 2 * (κ' 0 1) - l0 ^ 2 * (κ' 1 0) - 2 * l0 * l1 * (κ' 1 0) - l1 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1) - 2 * l0 * l1 * (κ' 1 1) - l1 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (-l0 ^ 2 * (κ' 0 0) - 2 * l0 * l1 * (κ' 0 0) - l1 ^ 2 * (κ' 0 0) - l0 ^ 2 * (κ' 0 1) - 2 * l0 * l1 * (κ' 0 1) - l1 ^ 2 * (κ' 0 1) - l0 ^ 2 * (κ' 1 0) - 2 * l0 * l1 * (κ' 1 0) - l1 ^ 2 * (κ' 1 0) - l0 ^ 2 * (κ' 1 1) - 2 * l0 * l1 * (κ' 1 1) - l1 ^ 2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
          have T11 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P7.1 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) * (l0 + l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 ^ 2 * (κ' 1 0) + 2 * l0 * l1 * (κ' 1 0) + l1 ^ 2 * (κ' 1 0) + l0 ^ 2 * (κ' 1 1) + 2 * l0 * l1 * (κ' 1 1) + l1 ^ 2 * (κ' 1 1)) * hz1 - (1) * (l0 ^ 2 * (κ' 1 0) + 2 * l0 * l1 * (κ' 1 0) + l1 ^ 2 * (κ' 1 0) + l0 ^ 2 * (κ' 1 1) + 2 * l0 * l1 * (κ' 1 1) + l1 ^ 2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T8 + (1) * (1) * T9 + (1) * (-1) * T11)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T8 + (1) * (-1) * T9 + (1) * (1) * T10)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (-1) * T9 + (1) * (1) * T11)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T9)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD12 : ∀ ℓ, s18Fm0010f2D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA13 : s18Fm0010f2A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P14 := s18Fm0010f2 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD12 hA13
          have T15 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P14 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0 + l1) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 1 0)) * hz1 - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
          have T16 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P14 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l0 + l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
          have hD17 : ∀ ℓ, s18Fm0100f0D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA18 : s18Fm0100f0A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + 2 * m3 * (κ 1 1)) * hz3)
          have P19 := s18Fm0100f0 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD17 hA18
          have T20 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P19.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l1 * l3 * (κ' 0 0) + l1 * l3 * (κ' 0 1) + l1 * l3 * (κ' 1 0) + l1 * l3 * (κ' 1 1)) * hz2 - (-1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T21 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P19.1 (s18exp 2 0 1)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (l1) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l1 * l3 * (κ' 1 0) + l1 * l3 * (κ' 1 1)) * hz1 - (-1) * (l1 * l3 * (κ' 1 0) + l1 * l3 * (κ' 1 1)) * hz2 - (-1) * (-l1 * l3 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T16 + (1) * (-1) * T20 + (1) * (-1) * T21)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T15 + (1) * (-1) * T16 + (1) * (1) * T20 + (1) * (1) * T21)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T21)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T15 + (1) * (1) * T16 + (1) * (-1) * T21)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD22 : ∀ ℓ, s18Fm0001f3D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA23 : s18Fm0001f3A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 * m3 * (κ 0 0) - l1 * m3 * (κ 0 0) - 2 * l0 * m3 * (κ 1 0) - 2 * l1 * m3 * (κ 1 0)) * hz1)
        have P24 := s18Fm0001f3 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD22 hA23
        have T25 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P24 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have T26 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P24 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hD27 : ∀ ℓ, s18Fm0101f2D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA28 : s18Fm0101f2A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P29 := s18Fm0101f2 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD27 hA28
        have T30 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P29 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
        have T31 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P29 (s18exp 1 3 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T30)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T25)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T30 + (-1) * (-1) * T31)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T26 + (-1) * (-1) * T30 + (-1) * (1) * T31)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD32 : ∀ ℓ, s18Fm0011f2D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA33 : s18Fm0011f2A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P34 := s18Fm0011f2 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD32 hA33
      have T35 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P34 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) * (l0 + l1) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
      have T36 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P34 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l0) * (l0 + l1) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
      have hD37 : ∀ ℓ, s18Fm0101f1D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA38 : s18Fm0101f1A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0101f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P39 := s18Fm0101f1 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD37 hA38
      have T40 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P39 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
      have T41 : ((κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P39 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T35 + (-1) * (1) * T40 + (-1) * (-1) * T41)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T40 + (-1) * (1) * T41)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T35 + (-1) * (-1) * T36 + (-1) * (1) * T41)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T41)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · have hD42 : ∀ ℓ, s18Fm0011f3D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
    have hA43 : s18Fm0011f3A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
      have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
      simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      linear_combination (-1) * E)
    have P44 := s18Fm0011f3 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD42 hA43
    have T45 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P44 (s18exp 0 3 0)
      simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
    have T46 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
      have E := s18coeff_eq_zero P44 (s18exp 1 0 0)
      simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (p) * (l0) * (l0 + l1) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
    have hD47 : ∀ ℓ, s18Fm0101f3D ![l0, l1, 0, l3] ℓ ≠ 0 := s18forall4
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
    have hA48 : s18Fm0101f3A ![l0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
      have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
      simp (config := {decide := true}) only [s18Fm0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      linear_combination (-1) * E)
    have P49 := s18Fm0101f3 (l := ![l0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD47 hA48
    have T50 : ((κ' 0 1)) = 0 := by
      have E := s18coeff_eq_zero P49 (s18exp 2 1 0)
      simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
    have T51 : ((κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P49 (s18exp 0 1 0)
      simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
    have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T46 + (1) * (-1) * T50)).resolve_left (one_ne_zero)
    have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T50)).resolve_left (one_ne_zero)
    have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T45 + (1) * (-1) * T51)).resolve_left (one_ne_zero)
    have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T51)).resolve_left (one_ne_zero)
    left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(N, 5)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPatN5 {l0 l1 l2 m0 m1 m2 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl0 : l0 ≠ 0) (hl1 : l1 ≠ 0) (hl01 : l0 + l1 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![l0, l1, l2, 0] ![m0, m1, m2, 0] p κ κ' J) : κ' = 0 ∨ ((1) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD4 : ∀ ℓ, s18Fm0001f3D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA5 : s18Fm0001f3A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l0 ^ 2 * m2 * p - 2 * l0 * l1 * m2 * p - l1 ^ 2 * m2 * p) * hz1 - (-1) * (-l0 ^ 2 * m2 * p - 2 * l0 * l1 * m2 * p - l1 ^ 2 * m2 * p) * hz3)
        have P6 := s18Fm0001f3 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD4 hA5
        have T7 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P6 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1 - (-1) * (-l2 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T8 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P6 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T9 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P6 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz1 - (-1) * (-l0 * (κ' 0 1) - l1 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have T10 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P6 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l0 + l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz1 - (1) * (l0 * (κ' 1 0) + l1 * (κ' 1 0) + l0 * (κ' 1 1) + l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T7)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T9)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T8)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T8 + (-1) * (-1) * T10)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD11 : ∀ ℓ, s18Fm0101f3D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA12 : s18Fm0101f3A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (l2 * m2 * (κ 0 0)) * hz1)
        have P13 := s18Fm0101f3 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD11 hA12
        have T14 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P13 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have T15 : ((κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P13 (s18exp 0 1 0)
          simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
        have hD16 : ∀ ℓ, s18Fm0110f3D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA17 : s18Fm0110f3A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 1 0)) * hz1)
        have P18 := s18Fm0110f3 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD16 hA17
        have T19 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 0 0)) * hz1 - (-1) * (-l1 ^ 2 * (κ' 0 0)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T20 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P18 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 1 0)) * hz1 - (-1) * (-l1 ^ 2 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T19)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T14)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T20)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T15)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · have hD21 : ∀ ℓ, s18Fm0011f2D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA22 : s18Fm0011f2A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
        simp (config := {decide := true}) only [s18Fm0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (-1) * E)
      have P23 := s18Fm0011f2 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD21 hA22
      have T24 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
        have E := s18coeff_eq_zero P23 (s18exp 3 1 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have T25 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P23 (s18exp 2 2 0)
        simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
      have hD26 : ∀ ℓ, s18Fm0101f1D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      have hA27 : s18Fm0101f1A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
        have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
        simp (config := {decide := true}) only [s18Fm0101f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        linear_combination (1) * E)
      have P28 := s18Fm0101f1 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD26 hA27
      have T29 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P28 (s18exp 1 2 0)
        simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * (l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
      have T30 : ((κ' 1 1)) = 0 := by
        have E := s18coeff_eq_zero P28 (s18exp 1 0 0)
        simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
        exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
      have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T24 + (-1) * (1) * T29 + (-1) * (-1) * T30)).resolve_left (one_ne_zero)
      have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T29 + (-1) * (1) * T30)).resolve_left (one_ne_zero)
      have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T24 + (-1) * (-1) * T25 + (-1) * (1) * T30)).resolve_left (one_ne_zero)
      have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T30)).resolve_left (one_ne_zero)
      left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · have hD31 : ∀ ℓ, s18Fm0011f3D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
    have hA32 : s18Fm0011f3A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
      have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
      simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      linear_combination (-1) * E)
    have P33 := s18Fm0011f3 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD31 hA32
    have T34 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
      have E := s18coeff_eq_zero P33 (s18exp 1 0 0)
      simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (p) * (l0) * (l0 + l1) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
    have T35 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P33 (s18exp 0 1 0)
      simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (p) * (l0) * (l0 + l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)))
    have hD36 : ∀ ℓ, s18Fm0101f3D ![l0, l1, l2, 0] ℓ ≠ 0 := s18forall4
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
      (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
    have hA37 : s18Fm0101f3A ![l0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0)) (by
      have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
      simp (config := {decide := true}) only [s18Fm0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      linear_combination (-1) * E)
    have P38 := s18Fm0101f3 (l := ![l0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD36 hA37
    have T39 : ((κ' 0 1)) = 0 := by
      have E := s18coeff_eq_zero P38 (s18exp 1 0 0)
      simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
    have T40 : ((κ' 1 1)) = 0 := by
      have E := s18coeff_eq_zero P38 (s18exp 0 1 0)
      simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
      exact (mul_eq_zero.mp (show (p) * (l1) * (l0) * (l0 + l1) * ((κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (fun h ↦ hl0 (by linear_combination (1) * h) : (l0) ≠ 0)) (fun h ↦ hl01 (by linear_combination (1) * h) : (l0 + l1) ≠ 0))
    have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T34 + (-1) * (1) * T39)).resolve_left (one_ne_zero)
    have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T39)).resolve_left (one_ne_zero)
    have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T35 + (-1) * (1) * T40)).resolve_left (one_ne_zero)
    have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T40)).resolve_left (one_ne_zero)
    left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

end

end IntegrableSystems.CubeType.O2ConjS1
