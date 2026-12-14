module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18FirstMPts

/-!
# S1.8 first pair: lower zero patterns `1` (Möbius exit), generated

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
/-- Pattern `(1, N)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPat1N {l1 l2 l3 m0 m1 m2 m3 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0) (hl23 : l2 + l3 ≠ 0) (hm2 : m2 ≠ 0) (hm3 : m3 ≠ 0) (hm23 : m2 + m3 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![0, l1, l2, l3] ![m0, m1, m2, m3] p κ κ' J) : κ' = 0 ∨ ((l2 * p + (κ 0 0)) = 0 ∧ (l3 * p + (κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz9 : ((κ 0 1)) = 0
    · by_cases hz11 : ((κ 1 0)) = 0
      · have hD12 : ∀ ℓ, s18Fm0001f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA13 : s18Fm0001f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 ^ 2 * m2 * p) * hz1 - (-1) * (-l1 ^ 2 * m2 * p) * hz11)
        have P14 := s18Fm0001f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD12 hA13
        have T15 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1 - (-1) * (-l2 * (κ' 0 0)) * hz11)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T16 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz11)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T17 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1 - (-1) * (-l1 * (κ' 0 1)) * hz11)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T18 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P14 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1 - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz11)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T15)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T17)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T16)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T16 + (-1) * (-1) * T18)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD19 : ∀ ℓ, s18Fm0101f2D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA20 : s18Fm0101f2A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P21 := s18Fm0101f2 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD19 hA20
        have T22 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P21 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T23 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P21 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2 + l3) * (l1) ^ 2 * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 0 1) - l1 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (-l1 ^ 2 * (κ' 0 1) - l1 ^ 2 * (κ' 1 1)) * hz9)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD24 : ∀ ℓ, s18Fm0110f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA25 : s18Fm0110f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 1 0)) * hz1)
        have P26 := s18Fm0110f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD24 hA25
        have T27 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P26 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E - (1) * (l1 ^ 2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T28 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P26 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2 + l3) * (l1) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 1 0)) * hz1 - (-1) * (-l1 ^ 2 * (κ' 1 0)) * hz9)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T27)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T22)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T28)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T22 + (-1) * (-1) * T23)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz10 : ((κ 1 0)) = 0
      · have hD29 : ∀ ℓ, s18Fm0001f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA30 : s18Fm0001f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 ^ 2 * m2 * p) * hz1 - (-1) * (-l1 ^ 2 * m2 * p) * hz10)
        have P31 := s18Fm0001f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD29 hA30
        have T32 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P31 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1 - (-1) * (-l2 * (κ' 0 0)) * hz10)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T33 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P31 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz10)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T34 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P31 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1 - (-1) * (-l1 * (κ' 0 1)) * hz10)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T35 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P31 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1 - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz10)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T32)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T34)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T33)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T33 + (-1) * (-1) * T35)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD36 : ∀ ℓ, s18Fm0100f2D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA37 : s18Fm0100f2A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P38 := s18Fm0100f2 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD36 hA37
        have T39 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P38 (s18exp 3 0 0)
          simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hD40 : ∀ ℓ, s18Fm0101f2D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA41 : s18Fm0101f2A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P42 := s18Fm0101f2 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD40 hA41
        have T43 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD44 : ∀ ℓ, s18Fm0101f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA45 : s18Fm0101f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (l2 * m2 * (κ 0 0) + l2 * m3 * (κ 0 0)) * hz1)
        have P46 := s18Fm0101f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD44 hA45
        have T47 : ((κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P46 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD48 : ∀ ℓ, s18Fm0111f1D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA49 : s18Fm0111f1A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P50 := s18Fm0111f1 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD48 hA49
        have T51 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P50 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fm0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l3) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l3 ^ 2 * (κ' 0 0) + l3 ^ 2 * (κ' 0 1) + l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T39 + (-1) * (1) * T43)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T43)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T39 + (-1) * (1) * T47 + (-1) * (-1) * T51)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T47)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 1 1)) = 0
    · by_cases hz4 : ((κ 1 0)) = 0
      · by_cases hz5 : ((κ 0 1)) = 0
        · have hD52 : ∀ ℓ, s18Fm0001f2D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA53 : s18Fm0001f2A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * l3 * m2 * p - 2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz2 - (-1) * (-2 * l3 * m2 * p - m2 * (κ 0 1)) * hz5)
          have P54 := s18Fm0001f2 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD52 hA53
          have T55 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P54 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz2 - (1) * (l3 * (κ' 0 0) + l3 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have hD56 : ∀ ℓ, s18Fm0011f1D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA57 : s18Fm0011f1A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fm0011f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (-l2 * l3 * m2 * p - l3 ^ 2 * m2 * p - l2 * l3 * m3 * p - l3 ^ 2 * m3 * p + l3 * m2 * (κ 0 0) + l3 * m3 * (κ 0 0) - 2 * l2 * m2 * (κ 0 1) - l3 * m2 * (κ 0 1) - 2 * l2 * m3 * (κ 0 1) - l3 * m3 * (κ 0 1) - l2 * m2 * (κ 1 1) - l3 * m2 * (κ 1 1) - l2 * m3 * (κ 1 1) - l3 * m3 * (κ 1 1)) * hz2 - (1) * (-l2 * l3 * m2 * p - l2 * l3 * m3 * p + l3 * m2 * (κ 0 0) + l3 * m3 * (κ 0 0) - l2 * m2 * (κ 0 1) - l2 * m3 * (κ 0 1)) * hz5)
          have P58 := s18Fm0011f1 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD56 hA57
          have T59 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P58 (s18exp 2 2 0)
            simp (config := {decide := true}) only [s18Fm0011f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * l3 * (κ' 0 0) - l2 * l3 * (κ' 0 1) - l2 * l3 * (κ' 1 0) + l3 ^ 2 * (κ' 1 0) - l2 * l3 * (κ' 1 1) + l3 ^ 2 * (κ' 1 1)) * hz2 - (1) * (-l2 * l3 * (κ' 0 0) - l2 * l3 * (κ' 0 1) - l2 * l3 * (κ' 1 0) - l2 * l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T60 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P58 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fm0011f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * l3 * (κ' 1 0) + l2 * l3 * (κ' 1 1)) * hz2 - (-1) * (l2 * l3 * (κ' 1 0) + l2 * l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have hD61 : ∀ ℓ, s18Fm0111f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA62 : s18Fm0111f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0111f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P63 := s18Fm0111f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD61 hA62
          have T64 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P63 (s18exp 2 2 0)
            simp (config := {decide := true}) only [s18Fm0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * (l2) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 ^ 2 * (κ' 0 0)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T64)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T59 + (1) * (-1) * T60 + (1) * (-1) * T64)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T55 + (1) * (-1) * T64)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T55 + (1) * (1) * T60 + (1) * (1) * T64)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · by_cases hz6 : (l2 * p + (κ 0 0)) = 0
          · by_cases hz8 : (l3 * p + (κ 0 1)) = 0
            · exact Or.inr ⟨(by linear_combination (1) * hz6), (by linear_combination (1) * hz8), (by linear_combination (1) * hz4), (by linear_combination (1) * hz2)⟩
            · have hD65 : ∀ ℓ, s18Fm0001f0D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
                (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              have hA66 : s18Fm0001f0A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz8 (by linear_combination (1) * h) : (l3 * p + (κ 0 1)) ≠ 0))) (by
                have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
                simp (config := {decide := true}) only [s18Fm0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                linear_combination (-1) * E - (-1) * (-2 * l2 * m2 * p - 2 * l3 * m2 * p - 2 * m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - 2 * m2 * (κ 1 0) - m2 * (κ 1 1)) * hz2 - (-1) * (-2 * l2 * m2 * p - 2 * l3 * m2 * p - 2 * m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - m2 * (κ 1 0)) * hz4 - (-1) * (-l2 * m2 * p - 2 * l3 * m2 * p - m2 * (κ 0 0) - 2 * m2 * (κ 0 1)) * hz6)
              have P67 := s18Fm0001f0 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD65 hA66
              have T68 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
                have E := s18coeff_eq_zero P67.1 (s18exp 0 2 1)
                simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show (l3 * p + (κ 0 1)) * (l2 + l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz2 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz4 - (1) * (l2 * (κ' 0 0) + l3 * (κ' 0 0) + l2 * (κ' 1 0) + l3 * (κ' 1 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : (l3 * p + (κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
              have T69 : ((κ' 1 0)) = 0 := by
                have E := s18coeff_eq_zero P67.1 (s18exp 1 1 1)
                simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show (l3 * p + (κ 0 1)) * (l2 + l3) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz2 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz4 - (-1) * (-l2 * (κ' 1 0) - l3 * (κ' 1 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : (l3 * p + (κ 0 1)) ≠ 0) (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0))
              have T70 : ((κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P67.1 (s18exp 2 1 0)
                simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show (l3 * p + (κ 0 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 1)) * hz2 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz4 - (-1) * (l2 * (κ' 1 0) + l3 * (κ' 1 0) + l3 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : (l3 * p + (κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have T71 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P67.1 (s18exp 0 1 1)
                simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show (l3 * p + (κ 0 1)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz2 - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz4 - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : (l3 * p + (κ 0 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
              have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T68 + (1) * (-1) * T69)).resolve_left (one_ne_zero)
              have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T68 + (1) * (-1) * T70 + (1) * (1) * T71)).resolve_left (one_ne_zero)
              have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T69)).resolve_left (one_ne_zero)
              have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T70)).resolve_left (one_ne_zero)
              left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
          · have hD72 : ∀ ℓ, s18Fm0001f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA73 : s18Fm0001f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (fun h ↦ hz6 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
              simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-l1 * l2 * m2 * p - l1 * l2 * m3 * p - 2 * l1 * m2 * (κ 0 0) - 2 * l1 * m3 * (κ 0 0) - l1 * m2 * (κ 1 0) - l1 * m3 * (κ 1 0)) * hz4)
            have P74 := s18Fm0001f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD72 hA73
            have T75 : ((κ' 0 0)) = 0 := by
              have E := s18coeff_eq_zero P74 (s18exp 2 1 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2) * (l2 * p + (κ 0 0)) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hz6 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0))
            have T76 : ((κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P74 (s18exp 1 2 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2) * (l2 * p + (κ 0 0)) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hz6 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0))
            have T77 : ((κ' 0 1)) = 0 := by
              have E := s18coeff_eq_zero P74 (s18exp 2 0 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2 * p + (κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
            have T78 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P74 (s18exp 0 2 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2 * p + (κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T75)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T77)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T76)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T76 + (-1) * (-1) * T78)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD79 : ∀ ℓ, s18Fm0011f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA80 : s18Fm0011f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P81 := s18Fm0011f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD79 hA80
        have T82 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P81 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hD83 : ∀ ℓ, s18Fm0100f0D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA84 : s18Fm0100f0A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E - (1) * (2 * m2 * (κ 1 0) + 2 * m3 * (κ 1 0) + m2 * (κ 1 1) + m3 * (κ 1 1)) * hz2)
        have P85 := s18Fm0100f0 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD83 hA84
        have T86 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P85.1 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD87 : ∀ ℓ, s18Fm0100f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA88 : s18Fm0100f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0100f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P89 := s18Fm0100f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD87 hA88
        have T90 : ((κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P89 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have T91 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P89 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 0)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 0 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T91)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T82 + (-1) * (1) * T91)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T86 + (-1) * (1) * T90)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T90)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD92 : ∀ ℓ, s18Fm0010f2D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA93 : s18Fm0010f2A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 0 1)
          simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P94 := s18Fm0010f2 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD92 hA93
        have T95 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P94 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hD96 : ∀ ℓ, s18Fm0100f0D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA97 : s18Fm0100f0A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E - (1) * (m2 * (κ 1 0) + m3 * (κ 1 0) + 2 * m2 * (κ 1 1) + 2 * m3 * (κ 1 1)) * hz3)
        have P98 := s18Fm0100f0 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD96 hA97
        have T99 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P98.1 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T100 : ((κ 0 0) * (κ' 1 0) + (κ 0 1) * (κ' 1 0) - (κ 1 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1) + (κ 0 1) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P98.1 (s18exp 2 0 1)
          simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l2 + l3) * (l1) * ((κ 0 0) * (κ' 1 0) + (κ 0 1) * (κ' 1 0) - (κ 1 1) * (κ' 1 0) + (κ 0 0) * (κ' 1 1) + (κ 0 1) * (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l1 * l2 * (κ' 1 0) - l1 * l3 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T101 : ((κ 0 0) * (κ' 0 0) + (κ 0 1) * (κ' 0 0) - (κ 1 1) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) + (κ 0 1) * (κ' 0 1) - (κ 1 1) * (κ' 1 0) + (κ 1 1) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P98.1 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l2 + l3) * (l1) * ((κ 0 0) * (κ' 0 0) + (κ 0 1) * (κ' 0 0) - (κ 1 1) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) + (κ 0 1) * (κ' 0 1) - (κ 1 1) * (κ' 1 0) + (κ 1 1) * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l1 * l2 * (κ' 0 0) + l1 * l3 * (κ' 0 0) + l1 * l2 * (κ' 1 0) + l1 * l3 * (κ' 1 0) - l1 * l2 * (κ' 1 1) - l1 * l3 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) ^ 2 * κ' 0 0 = 0 by linear_combination (1) * ((κ 0 0) * (κ 1 1) + (κ 0 1) * (κ 1 1)) * T95 + (1) * (-3 * (κ 0 0) * (κ 1 1) - 3 * (κ 0 1) * (κ 1 1) + (κ 1 1) ^ 2) * T99 + (1) * (2 * (κ 1 1)) * T100 + (1) * (-(κ 1 1)) * T101)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) ^ 2 * κ' 0 1 = 0 by linear_combination (1) * (-(κ 0 0) * (κ 1 1) - (κ 0 1) * (κ 1 1) + (κ 1 1) ^ 2) * T95 + (1) * (3 * (κ 0 0) * (κ 1 1) + 3 * (κ 0 1) * (κ 1 1) - 2 * (κ 1 1) ^ 2) * T99 + (1) * (-2 * (κ 1 1)) * T100 + (1) * ((κ 1 1)) * T101)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) ^ 2 * κ' 1 0 = 0 by linear_combination (1) * ((κ 0 0) * (κ 1 1) + (κ 0 1) * (κ 1 1)) * T99 + (1) * (-(κ 1 1)) * T100)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) ^ 2 * κ' 1 1 = 0 by linear_combination (1) * (-(κ 0 0) * (κ 1 1) - (κ 0 1) * (κ 1 1) + (κ 1 1) ^ 2) * T99 + (1) * ((κ 1 1)) * T100)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD102 : ∀ ℓ, s18Fm0010f2D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl23 (by linear_combination (1) * h) : (l2 + l3) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA103 : s18Fm0010f2A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm23 (by linear_combination (1) * h) : (m2 + m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 0 1)
          simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P104 := s18Fm0010f2 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD102 hA103
        have T105 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P104 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hD106 : ∀ ℓ, s18Fm0011f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA107 : s18Fm0011f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P108 := s18Fm0011f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD106 hA107
        have T109 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P108 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hD110 : ∀ ℓ, s18Fm0100f3D ![0, l1, l2, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA111 : s18Fm0100f3A ![0, l1, l2, l3] ![m0, m1, m2, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0100f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P112 := s18Fm0100f3 (l := ![0, l1, l2, l3]) (μ := ![m0, m1, m2, m3]) hF hD110 hA111
        have T113 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P112 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T114 : ((κ 1 1) * (κ' 0 0) + (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P112 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l1) * ((κ 1 1) * (κ' 0 0) + (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) * κ' 0 0 = 0 by linear_combination (-1) * ((κ 1 0)) * T105 + (-1) * (-(κ 1 0)) * T109 + (-1) * (-1) * T114)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) * κ' 0 1 = 0 by linear_combination (-1) * (-(κ 1 0)) * T105 + (-1) * ((κ 1 0) - (κ 1 1)) * T109 + (-1) * (1) * T114)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) * κ' 1 0 = 0 by linear_combination (-1) * (-(κ 1 1)) * T113)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) * κ' 1 1 = 0 by linear_combination (-1) * (-(κ 1 1)) * T105 + (-1) * ((κ 1 1)) * T109 + (-1) * ((κ 1 1)) * T113)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(1, 4)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPat14 {l1 l3 m0 m1 m3 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl1 : l1 ≠ 0) (hl3 : l3 ≠ 0) (hm3 : m3 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![0, l1, 0, l3] ![m0, m1, 0, m3] p κ κ' J) : κ' = 0 ∨ (((κ 0 0)) = 0 ∧ (l3 * p + (κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 1)) = 0
  · by_cases hz7 : ((κ 0 0)) = 0
    · by_cases hz10 : ((κ 1 0)) = 0
      · by_cases hz11 : ((κ 1 1)) = 0
        · have hD12 : ∀ ℓ, s18Fm0011f0D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA13 : s18Fm0011f0A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0011f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (2 * l1 * l3 * m3 * p + 2 * l1 * m3 * (κ 0 0) + l1 * m3 * (κ 0 1) + l1 * m3 * (κ 1 0) + l1 * m3 * (κ 1 1)) * hz1 - (1) * (2 * l1 * l3 * m3 * p + l1 * m3 * (κ 0 0) + l1 * m3 * (κ 1 0) + l1 * m3 * (κ 1 1)) * hz7 - (1) * (l1 * l3 * m3 * p) * hz10 - (1) * (l1 * l3 * m3 * p) * hz11)
          have P14 := s18Fm0011f0 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD12 hA13
          have T15 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P14.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l1) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l1 * l3 * (κ' 0 0) + l1 * l3 * (κ' 1 0)) * hz1 - (1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz7 - (1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz10 - (1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz11)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T16 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P14.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l1) * (l3) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * l3 * (κ' 1 1)) * hz1 - (-1) * (l1 * l3 * (κ' 0 0) + l1 * l3 * (κ' 0 1) + l1 * l3 * (κ' 1 0)) * hz7 - (-1) * (l1 * l3 * (κ' 1 0)) * hz10 - (-1) * (l1 * l3 * (κ' 1 0)) * hz11)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T17 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P14.1 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) * (l1) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 ^ 2 * (κ' 0 0) + l1 ^ 2 * (κ' 0 1) + l1 ^ 2 * (κ' 1 0) + l1 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
          have T18 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P14.1 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l3) * (l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 1 0) - l1 ^ 2 * (κ' 1 1)) * hz1 - (-1) * (l1 ^ 2 * (κ' 0 0) + l1 ^ 2 * (κ' 0 1) + l1 ^ 2 * (κ' 1 0) + l1 ^ 2 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T15 + (1) * (1) * T16 + (1) * (-1) * T18)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T15 + (1) * (-1) * T16 + (1) * (1) * T17)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (-1) * T16 + (1) * (1) * T18)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T16)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD19 : ∀ ℓ, s18Fm0010f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA20 : s18Fm0010f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P21 := s18Fm0010f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD19 hA20
          have T22 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P21 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 1 0)) * hz7 - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 1 0)) * hz10)).resolve_left (mul_ne_zero (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T23 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P21 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD24 : ∀ ℓ, s18Fm0100f0D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA25 : s18Fm0100f0A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (m3 * (κ 1 0) + 2 * m3 * (κ 1 1)) * hz10)
          have P26 := s18Fm0100f0 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD24 hA25
          have T27 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P26.1 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l1 * l3 * (κ' 0 0) + l1 * l3 * (κ' 0 1) + l1 * l3 * (κ' 1 0) + l1 * l3 * (κ' 1 1)) * hz1 - (-1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz10)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T28 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P26.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l3) * (l1) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l1 * l3 * (κ' 1 0) - l1 * l3 * (κ' 1 1)) * hz1 - (1) * (l1 * l3 * (κ' 0 0) + l1 * l3 * (κ' 0 1)) * hz7 - (1) * (l1 * l3 * (κ' 1 0)) * hz10)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T23 + (1) * (-1) * T27 + (1) * (-1) * T28)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T22 + (1) * (-1) * T23 + (1) * (1) * T27 + (1) * (1) * T28)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T28)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T22 + (1) * (1) * T23 + (1) * (-1) * T28)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD29 : ∀ ℓ, s18Fm0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA30 : s18Fm0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m3 * (κ 0 0) - 2 * l1 * m3 * (κ 1 0)) * hz7)
        have P31 := s18Fm0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD29 hA30
        have T32 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P31 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T33 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P31 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hD34 : ∀ ℓ, s18Fm0101f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA35 : s18Fm0101f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P36 := s18Fm0101f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD34 hA35
        have T37 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P36 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
        have T38 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P36 (s18exp 1 3 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T37)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T32)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T37 + (-1) * (-1) * T38)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T33 + (-1) * (-1) * T37 + (-1) * (1) * T38)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz8 : ((κ 1 0)) = 0
      · by_cases hz9 : ((κ 1 1)) = 0
        · have hD39 : ∀ ℓ, s18Fm0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA40 : s18Fm0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * l1 * m3 * (κ 0 0) - l1 * m3 * (κ 1 0)) * hz8)
          have P41 := s18Fm0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD39 hA40
          have T42 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P41 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T43 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P41 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD44 : ∀ ℓ, s18Fm0011f1D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA45 : s18Fm0011f1A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fm0011f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (l3 * m3 * (κ 0 0) - l3 * m3 * (κ 1 1)) * hz1 - (1) * (-l3 ^ 2 * m3 * p + l3 * m3 * (κ 0 0) - l3 * m3 * (κ 1 1)) * hz9)
          have P46 := s18Fm0011f1 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD44 hA45
          have T47 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P46 (s18exp 2 2 0)
            simp (config := {decide := true}) only [s18Fm0011f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l3 ^ 2 * (κ' 1 0) + l3 ^ 2 * (κ' 1 1)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have T48 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P46 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0011f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l1) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * l3 * (κ' 0 0) - l1 * l3 * (κ' 1 0)) * hz1 - (-1) * (l1 * l3 * (κ' 0 1) + l1 * l3 * (κ' 1 1)) * hz9)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (1) * T42 + (-1) * (1) * T43 + (-1) * (-1) * T47)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T42)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T42 + (-1) * (-1) * T43 + (-1) * (1) * T47 + (-1) * (-1) * T48)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T42 + (-1) * (-1) * T47 + (-1) * (1) * T48)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD49 : ∀ ℓ, s18Fm0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA50 : s18Fm0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * l1 * m3 * (κ 0 0) - l1 * m3 * (κ 1 0)) * hz8)
          have P51 := s18Fm0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD49 hA50
          have T52 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P51 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T53 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P51 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD54 : ∀ ℓ, s18Fm0010f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA55 : s18Fm0010f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l1 * m3 * (κ 1 1)) * hz8)
          have P56 := s18Fm0010f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD54 hA55
          have T57 : ((κ' 0 0)) = 0 := by
            have E := s18coeff_eq_zero P56 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * ((κ' 0 0)) = 0 by linear_combination (1) * E - (1) * (l3 * (κ' 0 0)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have T58 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P56 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l3 * (κ' 0 0) - l3 * (κ' 1 0)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T57)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T52)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T57 + (-1) * (-1) * T58)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T53 + (-1) * (-1) * T57 + (-1) * (1) * T58)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD59 : ∀ ℓ, s18Fm0101f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA60 : s18Fm0101f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P61 := s18Fm0101f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD59 hA60
        have T62 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P61 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
        have T63 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P61 (s18exp 1 3 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
        have T64 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P61 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l3) * (l1) ^ 2 * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 ^ 2 * (κ' 0 1) + l1 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T65 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P61 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T62)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T65)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (-1) * T62 + (1) * (1) * T63)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T64 + (1) * (-1) * T65)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 0)) = 0
    · by_cases hz4 : ((κ 1 0)) = 0
      · by_cases hz5 : ((κ 1 1)) = 0
        · by_cases hz6 : (l3 * p + (κ 0 1)) = 0
          · exact Or.inr ⟨(by linear_combination (1) * hz2), (by linear_combination (1) * hz6), (by linear_combination (1) * hz4), (by linear_combination (1) * hz5)⟩
          · have hD66 : ∀ ℓ, s18Fm0011f0D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0011f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA67 : s18Fm0011f0A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : (l3 * p + (κ 0 1)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
              simp (config := {decide := true}) only [s18Fm0011f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (1) * E - (1) * (2 * l1 * l3 * m3 * p + l1 * m3 * (κ 0 0) + 2 * l1 * m3 * (κ 0 1) + l1 * m3 * (κ 1 0) + l1 * m3 * (κ 1 1)) * hz2 - (1) * (l1 * l3 * m3 * p + l1 * m3 * (κ 0 1)) * hz4 - (1) * (l1 * l3 * m3 * p + l1 * m3 * (κ 0 1)) * hz5)
            have P68 := s18Fm0011f0 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD66 hA67
            have T69 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P68.1 (s18exp 0 3 0)
              simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l3) * (l3 * p + (κ 0 1)) * (l1) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz2 - (1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz4 - (1) * (-l1 * l3 * (κ' 0 1) - l1 * l3 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (fun h ↦ hz6 (by linear_combination (1) * h) : (l3 * p + (κ 0 1)) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
            have T70 : ((κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P68.1 (s18exp 2 1 0)
              simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l3) * (l3 * p + (κ 0 1)) * (l1) * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l1 * l3 * (κ' 0 0) + l1 * l3 * (κ' 0 1) + l1 * l3 * (κ' 1 0)) * hz2 - (-1) * (l1 * l3 * (κ' 1 0)) * hz4 - (-1) * (l1 * l3 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (fun h ↦ hz6 (by linear_combination (1) * h) : (l3 * p + (κ 0 1)) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
            have T71 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P68.1 (s18exp 0 2 0)
              simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l3 * p + (κ 0 1)) * (l1) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : (l3 * p + (κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
            have T72 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P68.1 (s18exp 1 1 0)
              simp (config := {decide := true}) only [s18Fm0011f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l3 * p + (κ 0 1)) * (l1) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l1 ^ 2 * (κ' 0 0) + l1 ^ 2 * (κ' 0 1) + l1 ^ 2 * (κ' 1 0) + l1 ^ 2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : (l3 * p + (κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T69 + (1) * (1) * T70 + (1) * (-1) * T72)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T69 + (1) * (-1) * T70 + (1) * (1) * T71)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (-1) * T70 + (1) * (1) * T72)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T70)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD73 : ∀ ℓ, s18Fm0010f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA74 : s18Fm0010f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P75 := s18Fm0010f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD73 hA74
          have T76 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P75 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 1 0)) * hz2 - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T77 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P75 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD78 : ∀ ℓ, s18Fm0100f1D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA79 : s18Fm0100f1A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 0 1)
            simp (config := {decide := true}) only [s18Fm0100f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (l1 ^ 2 * m3 * p) * hz2)
          have P80 := s18Fm0100f1 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD78 hA79
          have T81 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P80 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T82 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P80 (s18exp 2 0 0)
            simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T77 + (1) * (-1) * T81 + (1) * (-1) * T82)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T76 + (1) * (-1) * T77 + (1) * (1) * T81 + (1) * (1) * T82)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T82)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T76 + (1) * (1) * T77 + (1) * (-1) * T82)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD83 : ∀ ℓ, s18Fm0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA84 : s18Fm0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m3 * (κ 0 0) - 2 * l1 * m3 * (κ 1 0)) * hz2)
        have P85 := s18Fm0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD83 hA84
        have T86 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P85 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T87 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P85 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hD88 : ∀ ℓ, s18Fm0100f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA89 : s18Fm0100f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P90 := s18Fm0100f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD88 hA89
        have T91 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P90 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have T92 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P90 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T91)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T86)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T91 + (-1) * (-1) * T92)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T87 + (-1) * (-1) * T91 + (-1) * (1) * T92)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 0)) = 0
      · have hD93 : ∀ ℓ, s18Fm0001f3D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA94 : s18Fm0001f3A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-2 * l1 * m3 * (κ 0 0) - l1 * m3 * (κ 1 0)) * hz3)
        have P95 := s18Fm0001f3 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD93 hA94
        have T96 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P95 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T97 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P95 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hD98 : ∀ ℓ, s18Fm0111f1D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0111f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA99 : s18Fm0111f1A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0111f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P100 := s18Fm0111f1 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD98 hA99
        have T101 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P100 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fm0111f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l3) ^ 2 * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
        have T102 : ((κ' 0 0) + (κ' 0 1) - (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P95 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l1) * ((κ' 0 0) + (κ' 0 1) - (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) - l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (1) * T96 + (-1) * (1) * T97 + (-1) * (-1) * T101)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T96)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-2) * T97 + (-1) * (1) * T101 + (-1) * (-1) * T102)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T97 + (-1) * (-1) * T101 + (-1) * (1) * T102)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD103 : ∀ ℓ, s18Fm0100f2D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA104 : s18Fm0100f2A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P105 := s18Fm0100f2 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD103 hA104
        have T106 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P105 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have T107 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P105 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0))
        have T108 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P105 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hD109 : ∀ ℓ, s18Fm0110f1D ![0, l1, 0, l3] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0) (by simp only [s18Fm0110f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA110 : s18Fm0110f1A ![0, l1, 0, l3] ![m0, m1, 0, m3] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm3 (by linear_combination (1) * h) : (m3) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0110f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P111 := s18Fm0110f1 (l := ![0, l1, 0, l3]) (μ := ![m0, m1, 0, m3]) hF hD109 hA110
        have T112 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P111 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fm0110f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l3) ^ 2 * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl3 (by linear_combination (1) * h) : (l3) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T106)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T106 + (-1) * (-1) * T108)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T106 + (-1) * (-1) * T107)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T106 + (-1) * (1) * T107 + (-1) * (-1) * T112)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(1, 5)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPat15 {l1 l2 m0 m1 m2 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![0, l1, l2, 0] ![m0, m1, m2, 0] p κ κ' J) : κ' = 0 ∨ ((l2 * p + (κ 0 0)) = 0 ∧ ((κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz8 : ((κ 0 1)) = 0
    · by_cases hz10 : ((κ 1 0)) = 0
      · have hD11 : ∀ ℓ, s18Fm0001f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA12 : s18Fm0001f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 ^ 2 * m2 * p) * hz1 - (-1) * (-l1 ^ 2 * m2 * p) * hz10)
        have P13 := s18Fm0001f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD11 hA12
        have T14 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P13 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1 - (-1) * (-l2 * (κ' 0 0)) * hz10)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T15 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P13 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz10)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T16 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P13 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1 - (-1) * (-l1 * (κ' 0 1)) * hz10)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T17 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P13 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1 - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz10)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T14)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T16)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T15)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T15 + (-1) * (-1) * T17)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD18 : ∀ ℓ, s18Fm0101f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA19 : s18Fm0101f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (l2 * m2 * (κ 0 0)) * hz1)
        have P20 := s18Fm0101f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD18 hA19
        have T21 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P20 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T22 : ((κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P20 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD23 : ∀ ℓ, s18Fm0110f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA24 : s18Fm0110f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 1 0)) * hz1)
        have P25 := s18Fm0110f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD23 hA24
        have T26 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P25 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E - (1) * (l1 ^ 2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T27 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P25 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l1 ^ 2 * (κ' 1 0)) * hz1 - (1) * (l1 ^ 2 * (κ' 0 0)) * hz8)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T26)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T21)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T27)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T22)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz9 : ((κ 1 0)) = 0
      · have hD28 : ∀ ℓ, s18Fm0001f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA29 : s18Fm0001f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 ^ 2 * m2 * p) * hz1 - (-1) * (-l1 ^ 2 * m2 * p) * hz9)
        have P30 := s18Fm0001f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD28 hA29
        have T31 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P30 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1 - (-1) * (-l2 * (κ' 0 0)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T32 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P30 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz9)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T33 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P30 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1 - (-1) * (-l1 * (κ' 0 1)) * hz9)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T34 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P30 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1 - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz9)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T31)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T33)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T32)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T32 + (-1) * (-1) * T34)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD35 : ∀ ℓ, s18Fm0101f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA36 : s18Fm0101f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0101f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (l2 * m2 * (κ 0 0)) * hz1)
        have P37 := s18Fm0101f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD35 hA36
        have T38 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P37 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T39 : ((κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P37 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0101f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD40 : ∀ ℓ, s18Fm0110f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA41 : s18Fm0110f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 * m2 * (κ 1 0)) * hz1)
        have P42 := s18Fm0110f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD40 hA41
        have T43 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 1 3 0)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T44 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P42 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E - (1) * (l1 ^ 2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T44)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T38)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T43)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T39)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 1 0)) = 0
    · by_cases hz5 : ((κ 1 1)) = 0
      · by_cases hz6 : ((κ 0 1)) = 0
        · by_cases hz7 : (l2 * p + (κ 0 0)) = 0
          · exact Or.inr ⟨(by linear_combination (1) * hz7), (by linear_combination (1) * hz6), (by linear_combination (1) * hz2), (by linear_combination (1) * hz5)⟩
          · have hD45 : ∀ ℓ, s18Fm0001f0D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA46 : s18Fm0001f0A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz7 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0))) (by
              have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
              simp (config := {decide := true}) only [s18Fm0001f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-2 * l2 * m2 * p - 2 * m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - m2 * (κ 1 0) - 2 * m2 * (κ 1 1)) * hz2 - (-1) * (-2 * l2 * m2 * p - 2 * m2 * (κ 0 0) - 2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz5 - (-1) * (-2 * l2 * m2 * p - 2 * m2 * (κ 0 0) - m2 * (κ 0 1)) * hz6)
            have P47 := s18Fm0001f0 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD45 hA46
            have T48 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P47.1 (s18exp 1 2 0)
              simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2) * (l2 * p + (κ 0 0)) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz2 - (-1) * (l2 * (κ' 0 1) + l2 * (κ' 1 0) + 2 * l2 * (κ' 1 1)) * hz5 - (-1) * (l2 * (κ' 0 1) + l2 * (κ' 1 0) + 2 * l2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hz7 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0))
            have T49 : ((κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P47.1 (s18exp 2 1 0)
              simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2) * (l2 * p + (κ 0 0)) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0)) * hz2 - (1) * (-l2 * (κ' 1 1)) * hz5 - (1) * (-l2 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hz7 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0))
            have T50 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P47.1 (s18exp 1 1 0)
              simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2 * p + (κ 0 0)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 0 1) - l1 * (κ' 1 0)) * hz2 - (-1) * (l1 * (κ' 1 0) + 2 * l1 * (κ' 1 1)) * hz5 - (-1) * (l1 * (κ' 1 0) + 2 * l1 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
            have T51 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P47.1 (s18exp 0 1 1)
              simp (config := {decide := true}) only [s18Fm0001f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2 * p + (κ 0 0)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz2 - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz5 - (1) * (l1 * (κ' 0 0) + l1 * (κ' 0 1) + l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T48 + (-1) * (1) * T49)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T48 + (-1) * (-1) * T50)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T49)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T50 + (-1) * (-1) * T51)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD52 : ∀ ℓ, s18Fm0001f2D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA53 : s18Fm0001f2A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz5)
          have P54 := s18Fm0001f2 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD52 hA53
          have T55 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P54 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T56 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P54 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T57 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P54 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l1) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD58 : ∀ ℓ, s18Fm0011f1D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA59 : s18Fm0011f1A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fm0011f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-2 * l2 * m2 * (κ 0 1) - l2 * m2 * (κ 1 1)) * hz5)
          have P60 := s18Fm0011f1 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD58 hA59
          have T61 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P60 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fm0011f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) * (l1) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * l2 * (κ' 1 0)) * hz5)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T57 + (-1) * (1) * T61)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T55 + (-1) * (1) * T57 + (-1) * (-1) * T61)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T61)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T55 + (-1) * (-1) * T56 + (-1) * (1) * T61)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD62 : ∀ ℓ, s18Fm0010f2D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA63 : s18Fm0010f2A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P64 := s18Fm0010f2 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD62 hA63
        have T65 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P64 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have T66 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P64 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hD67 : ∀ ℓ, s18Fm0100f1D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA68 : s18Fm0100f1A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0100f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P69 := s18Fm0100f1 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD67 hA68
        have T70 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P69 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T71 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P69 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0100f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T66 + (1) * (-1) * T70 + (1) * (-1) * T71)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (1) * T65 + (1) * (-1) * T66 + (1) * (1) * T70 + (1) * (1) * T71)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T71)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (-1) * T65 + (1) * (1) * T66 + (1) * (-1) * T71)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 0 1)) = 0
      · by_cases hz4 : ((κ 1 1)) = 0
        · have hD72 : ∀ ℓ, s18Fm0010f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA73 : s18Fm0010f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0010f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P74 := s18Fm0010f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD72 hA73
          have T75 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P74 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l1 * (κ' 1 0)) * hz3 - (-1) * (l1 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD76 : ∀ ℓ, s18Fm0011f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA77 : s18Fm0011f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P78 := s18Fm0011f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD76 hA77
          have T79 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P78 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
          have hD80 : ∀ ℓ, s18Fm0100f0D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f0D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA81 : s18Fm0100f0A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E - (1) * (2 * m2 * (κ 1 0) + m2 * (κ 1 1)) * hz4)
          have P82 := s18Fm0100f0 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD80 hA81
          have T83 : ((κ 0 0) * (κ' 1 0) - (κ 1 0) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P82.1 (s18exp 3 0 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l2) * (l1) * ((κ 0 0) * (κ' 1 0) - (κ 1 0) * (κ' 1 0) + (κ 0 0) * (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l1 * l2 * (κ' 1 0)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have T84 : ((κ 0 0) * (κ' 0 0) - (κ 1 0) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) - (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P82.1 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0100f0K1, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l2) * (l1) * ((κ 0 0) * (κ' 0 0) - (κ 1 0) * (κ' 0 0) + (κ 0 0) * (κ' 0 1) - (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l1 * l2 * (κ' 1 0) - l1 * l2 * (κ' 1 1)) * hz3 - (1) * (-l1 * l2 * (κ' 0 0) - l1 * l2 * (κ' 1 0) + l1 * l2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 0 0 = 0 by linear_combination (-1) * (2 * (κ 0 0) * (κ 1 0) - (κ 1 0) ^ 2) * T75 + (-1) * (-(κ 0 0) * (κ 1 0)) * T79 + (-1) * (-2 * (κ 1 0)) * T83 + (-1) * ((κ 1 0)) * T84)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 0 1 = 0 by linear_combination (-1) * (-2 * (κ 0 0) * (κ 1 0) + (κ 1 0) ^ 2) * T75 + (-1) * ((κ 0 0) * (κ 1 0) - (κ 1 0) ^ 2) * T79 + (-1) * (2 * (κ 1 0)) * T83 + (-1) * (-(κ 1 0)) * T84)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 1 0 = 0 by linear_combination (-1) * (-(κ 0 0) * (κ 1 0)) * T75 + (-1) * ((κ 1 0)) * T83)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) ^ 2 * κ' 1 1 = 0 by linear_combination (-1) * ((κ 0 0) * (κ 1 0) - (κ 1 0) ^ 2) * T75 + (-1) * (-(κ 1 0)) * T83)).resolve_left (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD85 : ∀ ℓ, s18Fm0001f2D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA86 : s18Fm0001f2A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-m2 * (κ 0 1) - 2 * m2 * (κ 1 1)) * hz3)
          have P87 := s18Fm0001f2 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD85 hA86
          have T88 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P87 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T89 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P87 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T90 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P87 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD91 : ∀ ℓ, s18Fm0010f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA92 : s18Fm0010f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0010f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E)
          have P93 := s18Fm0010f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD91 hA92
          have T94 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P93 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0010f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T90 + (-1) * (1) * T94)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T88 + (-1) * (1) * T90 + (-1) * (-1) * T94)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T94)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T88 + (-1) * (-1) * T89 + (-1) * (1) * T94)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD95 : ∀ ℓ, s18Fm0011f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA96 : s18Fm0011f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P97 := s18Fm0011f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD95 hA96
        have T98 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P97 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hD99 : ∀ ℓ, s18Fm0110f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA100 : s18Fm0110f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P101 := s18Fm0110f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD99 hA100
        have T102 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P101 (s18exp 1 3 0)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hD103 : ∀ ℓ, s18Fm0111f3D ![0, l1, l2, 0] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0111f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA104 : s18Fm0111f3A ![0, l1, l2, 0] ![m0, m1, m2, 0] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0111f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P105 := s18Fm0111f3 (l := ![0, l1, l2, 0]) (μ := ![m0, m1, m2, 0]) hF hD103 hA104
        have T106 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P105 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fm0111f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T107 : ((κ 0 1) * (κ' 0 0) + (κ 1 1) * (κ' 0 0) + (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P97 (s18exp 2 2 0)
          simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (l2) ^ 2 * ((κ 0 1) * (κ' 0 0) + (κ 1 1) * (κ' 0 0) + (κ 1 0) * (κ' 1 0) + (κ 1 0) * (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 0 0 = 0 by linear_combination (1) * ((κ 1 0)) * T106)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 0 1 = 0 by linear_combination (1) * ((κ 1 0)) * T98 + (1) * (-(κ 1 0)) * T106)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 1 0 = 0 by linear_combination (1) * ((κ 1 0)) * T102)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 0)) * κ' 1 1 = 0 by linear_combination (1) * (-(κ 1 0)) * T102 + (1) * (-(κ 0 1) - (κ 1 1)) * T106 + (1) * (1) * T107)).resolve_left (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

set_option maxHeartbeats 1000000 in
/-- Pattern `(1, 6)` (level one, level two) of the first pair (Möbius exit). -/
theorem s18FmPat16 {l1 l2 m0 m1 m2 : K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hm2 : m2 ≠ 0) (hp : p ≠ 0)
    (hF : s18FRel ![0, l1, l2, -l2] ![m0, m1, m2, -m2] p κ κ' J) : κ' = 0 ∨ ((l2 * p + (κ 0 0)) = 0 ∧ (-l2 * p + (κ 0 1)) = 0 ∧ ((κ 1 0)) = 0 ∧ ((κ 1 1)) = 0) := by
  by_cases hz1 : ((κ 0 0)) = 0
  · by_cases hz12 : ((κ 0 1)) = 0
    · by_cases hz14 : ((κ 1 0)) = 0
      · have hD15 : ∀ ℓ, s18Fm0001f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA16 : s18Fm0001f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 ^ 2 * m2 * p) * hz1 - (-1) * (-l1 ^ 2 * m2 * p) * hz14)
        have P17 := s18Fm0001f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD15 hA16
        have T18 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P17 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1 - (-1) * (-l2 * (κ' 0 0)) * hz14)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T19 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P17 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz14)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T20 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P17 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1 - (-1) * (-l1 * (κ' 0 1)) * hz14)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T21 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P17 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1 - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz14)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T18)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T20)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T19)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T19 + (-1) * (-1) * T21)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD22 : ∀ ℓ, s18Fm0101f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA23 : s18Fm0101f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz14 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P24 := s18Fm0101f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD22 hA23
        have T25 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P24 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 ^ 2 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T26 : (2 * (κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P24 (s18exp 1 1 0)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * (2 * (κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 ^ 2 * (κ' 0 1) + l1 ^ 2 * (κ' 1 1)) * hz1 - (1) * (-l1 ^ 2 * (κ' 0 1)) * hz12)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hD27 : ∀ ℓ, s18Fm0110f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA28 : s18Fm0110f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz14 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E - (1) * (l1 * m2 * (κ 1 0)) * hz1)
        have P29 := s18Fm0110f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD27 hA28
        have T30 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P29 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (1) * E - (1) * (l1 ^ 2 * (κ' 0 0)) * hz1)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have T31 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P29 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l1 ^ 2 * (κ' 1 0)) * hz12)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T30)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T25)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T31)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (2) * T25 + (-1) * (-1) * T26)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz13 : ((κ 1 0)) = 0
      · have hD32 : ∀ ℓ, s18Fm0001f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA33 : s18Fm0001f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E - (-1) * (-l1 ^ 2 * m2 * p) * hz1 - (-1) * (-l1 ^ 2 * m2 * p) * hz13)
        have P34 := s18Fm0001f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD32 hA33
        have T35 : ((κ' 0 0)) = 0 := by
          have E := s18coeff_eq_zero P34 (s18exp 2 1 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz1 - (-1) * (-l2 * (κ' 0 0)) * hz13)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T36 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P34 (s18exp 1 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz1 - (-1) * (-l2 * (κ' 1 0)) * hz13)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T37 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P34 (s18exp 2 0 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz1 - (-1) * (-l1 * (κ' 0 1)) * hz13)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have T38 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P34 (s18exp 0 2 0)
          simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show (p) * (l2) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz1 - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz13)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T35)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T37)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T36)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T36 + (-1) * (-1) * T38)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD39 : ∀ ℓ, s18Fm0100f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA40 : s18Fm0100f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz13 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz12 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P41 := s18Fm0100f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD39 hA40
        have T42 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P41 (s18exp 3 0 0)
          simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz13 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
        have hD43 : ∀ ℓ, s18Fm0101f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA44 : s18Fm0101f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz13 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P45 := s18Fm0101f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD43 hA44
        have T46 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P45 (s18exp 2 1 1)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 ^ 2 * (κ' 0 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz12 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T47 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P45 (s18exp 1 2 1)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 ^ 2 * (κ' 0 1) - l2 ^ 2 * (κ' 1 1)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz12 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hD48 : ∀ ℓ, s18Fm0110f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA49 : s18Fm0110f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hz13 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E - (1) * (l1 * m2 * (κ 1 0)) * hz1)
        have P50 := s18Fm0110f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD48 hA49
        have T51 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P50 (s18exp 1 2 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 1)) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 ^ 2 * (κ' 1 0)) * hz1)).resolve_left (mul_ne_zero (fun h ↦ hz12 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T42 + (-1) * (1) * T46)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T46)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T51)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T46 + (-1) * (-1) * T47)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
  · by_cases hz2 : ((κ 0 1)) = 0
    · by_cases hz10 : ((κ 1 0)) = 0
      · by_cases hz11 : ((κ 1 1)) = 0
        · have hD52 : ∀ ℓ, s18Fm0001f1D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA53 : s18Fm0001f1A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0001f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (-l2 * m2 * p + m2 * (κ 0 0) + m2 * (κ 0 1) + m2 * (κ 1 0) + 2 * m2 * (κ 1 1)) * hz2 - (-1) * (-l2 * m2 * p + m2 * (κ 1 1)) * hz10 - (-1) * (-l2 * m2 * p + m2 * (κ 0 0) + m2 * (κ 1 1)) * hz11)
          have P54 := s18Fm0001f1 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD52 hA53
          have T55 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P54 (s18exp 0 3 0)
            simp (config := {decide := true}) only [s18Fm0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l2) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz2 - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 1 0)) * hz11)).resolve_left (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
          have T56 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P54 (s18exp 0 2 1)
            simp (config := {decide := true}) only [s18Fm0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz2 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz10 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz11)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T57 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P54 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fm0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz2 - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz10 - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz11)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hD58 : ∀ ℓ, s18Fm0001f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA59 : s18Fm0001f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0))) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (2 * l2 * m2 * p - m2 * (κ 0 1) - 2 * m2 * (κ 1 1)) * hz2 - (-1) * (2 * l2 * m2 * p - m2 * (κ 1 1)) * hz11)
          have P60 := s18Fm0001f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD58 hA59
          have T61 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P60 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) * ((κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 1)) * hz2 - (1) * (l2 * (κ' 0 1)) * hz10 - (1) * (l2 * (κ' 0 1)) * hz11)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T56 + (-1) * (1) * T57 + (-1) * (1) * T61)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T61)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T55 + (-1) * (1) * T56 + (-1) * (-1) * T57 + (-1) * (-1) * T61)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T55 + (-1) * (-1) * T56 + (-1) * (1) * T61)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD62 : ∀ ℓ, s18Fm0010f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA63 : s18Fm0010f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P64 := s18Fm0010f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD62 hA63
          have T65 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P64 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD66 : ∀ ℓ, s18Fm0101f1D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA67 : s18Fm0101f1A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
            simp (config := {decide := true}) only [s18Fm0101f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (-1) * E - (-1) * (l1 * m2 * (κ 1 0) + l1 * m2 * (κ 1 1)) * hz2 - (-1) * (-l1 * l2 * m2 * p) * hz10)
          have P68 := s18Fm0101f1 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD66 hA67
          have T69 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P68 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l1 ^ 2 * (κ' 0 1) + l1 ^ 2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
          have T70 : ((κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P68 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (p) * (l2) * (l1) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l1 ^ 2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
          have T71 : (l2 * (κ' 0 0) * p + l2 * (κ' 1 0) * p + (κ 0 0) * (κ' 0 0) + (κ 1 1) * (κ' 0 0) + (κ 1 1) * (κ' 0 1) + (κ 0 0) * (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P64 (s18exp 1 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show (l1) * (l2 * (κ' 0 0) * p + l2 * (κ' 1 0) * p + (κ 0 0) * (κ' 0 0) + (κ 1 1) * (κ' 0 0) + (κ 1 1) * (κ' 0 1) + (κ 0 0) * (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 0) - l1 * (κ' 1 0)) * hz10)).resolve_left (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) * κ' 0 0 = 0 by linear_combination (1) * (-l2 * p - (κ 0 0)) * T65 + (1) * (l2 * p + (κ 0 0) - (κ 1 1)) * T69 + (1) * ((κ 1 1)) * T70 + (1) * (1) * T71)).resolve_left (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) * κ' 0 1 = 0 by linear_combination (1) * ((κ 1 1)) * T69 + (1) * (-(κ 1 1)) * T70)).resolve_left (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) * κ' 1 0 = 0 by linear_combination (1) * (l2 * p + (κ 0 0) + (κ 1 1)) * T65 + (1) * (-l2 * p - (κ 0 0)) * T69 + (1) * (-(κ 1 1)) * T70 + (1) * (-1) * T71)).resolve_left (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show ((κ 1 1)) * κ' 1 1 = 0 by linear_combination (1) * ((κ 1 1)) * T70)).resolve_left (fun h ↦ hz11 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · have hD72 : ∀ ℓ, s18Fm0011f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA73 : s18Fm0011f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
          simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (1) * E)
        have P74 := s18Fm0011f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD72 hA73
        have T75 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P74 (s18exp 3 1 0)
          simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hD76 : ∀ ℓ, s18Fm0101f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
        have hA77 : s18Fm0101f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0101f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P78 := s18Fm0101f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD76 hA77
        have T79 : ((κ' 0 1)) = 0 := by
          have E := s18coeff_eq_zero P78 (s18exp 2 1 1)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 ^ 2 * (κ' 0 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have T80 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
          have E := s18coeff_eq_zero P78 (s18exp 1 2 1)
          simp (config := {decide := true}) only [s18Fm0101f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) ^ 2 * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 ^ 2 * (κ' 0 1) - l2 ^ 2 * (κ' 1 1)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hD81 : ∀ ℓ, s18Fm0110f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
          (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0110f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
        have hA82 : s18Fm0110f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz10 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
          have E := s18coeff_eq_zero h0 (s18exp 1 0 0)
          simp (config := {decide := true}) only [s18Fm0110f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          linear_combination (-1) * E)
        have P83 := s18Fm0110f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD81 hA82
        have T84 : ((κ' 1 0)) = 0 := by
          have E := s18coeff_eq_zero P83 (s18exp 1 2 1)
          simp (config := {decide := true}) only [s18Fm0110f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
          exact (mul_eq_zero.mp (show ((κ 0 0)) * (l2) ^ 2 * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 ^ 2 * (κ' 1 0)) * hz2)).resolve_left (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
        have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T75 + (-1) * (1) * T79)).resolve_left (one_ne_zero)
        have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T79)).resolve_left (one_ne_zero)
        have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T84)).resolve_left (one_ne_zero)
        have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T79 + (-1) * (-1) * T80)).resolve_left (one_ne_zero)
        left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
    · by_cases hz3 : ((κ 1 0)) = 0
      · by_cases hz5 : ((κ 1 1)) = 0
        · by_cases hz8 : ((κ 0 0) + (κ 0 1)) = 0
          · by_cases hz9 : (l2 * p - (κ 0 1)) = 0
            · exact Or.inr ⟨(by linear_combination (1) * hz8 + (1) * hz9), (by linear_combination (-1) * hz9), (by linear_combination (1) * hz3), (by linear_combination (1) * hz5)⟩
            · have hD85 : ∀ ℓ, s18Fm0001f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
                (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              have hA86 : s18Fm0001f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz9 (by linear_combination (1) * h) : (l2 * p - (κ 0 1)) ≠ 0))) (by
                have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
                simp (config := {decide := true}) only [s18Fm0001f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                linear_combination (-1) * E - (-1) * (2 * l2 * m2 * p - 2 * m2 * (κ 0 1) - m2 * (κ 1 1)) * hz5)
              have P87 := s18Fm0001f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD85 hA86
              have T88 : ((κ' 0 0)) = 0 := by
                have E := s18coeff_eq_zero P87 (s18exp 2 1 0)
                simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show (l2) * (l2 * p - (κ 0 1)) * ((κ' 0 0)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 1)) * hz3 - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1)) * hz5 - (1) * (-l2 * (κ' 0 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hz9 (by linear_combination (1) * h) : (l2 * p - (κ 0 1)) ≠ 0))
              have T89 : (2 * (κ' 0 0) + (κ' 1 0)) = 0 := by
                have E := s18coeff_eq_zero P87 (s18exp 1 2 0)
                simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show (l2) * (l2 * p - (κ 0 1)) * (2 * (κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 0 1) + l2 * (κ' 1 1)) * hz3 - (-1) * (2 * l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz5 - (-1) * (l2 * (κ' 0 1) + l2 * (κ' 1 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hz9 (by linear_combination (1) * h) : (l2 * p - (κ 0 1)) ≠ 0))
              have T90 : ((κ' 0 1)) = 0 := by
                have E := s18coeff_eq_zero P87 (s18exp 2 0 0)
                simp (config := {decide := true}) only [s18Fm0001f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show (l2 * p - (κ 0 1)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz3 - (-1) * (-l1 * (κ' 0 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : (l2 * p - (κ 0 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
              have hD91 : ∀ ℓ, s18Fm0001f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
                (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              have hA92 : s18Fm0001f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (-1) * h + (1) * hz8) : ((κ 0 1)) ≠ 0) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hz9 (by linear_combination (1) * h) : (l2 * p - (κ 0 1)) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
                have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
                simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                linear_combination (1) * E - (1) * (-l1 * l2 * m2 * p - 2 * l1 * m2 * (κ 0 0) - l1 * m2 * (κ 1 0)) * hz3 - (1) * (-l1 * l2 * m2 * p - l1 * m2 * (κ 0 0) + l1 * m2 * (κ 0 1)) * hz8)
              have P93 := s18Fm0001f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD91 hA92
              have T94 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P93 (s18exp 0 2 0)
                simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show (l2 * p - (κ 0 1)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz3 - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz8)).resolve_left (mul_ne_zero (fun h ↦ hz9 (by linear_combination (1) * h) : (l2 * p - (κ 0 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
              have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T88)).resolve_left (one_ne_zero)
              have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T90)).resolve_left (one_ne_zero)
              have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (2) * T88 + (-1) * (-1) * T89)).resolve_left (one_ne_zero)
              have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-2) * T88 + (-1) * (1) * T89 + (-1) * (-1) * T94)).resolve_left (one_ne_zero)
              left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
          · have hD95 : ∀ ℓ, s18Fm0011f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA96 : s18Fm0011f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0) (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
              simp (config := {decide := true}) only [s18Fm0011f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-l2 * m2 * (κ 0 1)) * hz3)
            have P97 := s18Fm0011f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD95 hA96
            have T98 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
              have E := s18coeff_eq_zero P97 (s18exp 3 1 0)
              simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
            have T99 : (2 * (κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P97 (s18exp 2 2 0)
              simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 0 1)) * (l2) ^ 2 * (2 * (κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (2 * l2 ^ 2 * (κ' 0 0) + l2 ^ 2 * (κ' 0 1) + l2 ^ 2 * (κ' 1 0) + l2 ^ 2 * (κ' 1 1)) * hz3 - (1) * (-l2 ^ 2 * (κ' 0 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
            have T100 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P97 (s18exp 1 3 0)
              simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 0 1)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 ^ 2 * (κ' 0 0) - l2 ^ 2 * (κ' 1 0)) * hz3 - (-1) * (l2 ^ 2 * (κ' 0 1) + l2 ^ 2 * (κ' 1 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
            have T101 : ((κ' 0 1)) = 0 := by
              have E := s18coeff_eq_zero P97 (s18exp 2 1 1)
              simp (config := {decide := true}) only [s18Fm0011f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show ((κ 0 0) + (κ 0 1)) * (l2) ^ 2 * ((κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 ^ 2 * (κ' 0 1)) * hz3 - (1) * (l2 ^ 2 * (κ' 0 1)) * hz5)).resolve_left (mul_ne_zero (fun h ↦ hz8 (by linear_combination (1) * h) : ((κ 0 0) + (κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T98 + (-1) * (1) * T101)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T101)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T98 + (-1) * (-1) * T100 + (-1) * (-1) * T101)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T98 + (-1) * (-1) * T99 + (-1) * (1) * T100)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · by_cases hz6 : (l2 * p + (κ 0 0)) = 0
          · by_cases hz7 : (l2 * p - (κ 0 1)) = 0
            · have hD102 : ∀ ℓ, s18Fm0001f1D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
                (t48ne_zero_of_eval ![1, 0, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              have hA103 : s18Fm0001f1A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0) (pow_ne_zero 2 (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0))) (by
                have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
                simp (config := {decide := true}) only [s18Fm0001f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                linear_combination (1) * E - (1) * (-l2 * m2 * p + m2 * (κ 0 1) + m2 * (κ 1 1)) * hz3 - (1) * (-l2 * m2 * p + m2 * (κ 0 1) + m2 * (κ 1 1)) * hz6 - (1) * (l2 * m2 * p - m2 * (κ 0 1) - 2 * m2 * (κ 1 1)) * hz7)
              have P104 := s18Fm0001f1 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD102 hA103
              have T105 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
                have E := s18coeff_eq_zero P104 (s18exp 0 3 0)
                simp (config := {decide := true}) only [s18Fm0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have T106 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P104 (s18exp 0 2 1)
                simp (config := {decide := true}) only [s18Fm0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz3 - (1) * (l2 * (κ' 0 0) + l2 * (κ' 0 1) + l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz6 - (1) * (-l2 * (κ' 0 0) - l2 * (κ' 0 1) - l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have T107 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P104 (s18exp 1 1 1)
                simp (config := {decide := true}) only [s18Fm0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz3 - (-1) * (-l2 * (κ' 1 0) - l2 * (κ' 1 1)) * hz6 - (-1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have T108 : ((κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P104 (s18exp 2 1 0)
                simp (config := {decide := true}) only [s18Fm0001f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz3 - (1) * (l2 * (κ' 1 0) + l2 * (κ' 1 1)) * hz6 - (1) * (-l2 * (κ' 1 1)) * hz7)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (1) * (1) * T105 + (1) * (-1) * T107 + (1) * (1) * T108)).resolve_left (one_ne_zero)
              have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (1) * (-1) * T105 + (1) * (1) * T106 + (1) * (-1) * T108)).resolve_left (one_ne_zero)
              have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (1) * (1) * T107 + (1) * (-1) * T108)).resolve_left (one_ne_zero)
              have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (1) * (1) * T108)).resolve_left (one_ne_zero)
              left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
            · have hD109 : ∀ ℓ, s18Fm0010f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
              have hA110 : s18Fm0010f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
                have E := s18coeff_eq_zero h0 (s18exp 1 1 0)
                simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                linear_combination (-1) * E - (-1) * (l1 * l2 * m2 * p) * hz3 - (-1) * (l1 * l2 * m2 * p) * hz6)
              have P111 := s18Fm0010f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD109 hA110
              have T112 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
                have E := s18coeff_eq_zero P111 (s18exp 2 1 0)
                simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 0)) * hz3 - (1) * (-l2 * (κ' 0 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have T113 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P111 (s18exp 1 2 0)
                simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show ((κ 1 1)) * (l2) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz3 - (-1) * (l2 * (κ' 0 0) + l2 * (κ' 1 0)) * hz6)).resolve_left (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
              have hD114 : ∀ ℓ, s18Fm0101f1D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
                (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
                (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0101f1D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              have hA115 : s18Fm0101f1A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz5 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hz7 (by linear_combination (1) * h) : (l2 * p - (κ 0 1)) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
                have E := s18coeff_eq_zero h0 (s18exp 0 1 1)
                simp (config := {decide := true}) only [s18Fm0101f1A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                linear_combination (-1) * E - (-1) * (-l1 * l2 * m2 * p + l1 * m2 * (κ 0 1)) * hz3)
              have P116 := s18Fm0101f1 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD114 hA115
              have T117 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P116 (s18exp 0 2 0)
                simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show (l2 * p - (κ 0 1)) * (l1) ^ 2 * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : (l2 * p - (κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
              have T118 : ((κ' 1 1)) = 0 := by
                have E := s18coeff_eq_zero P116 (s18exp 1 1 0)
                simp (config := {decide := true}) only [s18Fm0101f1K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
                exact (mul_eq_zero.mp (show (l2 * p - (κ 0 1)) * (l1) ^ 2 * ((κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz7 (by linear_combination (1) * h) : (l2 * p - (κ 0 1)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)))
              have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T112 + (-1) * (1) * T117 + (-1) * (-1) * T118)).resolve_left (one_ne_zero)
              have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T117 + (-1) * (1) * T118)).resolve_left (one_ne_zero)
              have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T112 + (-1) * (-1) * T113 + (-1) * (1) * T118)).resolve_left (one_ne_zero)
              have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T118)).resolve_left (one_ne_zero)
              left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
          · have hD119 : ∀ ℓ, s18Fm0001f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
              (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
              (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0001f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            have hA120 : s18Fm0001f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hz6 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0)) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0)) (by
              have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
              simp (config := {decide := true}) only [s18Fm0001f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              linear_combination (-1) * E - (-1) * (-l1 * l2 * m2 * p - 2 * l1 * m2 * (κ 0 0) - l1 * m2 * (κ 1 0)) * hz3)
            have P121 := s18Fm0001f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD119 hA120
            have T122 : ((κ' 0 0)) = 0 := by
              have E := s18coeff_eq_zero P121 (s18exp 2 1 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2) * (l2 * p + (κ 0 0)) * ((κ' 0 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 0 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hz6 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0))
            have T123 : ((κ' 1 0)) = 0 := by
              have E := s18coeff_eq_zero P121 (s18exp 1 2 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2) * (l2 * p + (κ 0 0)) * ((κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (-l2 * (κ' 1 0)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (fun h ↦ hz6 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0))
            have T124 : ((κ' 0 1)) = 0 := by
              have E := s18coeff_eq_zero P121 (s18exp 2 0 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2 * p + (κ 0 0)) * (l1) * ((κ' 0 1)) = 0 by linear_combination (-1) * E - (-1) * (-l1 * (κ' 0 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
            have T125 : ((κ' 1 0) + (κ' 1 1)) = 0 := by
              have E := s18coeff_eq_zero P121 (s18exp 0 2 0)
              simp (config := {decide := true}) only [s18Fm0001f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
              exact (mul_eq_zero.mp (show (l2 * p + (κ 0 0)) * (l1) * ((κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (l1 * (κ' 1 0) + l1 * (κ' 1 1)) * hz3)).resolve_left (mul_ne_zero (fun h ↦ hz6 (by linear_combination (1) * h) : (l2 * p + (κ 0 0)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
            have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T122)).resolve_left (one_ne_zero)
            have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T124)).resolve_left (one_ne_zero)
            have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T123)).resolve_left (one_ne_zero)
            have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T123 + (-1) * (-1) * T125)).resolve_left (one_ne_zero)
            left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
      · by_cases hz4 : ((κ 1 1)) = 0
        · have hD126 : ∀ ℓ, s18Fm0011f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA127 : s18Fm0011f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P128 := s18Fm0011f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD126 hA127
          have T129 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P128 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
          have hD130 : ∀ ℓ, s18Fm0100f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA131 : s18Fm0100f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P132 := s18Fm0100f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD130 hA131
          have T133 : (2 * (κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P132 (s18exp 2 1 0)
            simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * (2 * (κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E - (1) * (-l2 * (κ' 0 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T134 : ((κ' 0 0) + (κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P132 (s18exp 1 2 0)
            simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 0) + (κ' 1 0)) = 0 by linear_combination (-1) * E - (-1) * (l2 * (κ' 0 1) + l2 * (κ' 1 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have T135 : ((κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P132 (s18exp 2 0 1)
            simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) * ((κ' 0 1)) = 0 by linear_combination (1) * E - (1) * (l2 * (κ' 0 1)) * hz4)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T129 + (-1) * (1) * T135)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (-1) * T135)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (1) * T129 + (-1) * (-1) * T134 + (-1) * (-1) * T135)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (1) * T129 + (-1) * (-1) * T133 + (-1) * (1) * T134)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]
        · have hD136 : ∀ ℓ, s18Fm0010f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0010f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA137 : s18Fm0010f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hp (by linear_combination (1) * h) : (p) ≠ 0) (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (pow_ne_zero 2 (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))) (by
            have E := s18coeff_eq_zero h0 (s18exp 0 1 0)
            simp (config := {decide := true}) only [s18Fm0010f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P138 := s18Fm0010f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD136 hA137
          have T139 : ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P138 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0010f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 0) + (κ' 0 1) + (κ' 1 0) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD140 : ∀ ℓ, s18Fm0011f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0011f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA141 : s18Fm0011f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 1 1)
            simp (config := {decide := true}) only [s18Fm0011f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P142 := s18Fm0011f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD140 hA141
          have T143 : ((κ' 0 0) + (κ' 0 1)) = 0 := by
            have E := s18coeff_eq_zero P142 (s18exp 3 1 0)
            simp (config := {decide := true}) only [s18Fm0011f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 0)) * (l2) ^ 2 * ((κ' 0 0) + (κ' 0 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (pow_ne_zero 2 (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0)))
          have hD144 : ∀ ℓ, s18Fm0100f2D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f2D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (-1) * h)))
          have hA145 : s18Fm0100f2A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz2 (by linear_combination (1) * h) : ((κ 0 1)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0100f2A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P146 := s18Fm0100f2 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD144 hA145
          have T147 : ((κ' 0 1) + (κ' 1 1)) = 0 := by
            have E := s18coeff_eq_zero P146 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0100f2K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 0 1) + (κ' 1 1)) = 0 by linear_combination (1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hD148 : ∀ ℓ, s18Fm0100f3D ![0, l1, l2, -l2] ℓ ≠ 0 := s18forall4
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 0] (fun h ↦ (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 1, 0] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
            (t48ne_zero_of_eval ![0, 0, 1] (fun h ↦ (fun h ↦ hl2 (by linear_combination (1) * h) : (l2) ≠ 0) (by simp only [s18Fm0100f3D, Matrix.cons_val, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, map_zero, map_one] at h; linear_combination (1) * h)))
          have hA149 : s18Fm0100f3A ![0, l1, l2, -l2] ![m0, m1, m2, -m2] κ p ≠ 0 := fun h0 ↦ (mul_ne_zero (mul_ne_zero (fun h ↦ hz3 (by linear_combination (1) * h) : ((κ 1 0)) ≠ 0) (fun h ↦ hz1 (by linear_combination (1) * h) : ((κ 0 0)) ≠ 0)) (fun h ↦ hm2 (by linear_combination (1) * h) : (m2) ≠ 0)) (by
            have E := s18coeff_eq_zero h0 (s18exp 1 0 1)
            simp (config := {decide := true}) only [s18Fm0100f3A, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            linear_combination (1) * E)
          have P150 := s18Fm0100f3 (l := ![0, l1, l2, -l2]) (μ := ![m0, m1, m2, -m2]) hF hD148 hA149
          have T151 : ((κ' 1 0)) = 0 := by
            have E := s18coeff_eq_zero P150 (s18exp 0 2 0)
            simp (config := {decide := true}) only [s18Fm0100f3K0, s18coeff_add, s18coeff_mon, Matrix.cons_val, ite_true, ite_false, zero_add, add_zero] at E
            exact (mul_eq_zero.mp (show ((κ 1 1)) * (l1) * ((κ' 1 0)) = 0 by linear_combination (-1) * E)).resolve_left (mul_ne_zero (fun h ↦ hz4 (by linear_combination (1) * h) : ((κ 1 1)) ≠ 0) (fun h ↦ hl1 (by linear_combination (1) * h) : (l1) ≠ 0))
          have hq00 : κ' 0 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 0 = 0 by linear_combination (-1) * (-1) * T139 + (-1) * (1) * T147 + (-1) * (1) * T151)).resolve_left (one_ne_zero)
          have hq01 : κ' 0 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 0 1 = 0 by linear_combination (-1) * (1) * T139 + (-1) * (-1) * T143 + (-1) * (-1) * T147 + (-1) * (-1) * T151)).resolve_left (one_ne_zero)
          have hq10 : κ' 1 0 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 0 = 0 by linear_combination (-1) * (-1) * T151)).resolve_left (one_ne_zero)
          have hq11 : κ' 1 1 = 0 := (mul_eq_zero.mp (show 1 * κ' 1 1 = 0 by linear_combination (-1) * (-1) * T139 + (-1) * (1) * T143 + (-1) * (1) * T151)).resolve_left (one_ne_zero)
          left; funext i j; fin_cases i <;> fin_cases j <;> simp [hq00, hq01, hq10, hq11]

end

end IntegrableSystems.CubeType.O2ConjS1
