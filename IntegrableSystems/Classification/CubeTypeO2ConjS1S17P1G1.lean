module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17P1Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 800000 in
/-- Pair (0,2) of lower faces with vanishing slope, face `1`, `c ≠ 0` (generic `λ`). -/
theorem p51_g02c [CharZero K] {a b c d : K} {κ κt : Fin 2 → Fin 2 → K}
    (h : SecondPairCons ![0, 0, a, b] κ ![0, 0, c, d] κt) (hl : (![0, 0, a, b] : Fin 4 → K) ≠ 0)
    (ha : a ≠ 0)
    (hb : b ≠ 0)
    (hab : a + b ≠ 0)
    (hc : c ≠ 0)
    (hδ : a * κ 0 1 - b * κ 0 0 ≠ 0 ∨ a * κ 1 1 - b * κ 1 0 ≠ 0)
    : ((C (κt 0 1) * X 3 + C (κt 0 1) * X 4 + C (κt 1 1) * X 4) : MvPolynomial (Fin 6) K) = 0 := by
  have hlin : 2 * κt 0 1 + κt 1 1 = 0 ∧ 3 * κt 0 1 + κt 1 1 = 0 := by
    by_cases hδ0 : a * κ 0 1 - b * κ 0 0 = 0
    · have hδ1 : a * κ 1 1 - b * κ 1 0 ≠ 0 := hδ.resolve_left (not_not.mpr hδ0)
      have hA := c47E_eq_zero h hl ![0, 0, 1, 0, 1, a + 2 * b, b, -a, a + b, 0, 0] 1
      have hB := c47E_eq_zero h hl ![0, 0, 1, 0, 1, 2 * a + 3 * b, b, -a, 2 * a + b, a, 0] 1
      have hA' : (2 * κt 0 1 + κt 1 1) * c * a ^ 3 * (a + b) ^ 4 *
          ((a * κ 0 1 - b * κ 0 0) + (a * κ 1 1 - b * κ 1 0)) * (a * κ 1 1 - b * κ 1 0) ^ 2 = 0 := by
        rw [← hA]
        simp only [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow, Matrix.cons_val]
        ring
      have hB' : 8 * (3 * κt 0 1 + κt 1 1) * c * a ^ 3 * (a + b) ^ 4 *
          ((a * κ 0 1 - b * κ 0 0) + (a * κ 1 1 - b * κ 1 0)) * (a * κ 1 1 - b * κ 1 0) ^ 2 = 0 := by
        rw [← hB]
        simp only [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow, Matrix.cons_val]
        ring
      rw [hδ0, zero_add] at hA' hB'
      have h8 : (8 : K) ≠ 0 := by norm_num
      have hnz : c * a ^ 3 * (a + b) ^ 4 * (a * κ 1 1 - b * κ 1 0) ^ 3 ≠ 0 := by
        repeat (first | apply mul_ne_zero | apply pow_ne_zero | assumption)
      constructor
      · have : (2 * κt 0 1 + κt 1 1) * (c * a ^ 3 * (a + b) ^ 4 * (a * κ 1 1 - b * κ 1 0) ^ 3) = 0 := by
          linear_combination hA'
        exact (mul_eq_zero.mp this).resolve_right hnz
      · have : (8 * (3 * κt 0 1 + κt 1 1)) * (c * a ^ 3 * (a + b) ^ 4 * (a * κ 1 1 - b * κ 1 0) ^ 3) = 0 := by
          linear_combination hB'
        exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hnz)).resolve_left h8
    · have hA := c47E_eq_zero h hl ![0, 1, 0, 0, 0, a + 2 * b, b, -a, a + b, 0, 0] 1
      have hB := c47E_eq_zero h hl ![0, 1, 0, 0, 0, 2 * a + 3 * b, b, -a, 2 * a + b, a, 0] 1
      have hA' : -(2 * κt 0 1 + κt 1 1) * c * a ^ 3 * (a + b) ^ 4 * (a * κ 0 1 - b * κ 0 0) ^ 3 = 0 := by
        rw [← hA]
        simp only [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow, Matrix.cons_val]
        ring
      have hB' : -8 * (3 * κt 0 1 + κt 1 1) * c * a ^ 3 * (a + b) ^ 4 * (a * κ 0 1 - b * κ 0 0) ^ 3 = 0 := by
        rw [← hB]
        simp only [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow, Matrix.cons_val]
        ring
      have h8 : (-8 : K) ≠ 0 := by norm_num
      have hnz : c * a ^ 3 * (a + b) ^ 4 * (a * κ 0 1 - b * κ 0 0) ^ 3 ≠ 0 := by
        repeat (first | apply mul_ne_zero | apply pow_ne_zero | assumption)
      constructor
      · have h1 : -(2 * κt 0 1 + κt 1 1) = 0 := by
          have : -(2 * κt 0 1 + κt 1 1) * (c * a ^ 3 * (a + b) ^ 4 * (a * κ 0 1 - b * κ 0 0) ^ 3) = 0 := by
            linear_combination hA'
          exact (mul_eq_zero.mp this).resolve_right hnz
        linear_combination -h1
      · have : (-8 * (3 * κt 0 1 + κt 1 1)) * (c * a ^ 3 * (a + b) ^ 4 * (a * κ 0 1 - b * κ 0 0) ^ 3) = 0 := by
          linear_combination hB'
        exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hnz)).resolve_left h8
  have h0 : κt 0 1 = 0 := by linear_combination hlin.2 - hlin.1
  have h1 : κt 1 1 = 0 := by linear_combination hlin.1 - 2 * h0
  rw [h0, h1]
  simp

set_option maxHeartbeats 800000 in
/-- Pair (0,2), face `3`, `d ≠ 0` (generic `λ`). -/
theorem p51_g02d [CharZero K] {a b c d : K} {κ κt : Fin 2 → Fin 2 → K}
    (h : SecondPairCons ![0, 0, a, b] κ ![0, 0, c, d] κt) (hl : (![0, 0, a, b] : Fin 4 → K) ≠ 0)
    (ha : a ≠ 0)
    (hb : b ≠ 0)
    (hab : a + b ≠ 0)
    (hd : d ≠ 0)
    (hδ : a * κ 0 1 - b * κ 0 0 ≠ 0 ∨ a * κ 1 1 - b * κ 1 0 ≠ 0)
    : ((C (κt 0 1) * X 3 + C (κt 0 1) * X 4 + C (κt 1 1) * X 4) : MvPolynomial (Fin 6) K) = 0 := by
  have hlin : 2 * κt 0 1 + κt 1 1 = 0 ∧ 3 * κt 0 1 + κt 1 1 = 0 := by
    by_cases hδ0 : a * κ 0 1 - b * κ 0 0 = 0
    · have hδ1 : a * κ 1 1 - b * κ 1 0 ≠ 0 := hδ.resolve_left (not_not.mpr hδ0)
      have hA := c47E_eq_zero h hl ![0, 0, 1, 0, 1, a + 2 * b, b, -a, a + b, 0, 0] 3
      have hB := c47E_eq_zero h hl ![0, 0, 1, 0, 1, 2 * a + 3 * b, b, -a, 2 * a + b, a, 0] 3
      have hA' : -(2 * κt 0 1 + κt 1 1) * d * a ^ 3 * (a + b) ^ 4 *
          (a * κ 1 1 - b * κ 1 0) * ((a * κ 0 1 - b * κ 0 0) + (a * κ 1 1 - b * κ 1 0)) ^ 2 = 0 := by
        rw [← hA]
        simp only [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow, Matrix.cons_val]
        ring
      have hB' : -4 * (3 * κt 0 1 + κt 1 1) * d * a ^ 3 * (a + b) ^ 4 *
          (a * κ 1 1 - b * κ 1 0) * ((a * κ 0 1 - b * κ 0 0) + (a * κ 1 1 - b * κ 1 0)) ^ 2 = 0 := by
        rw [← hB]
        simp only [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow, Matrix.cons_val]
        ring
      rw [hδ0, zero_add] at hA' hB'
      have h4 : (-4 : K) ≠ 0 := by norm_num
      have hnz : d * a ^ 3 * (a + b) ^ 4 * (a * κ 1 1 - b * κ 1 0) ^ 3 ≠ 0 := by
        repeat (first | apply mul_ne_zero | apply pow_ne_zero | assumption)
      constructor
      · have h1 : -(2 * κt 0 1 + κt 1 1) = 0 := by
          have : -(2 * κt 0 1 + κt 1 1) * (d * a ^ 3 * (a + b) ^ 4 * (a * κ 1 1 - b * κ 1 0) ^ 3) = 0 := by
            linear_combination hA'
          exact (mul_eq_zero.mp this).resolve_right hnz
        linear_combination -h1
      · have : (-4 * (3 * κt 0 1 + κt 1 1)) * (d * a ^ 3 * (a + b) ^ 4 * (a * κ 1 1 - b * κ 1 0) ^ 3) = 0 := by
          linear_combination hB'
        exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hnz)).resolve_left h4
    · have hA := c47E_eq_zero h hl ![0, 1, 0, 0, 0, a + 2 * b, b, -a, a + b, 0, 0] 3
      have hB := c47E_eq_zero h hl ![0, 1, 0, 0, 0, 2 * a + 3 * b, b, -a, 2 * a + b, a, 0] 3
      have hA' : -(2 * κt 0 1 + κt 1 1) * d * a ^ 3 * (a + b) ^ 4 * (a * κ 0 1 - b * κ 0 0) ^ 3 = 0 := by
        rw [← hA]
        simp only [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow, Matrix.cons_val]
        ring
      have hB' : -4 * (3 * κt 0 1 + κt 1 1) * d * a ^ 3 * (a + b) ^ 4 * (a * κ 0 1 - b * κ 0 0) ^ 3 = 0 := by
        rw [← hB]
        simp only [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow, Matrix.cons_val]
        ring
      have h4 : (-4 : K) ≠ 0 := by norm_num
      have hnz : d * a ^ 3 * (a + b) ^ 4 * (a * κ 0 1 - b * κ 0 0) ^ 3 ≠ 0 := by
        repeat (first | apply mul_ne_zero | apply pow_ne_zero | assumption)
      constructor
      · have h1 : -(2 * κt 0 1 + κt 1 1) = 0 := by
          have : -(2 * κt 0 1 + κt 1 1) * (d * a ^ 3 * (a + b) ^ 4 * (a * κ 0 1 - b * κ 0 0) ^ 3) = 0 := by
            linear_combination hA'
          exact (mul_eq_zero.mp this).resolve_right hnz
        linear_combination -h1
      · have : (-4 * (3 * κt 0 1 + κt 1 1)) * (d * a ^ 3 * (a + b) ^ 4 * (a * κ 0 1 - b * κ 0 0) ^ 3) = 0 := by
          linear_combination hB'
        exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hnz)).resolve_left h4
  have h0 : κt 0 1 = 0 := by linear_combination hlin.2 - hlin.1
  have h1 : κt 1 1 = 0 := by linear_combination hlin.1 - 2 * h0
  rw [h0, h1]
  simp


end

end IntegrableSystems.CubeType.O2ConjS1
