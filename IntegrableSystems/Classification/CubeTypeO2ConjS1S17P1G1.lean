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

set_option maxHeartbeats 4000000 in
/-- Pair (0,2) of lower faces with vanishing slope, face `1`, `c ≠ 0` (generic `λ`). -/
theorem p51_g02c [CharZero K] {a b c d : K} {κ κt : Fin 2 → Fin 2 → K}
    (h : SecondPairCons ![0, 0, a, b] κ ![0, 0, c, d] κt) (hl : (![0, 0, a, b] : Fin 4 → K) ≠ 0)
    (ha : a ≠ 0)
    (hb : b ≠ 0)
    (hab : a + b ≠ 0)
    (hc : c ≠ 0)
    (hδ : a * κ 0 1 - b * κ 0 0 ≠ 0 ∨ a * κ 1 1 - b * κ 1 0 ≠ 0)
    : ((C (κt 0 1) * X 3 + C (κt 0 1) * X 4 + C (κt 1 1) * X 4) : MvPolynomial (Fin 6) K) = 0 := by
  have hE := p51_poly h hl (![0, (X 0), (X 1), 0, (X 2), (C a * X 3 + C b * X 3 + C b * X 4), (C b * X 4), (-C a * X 4), (C a * X 3 + C b * X 4), (X 5), 0] : Fin 11 → MvPolynomial (Fin 6) K) 1
  have hF : ((C (κt 0 1) * X 3 + C (κt 0 1) * X 4 + C (κt 1 1) * X 4) * ((-1 : MvPolynomial (Fin 6) K) * ((X 4) * ((C c) * ((C a * C (κ 0 1) * X 0 - C a * C (κ 0 1) * X 2 - C a * C (κ 1 1) * X 2 - C b * C (κ 0 0) * X 0 + C b * C (κ 0 0) * X 2 + C b * C (κ 1 0) * X 2) * ((C a ^ 2 * X 3 + C a * C b * X 4 + C b * X 5) * ((X 3) ^ 2 * ((C a * X 3 - X 5) ^ 2 * ((C a * C (κ 0 1) * X 0 + C a * C (κ 1 1) * X 1 - C b * C (κ 0 0) * X 0 - C b * C (κ 1 0) * X 1) ^ 2 * ((C a + C b) ^ 3))))))))) : MvPolynomial (Fin 6) K) = 0 := by
    rw [← hE]
    simp only [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow, Matrix.cons_val, map_zero, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
    ring
  have hn0 : ((X 4) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 1, 0] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn1 : ((C c) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := c) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn2 : ((C a * C (κ 0 1) * X 0 - C a * C (κ 0 1) * X 2 - C a * C (κ 1 1) * X 2 - C b * C (κ 0 0) * X 0 + C b * C (κ 0 0) * X 2 + C b * C (κ 1 0) * X 2) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![1, 0, 0, 0, 0, 0] : Fin 6 → K) (![1, 0, 1, 0, 0, 0] : Fin 6 → K) (u := ((a * κ 0 1 - b * κ 0 0))) (v := -(((a * κ 1 1 - b * κ 1 0)))) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn3 : ((C a ^ 2 * X 3 + C a * C b * X 4 + C b * X 5) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K) (v := b) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn4 : ((X 3) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn5 : ((C a * X 3 - X 5) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K) (v := -(1)) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn6 : ((C a * C (κ 0 1) * X 0 + C a * C (κ 1 1) * X 1 - C b * C (κ 0 0) * X 0 - C b * C (κ 1 0) * X 1) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![1, 0, 0, 0, 0, 0] : Fin 6 → K) (![0, 1, 0, 0, 0, 0] : Fin 6 → K) (u := ((a * κ 0 1 - b * κ 0 0))) (v := ((a * κ 1 1 - b * κ 1 0))) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn7 : ((C a + C b) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := (a + b)) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  exact (mul_eq_zero.mp hF).resolve_right (mul_ne_zero (by norm_num) (mul_ne_zero hn0 (mul_ne_zero hn1 (mul_ne_zero hn2 (mul_ne_zero hn3 (mul_ne_zero (pow_ne_zero _ hn4) (mul_ne_zero (pow_ne_zero _ hn5) (mul_ne_zero (pow_ne_zero _ hn6) ((pow_ne_zero _ hn7))))))))))

set_option maxHeartbeats 4000000 in
/-- Pair (0,2), face `3`, `d ≠ 0` (generic `λ`). -/
theorem p51_g02d [CharZero K] {a b c d : K} {κ κt : Fin 2 → Fin 2 → K}
    (h : SecondPairCons ![0, 0, a, b] κ ![0, 0, c, d] κt) (hl : (![0, 0, a, b] : Fin 4 → K) ≠ 0)
    (ha : a ≠ 0)
    (hb : b ≠ 0)
    (hab : a + b ≠ 0)
    (hd : d ≠ 0)
    (hδ : a * κ 0 1 - b * κ 0 0 ≠ 0 ∨ a * κ 1 1 - b * κ 1 0 ≠ 0)
    : ((C (κt 0 1) * X 3 + C (κt 0 1) * X 4 + C (κt 1 1) * X 4) : MvPolynomial (Fin 6) K) = 0 := by
  have hE := p51_poly h hl (![0, (X 0), (X 1), 0, (X 2), (C a * X 3 + C b * X 3 + C b * X 4), (C b * X 4), (-C a * X 4), (C a * X 3 + C b * X 4), (X 5), 0] : Fin 11 → MvPolynomial (Fin 6) K) 3
  have hF : ((C (κt 0 1) * X 3 + C (κt 0 1) * X 4 + C (κt 1 1) * X 4) * ((-1 : MvPolynomial (Fin 6) K) * ((X 3) * ((C d) * ((C a * C (κ 0 1) * X 0 + C a * C (κ 1 1) * X 1 - C b * C (κ 0 0) * X 0 - C b * C (κ 1 0) * X 1) * ((C a ^ 2 * X 3 + C a * C b * X 4 + C b * X 5) * ((X 4) ^ 2 * ((C a * X 3 - X 5) ^ 2 * ((C a * C (κ 0 1) * X 0 - C a * C (κ 0 1) * X 2 - C a * C (κ 1 1) * X 2 - C b * C (κ 0 0) * X 0 + C b * C (κ 0 0) * X 2 + C b * C (κ 1 0) * X 2) ^ 2 * ((C a + C b) ^ 3))))))))) : MvPolynomial (Fin 6) K) = 0 := by
    rw [← hE]
    simp only [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow, Matrix.cons_val, map_zero, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
    ring
  have hn0 : ((X 3) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn1 : ((C d) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := d) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn2 : ((C a * C (κ 0 1) * X 0 + C a * C (κ 1 1) * X 1 - C b * C (κ 0 0) * X 0 - C b * C (κ 1 0) * X 1) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![1, 0, 0, 0, 0, 0] : Fin 6 → K) (![0, 1, 0, 0, 0, 0] : Fin 6 → K) (u := ((a * κ 0 1 - b * κ 0 0))) (v := ((a * κ 1 1 - b * κ 1 0))) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn3 : ((C a ^ 2 * X 3 + C a * C b * X 4 + C b * X 5) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K) (v := b) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn4 : ((X 4) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 1, 0] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn5 : ((C a * X 3 - X 5) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K) (v := -(1)) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn6 : ((C a * C (κ 0 1) * X 0 - C a * C (κ 0 1) * X 2 - C a * C (κ 1 1) * X 2 - C b * C (κ 0 0) * X 0 + C b * C (κ 0 0) * X 2 + C b * C (κ 1 0) * X 2) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![1, 0, 0, 0, 0, 0] : Fin 6 → K) (![1, 0, 1, 0, 0, 0] : Fin 6 → K) (u := ((a * κ 0 1 - b * κ 0 0))) (v := -(((a * κ 1 1 - b * κ 1 0)))) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn7 : ((C a + C b) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := (a + b)) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  exact (mul_eq_zero.mp hF).resolve_right (mul_ne_zero (by norm_num) (mul_ne_zero hn0 (mul_ne_zero hn1 (mul_ne_zero hn2 (mul_ne_zero hn3 (mul_ne_zero (pow_ne_zero _ hn4) (mul_ne_zero (pow_ne_zero _ hn5) (mul_ne_zero (pow_ne_zero _ hn6) ((pow_ne_zero _ hn7))))))))))


end

end IntegrableSystems.CubeType.O2ConjS1
