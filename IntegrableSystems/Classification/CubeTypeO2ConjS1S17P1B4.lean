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
/-- `B₄` (`λ = b·Δ′₂`): pair (0,2), face `3`. -/
theorem p51_b4_02 [CharZero K] {a b c d : K} {κ κt : Fin 2 → Fin 2 → K}
    (h : SecondPairCons ![0, 0, 0, b] κ ![0, 0, 0, d] κt) (hl : (![0, 0, 0, b] : Fin 4 → K) ≠ 0)
    (hb : b ≠ 0)
    (hd : d ≠ 0)
    (hδ : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0)
    : ((C (κt 0 1) * X 3 + C (κt 0 1) * X 4 + C (κt 1 1) * X 4) : MvPolynomial (Fin 6) K) = 0 := by
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hF : ((C (κt 0 1) * X 3 + C (κt 0 1) * X 4 + C (κt 1 1) * X 4) * ((X 3) * ((C (κ 0 0) * X 0 + C (κ 1 0) * X 1) * ((C d) * ((X 4) ^ 2 * ((C (κ 0 0) * X 0 - C (κ 0 0) * X 2 - C (κ 1 0) * X 2) ^ 2 * ((X 5) ^ 3 * ((C b) ^ 7))))))) : MvPolynomial (Fin 6) K) = 0 := by
    refine MvPolynomial.funext fun v ↦ ?_
    rw [map_zero]
    set w : Fin 11 → K := fun i ↦ eval v ((![0, (X 0), (X 1), 0, (X 2), (C b * X 3 + C b * X 4), (C b * X 4), 0, (C b * X 4), (X 5), 0] : Fin 11 → MvPolynomial (Fin 6) K) i)
    have hE := c47E_eq_zero h hl w 3
    have hN0 : c47N ![0, 0, 0, b] κ κt w 0 = b^4*v 3*v 4*v 5*(κ 0 0*v 0 + κ 1 0*v 1)*(κ 0 0*v 0 - κ 0 0*v 2 - κ 1 0*v 2)*(κt 0 1*v 3 + κt 0 1*v 4 + κt 1 1*v 4) := by
      simp only [w, c47N, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat,
        eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
      ring
    have hL0 : c47L ![0, 0, 0, b] κ ![0, 0, 0, d] w 0 = 0 := by
      simp only [w, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat,
        eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
      ring
    have hLj : c47L ![0, 0, 0, b] κ ![0, 0, 0, d] w 3 = b^3*d*v 4*v 5^2*(κ 0 0*v 0 - κ 0 0*v 2 - κ 1 0*v 2) := by
      simp only [w, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat,
        eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
      ring
    rw [c47E, hN0, hL0, hLj] at hE
    by_contra hne
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat,
      eval_X, eval_C, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, ne_eq,
      not_false_eq_true, not_or, neg_eq_zero, one_ne_zero, false_or, or_false] at hne
    simp only [mul_zero, zero_mul, sub_zero, zero_sub, neg_eq_zero, mul_eq_zero,
      pow_eq_zero_iff, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, one_ne_zero,
      false_or, or_false] at hE
    revert hE
    have hstep : ∀ {P Q : Prop}, (P → False) → (Q → False) → (P ∨ Q → False) :=
      fun hp hq h ↦ h.elim hp hq
    repeat (any_goals apply hstep)
    all_goals
      intro hz
      repeat (obtain ⟨hn, hne⟩ := hne; first | exact hn (by linear_combination hz) | exact hn (by linear_combination -hz) | clear hn)
      try (first | exact hne (by linear_combination hz) | exact hne (by linear_combination -hz))
  have hn0 : ((X 3) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn1 : ((C (κ 0 0) * X 0 + C (κ 1 0) * X 1) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![1, 0, 0, 0, 0, 0] : Fin 6 → K) (![0, 1, 0, 0, 0, 0] : Fin 6 → K) (u := ((κ 0 0))) (v := ((κ 1 0))) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn2 : ((C d) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := d) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn3 : ((X 4) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 1, 0] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn4 : ((C (κ 0 0) * X 0 - C (κ 0 0) * X 2 - C (κ 1 0) * X 2) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![1, 0, 0, 0, 0, 0] : Fin 6 → K) (![1, 0, 1, 0, 0, 0] : Fin 6 → K) (u := ((κ 0 0))) (v := -(((κ 1 0)))) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn5 : ((X 5) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn6 : ((C b) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := b) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  exact (mul_eq_zero.mp hF).resolve_right (mul_ne_zero hn0 (mul_ne_zero hn1 (mul_ne_zero hn2 (mul_ne_zero (pow_ne_zero _ hn3) (mul_ne_zero (pow_ne_zero _ hn4) (mul_ne_zero (pow_ne_zero _ hn5) ((pow_ne_zero _ hn6))))))))

set_option maxHeartbeats 4000000 in
/-- `B₄`: pair (0,3), face `3`, with `κ̃₀₁ = κ̃₁₁ = 0`. -/
theorem p51_b4_03 [CharZero K] {a b c d : K} {κ κt : Fin 2 → Fin 2 → K}
    (h : SecondPairCons ![0, 0, 0, b] κ ![0, 0, 0, d] κt) (hl : (![0, 0, 0, b] : Fin 4 → K) ≠ 0)
    (ht01 : κt 0 1 = 0)
    (ht11 : κt 1 1 = 0)
    (hb : b ≠ 0)
    (hd : d ≠ 0)
    (hδ : κ 0 0 ≠ 0 ∨ κ 1 0 ≠ 0)
    : ((C b * C (κt 0 0) * X 3 + C b * C (κt 0 0) * X 4 + C b * C (κt 1 0) * X 4 - C (κt 0 0) * X 5 - C (κt 1 0) * X 5) : MvPolynomial (Fin 6) K) = 0 := by
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hF : ((C b * C (κt 0 0) * X 3 + C b * C (κt 0 0) * X 4 + C b * C (κt 1 0) * X 4 - C (κt 0 0) * X 5 - C (κt 1 0) * X 5) * ((X 4) * ((X 3) * ((C (κ 0 0) * X 1 - C (κ 0 0) * X 2 - C (κ 1 0) * X 2) * ((C (κ 0 0) * X 0 + C (κ 1 0) * X 1) * ((C d) * ((C b * C (κ 0 0) * X 0 * X 3 + C b * C (κ 0 0) * X 0 * X 4 - C b * C (κ 0 0) * X 2 * X 3 - C b * C (κ 0 0) * X 2 * X 4 + C b * C (κ 1 0) * X 1 * X 3 + C b * C (κ 1 0) * X 1 * X 4 - C b * C (κ 1 0) * X 2 * X 3 - C b * C (κ 1 0) * X 2 * X 4 + C (κ 0 1) * X 0 * X 5 - C (κ 0 1) * X 2 * X 5 + C (κ 1 1) * X 1 * X 5 - C (κ 1 1) * X 2 * X 5) * ((X 5) ^ 3 * ((C b) ^ 5)))))))) : MvPolynomial (Fin 6) K) = 0 := by
    refine MvPolynomial.funext fun v ↦ ?_
    rw [map_zero]
    set w : Fin 11 → K := fun i ↦ eval v ((![0, (X 0), (X 1), 0, (X 2), (C b * X 3 + C b * X 4), (C b * X 4), (X 5), (C b * X 4), 0, 0] : Fin 11 → MvPolynomial (Fin 6) K) i)
    have hE := c47E_eq_zero h hl w 3
    have hN0 : c47N ![0, 0, 0, b] κ κt w 0 = b^2*v 3*v 5*(κ 0 0*v 0 + κ 1 0*v 1)*(b*κt 0 0*v 3 + b*κt 0 0*v 4 + b*κt 1 0*v 4 - κt 0 0*v 5 - κt 1 0*v 5)*(b*κ 0 0*v 0*v 3 + b*κ 0 0*v 0*v 4 - b*κ 0 0*v 2*v 3 - b*κ 0 0*v 2*v 4 + b*κ 1 0*v 1*v 3 + b*κ 1 0*v 1*v 4 - b*κ 1 0*v 2*v 3 - b*κ 1 0*v 2*v 4 + κ 0 1*v 0*v 5 - κ 0 1*v 2*v 5 + κ 1 1*v 1*v 5 - κ 1 1*v 2*v 5) := by
      simp only [ht01, ht11, w, c47N, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat,
        eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
      ring
    have hL0 : c47L ![0, 0, 0, b] κ ![0, 0, 0, d] w 0 = 0 := by
      simp only [w, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat,
        eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
      ring
    have hLj : c47L ![0, 0, 0, b] κ ![0, 0, 0, d] w 3 = b^3*d*v 4*v 5^2*(κ 0 0*v 1 - κ 0 0*v 2 - κ 1 0*v 2) := by
      simp only [w, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat,
        eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
      ring
    rw [c47E, hN0, hL0, hLj] at hE
    by_contra hne
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat,
      eval_X, eval_C, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, ne_eq,
      not_false_eq_true, not_or, neg_eq_zero, one_ne_zero, false_or, or_false] at hne
    simp only [mul_zero, zero_mul, sub_zero, zero_sub, neg_eq_zero, mul_eq_zero,
      pow_eq_zero_iff, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, one_ne_zero,
      false_or, or_false] at hE
    revert hE
    have hstep : ∀ {P Q : Prop}, (P → False) → (Q → False) → (P ∨ Q → False) :=
      fun hp hq h ↦ h.elim hp hq
    repeat (any_goals apply hstep)
    all_goals
      intro hz
      repeat (obtain ⟨hn, hne⟩ := hne; first | exact hn (by linear_combination hz) | exact hn (by linear_combination -hz) | clear hn)
      try (first | exact hne (by linear_combination hz) | exact hne (by linear_combination -hz))
  have hn0 : ((X 4) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 1, 0] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn1 : ((X 3) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn2 : ((C (κ 0 0) * X 1 - C (κ 0 0) * X 2 - C (κ 1 0) * X 2) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![0, 1, 0, 0, 0, 0] : Fin 6 → K) (![0, 1, 1, 0, 0, 0] : Fin 6 → K) (u := ((κ 0 0))) (v := -(((κ 1 0)))) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn3 : ((C (κ 0 0) * X 0 + C (κ 1 0) * X 1) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![1, 0, 0, 0, 0, 0] : Fin 6 → K) (![0, 1, 0, 0, 0, 0] : Fin 6 → K) (u := ((κ 0 0))) (v := ((κ 1 0))) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn4 : ((C d) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := d) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn5 : ((C b * C (κ 0 0) * X 0 * X 3 + C b * C (κ 0 0) * X 0 * X 4 - C b * C (κ 0 0) * X 2 * X 3 - C b * C (κ 0 0) * X 2 * X 4 + C b * C (κ 1 0) * X 1 * X 3 + C b * C (κ 1 0) * X 1 * X 4 - C b * C (κ 1 0) * X 2 * X 3 - C b * C (κ 1 0) * X 2 * X 4 + C (κ 0 1) * X 0 * X 5 - C (κ 0 1) * X 2 * X 5 + C (κ 1 1) * X 1 * X 5 - C (κ 1 1) * X 2 * X 5) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![0, 1, 1, 0, 1, 0] : Fin 6 → K) (![0, 1, 0, 0, 1, 0] : Fin 6 → K) (u := -(((κ 0 0)) * b)) (v := ((κ 1 0)) * b) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn6 : ((X 5) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn7 : ((C b) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := b) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  exact (mul_eq_zero.mp hF).resolve_right (mul_ne_zero hn0 (mul_ne_zero hn1 (mul_ne_zero hn2 (mul_ne_zero hn3 (mul_ne_zero hn4 (mul_ne_zero hn5 (mul_ne_zero (pow_ne_zero _ hn6) ((pow_ne_zero _ hn7)))))))))

end

end IntegrableSystems.CubeType.O2ConjS1
