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
/-- Pair (1,2), face `1`, `d ≠ 0` (generic `λ`). -/
theorem p51_g12d [CharZero K] {a b c d : K} {κ κt : Fin 2 → Fin 2 → K}
    (h : SecondPairCons ![0, 0, a, b] κ ![0, 0, c, d] κt) (hl : (![0, 0, a, b] : Fin 4 → K) ≠ 0)
    (ha : a ≠ 0)
    (hb : b ≠ 0)
    (hab : a + b ≠ 0)
    (hd : d ≠ 0)
    (hδ : a * κ 0 1 - b * κ 0 0 ≠ 0 ∨ a * κ 1 1 - b * κ 1 0 ≠ 0)
    : ((C (κt 0 0) * X 3 + C (κt 1 0) * X 4) : MvPolynomial (Fin 6) K) = 0 := by
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hF : ((C (κt 0 0) * X 3 + C (κt 1 0) * X 4) * ((-1 : MvPolynomial (Fin 6) K) * ((X 4) * ((C d) * ((C b * X 3 - C b * X 4 + X 5) * ((C a) * ((C a * C (κ 0 1) * X 0 - C a * C (κ 0 1) * X 2 - C a * C (κ 1 1) * X 2 - C b * C (κ 0 0) * X 0 + C b * C (κ 0 0) * X 2 + C b * C (κ 1 0) * X 2) * ((X 3) ^ 2 * ((C a * X 3 - C a * X 4 + C b * X 4 - X 5) ^ 2 * ((C a * C (κ 0 1) * X 0 - C a * C (κ 0 1) * X 2 + C a * C (κ 1 1) * X 1 - C a * C (κ 1 1) * X 2 - C b * C (κ 0 0) * X 0 + C b * C (κ 0 0) * X 2 - C b * C (κ 1 0) * X 1 + C b * C (κ 1 0) * X 2) ^ 2 * ((C a + C b) ^ 3)))))))))) : MvPolynomial (Fin 6) K) = 0 := by
    refine MvPolynomial.funext fun v ↦ ?_
    rw [map_zero]
    set w : Fin 11 → K := fun i ↦ eval v ((![0, (X 0), (X 1), 0, (X 2), (C a * X 3 - C a * X 4 + C b * X 3), (C b * X 4), (-C a * X 4), (X 5), (C a * X 3 - C a * X 4), 0] : Fin 11 → MvPolynomial (Fin 6) K) i)
    have hE := c47E_eq_zero h hl w 1
    have hN0 : c47N ![0, 0, a, b] κ κt w 0 = -v 3*v 4*(a + b)^2*(κt 0 0*v 3 + κt 1 0*v 4)*(a*v 3 - a*v 4 + b*v 4 - v 5)*(a*κ 0 1*v 0 - a*κ 0 1*v 2 - a*κ 1 1*v 2 - b*κ 0 0*v 0 + b*κ 0 0*v 2 + b*κ 1 0*v 2)*(a*κ 0 1*v 0 - a*κ 0 1*v 2 + a*κ 1 1*v 1 - a*κ 1 1*v 2 - b*κ 0 0*v 0 + b*κ 0 0*v 2 - b*κ 1 0*v 1 + b*κ 1 0*v 2) := by
      simp only [w, c47N, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat,
        eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
      ring
    have hL0 : c47L ![0, 0, a, b] κ ![0, 0, c, d] w 0 = 0 := by
      simp only [w, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow,
        map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat,
        eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add]
      ring
    have hLj : c47L ![0, 0, a, b] κ ![0, 0, c, d] w 1 = a*d*v 3*(a + b)*(b*v 3 - b*v 4 + v 5)*(a*v 3 - a*v 4 + b*v 4 - v 5)*(a*κ 0 1*v 0 - a*κ 0 1*v 2 + a*κ 1 1*v 1 - a*κ 1 1*v 2 - b*κ 0 0*v 0 + b*κ 0 0*v 2 - b*κ 1 0*v 1 + b*κ 1 0*v 2) := by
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
  have hn1 : ((C d) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := d) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn2 : ((C b * X 3 - C b * X 4 + X 5) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn3 : ((C a) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := a) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn4 : ((C a * C (κ 0 1) * X 0 - C a * C (κ 0 1) * X 2 - C a * C (κ 1 1) * X 2 - C b * C (κ 0 0) * X 0 + C b * C (κ 0 0) * X 2 + C b * C (κ 1 0) * X 2) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![1, 0, 0, 0, 0, 0] : Fin 6 → K) (![1, 0, 1, 0, 0, 0] : Fin 6 → K) (u := ((a * κ 0 1 - b * κ 0 0))) (v := -(((a * κ 1 1 - b * κ 1 0)))) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn5 : ((X 3) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 1, 0, 0] : Fin 6 → K) (v := 1) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn6 : ((C a * X 3 - C a * X 4 + C b * X 4 - X 5) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 1] : Fin 6 → K) (v := -(1)) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  have hn7 : ((C a * C (κ 0 1) * X 0 - C a * C (κ 0 1) * X 2 + C a * C (κ 1 1) * X 1 - C a * C (κ 1 1) * X 2 - C b * C (κ 0 0) * X 0 + C b * C (κ 0 0) * X 2 - C b * C (κ 1 0) * X 1 + C b * C (κ 1 0) * X 2) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval₂ (![0, 1, 1, 0, 0, 0] : Fin 6 → K) (![0, 1, 0, 0, 0, 0] : Fin 6 → K) (u := -(((a * κ 0 1 - b * κ 0 0)))) (v := ((a * κ 1 1 - b * κ 1 0))) ?_ ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rcases hδ with h0 | h0
      · left; p51nz
      · right; p51nz
  have hn8 : ((C a + C b) : MvPolynomial (Fin 6) K) ≠ 0 := by
    refine p51_ne_of_eval (![0, 0, 0, 0, 0, 0] : Fin 6 → K) (v := (a + b)) ?_ ?_
    · simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, eval_X, eval_C, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · p51nz
  exact (mul_eq_zero.mp hF).resolve_right (mul_ne_zero (by norm_num) (mul_ne_zero hn0 (mul_ne_zero hn1 (mul_ne_zero hn2 (mul_ne_zero hn3 (mul_ne_zero hn4 (mul_ne_zero (pow_ne_zero _ hn5) (mul_ne_zero (pow_ne_zero _ hn6) (mul_ne_zero (pow_ne_zero _ hn7) ((pow_ne_zero _ hn8)))))))))))

end

end IntegrableSystems.CubeType.O2ConjS1
