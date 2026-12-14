/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.SplitDetMobius

/-!
# Complementary binomials have the E2 escape

This is the algebraic closing step of the reviewed multiplicative case in
dossier §10.6. The reduction of an actual multiplicative frame to a binomial
is separate. No generic-agreement assumption is needed for this step.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotBinomial

open Function Finset MvPolynomial O2Direct ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- A squarefree monomial with a scalar coefficient. -/
def term (a : K) (S : Finset (Fin 8)) : MvPolynomial (Fin 8) K := C a * ∏ i ∈ S, X i

/-- Two squarefree monomials with complementary supports. -/
def rule (a b : K) (S : Finset (Fin 8)) : MvPolynomial (Fin 8) K := term a S + term b Sᶜ

/-- The coordinate Euler operator detects membership in the squarefree support. -/
theorem euler_term (a : K) (S : Finset (Fin 8)) (j : Fin 8) :
    X j * pderiv j (term a S) = if j ∈ S then term a S else 0 := by
  have hm : (∏ i ∈ S, (X i : MvPolynomial (Fin 8) K)) =
      monomial (Finsupp.indicator S (fun _ _ ↦ 1)) 1 := by
    simpa using (prod_X_pow (R := K) (fun _ : Fin 8 ↦ 1) S)
  have he := X_mul_pderiv_monomial (R := K)
    (i := j) (m := Finsupp.indicator S (fun _ _ ↦ 1)) (r := (1 : K))
  rw [← hm] at he
  unfold term
  rw [pderiv_C_mul, ← mul_assoc, mul_comm (X j) (C a), mul_assoc, he]
  by_cases hj : j ∈ S <;> simp [Finsupp.indicator_apply, hj]

/-- A mixed Euler operator detects membership of both selected coordinates. -/
theorem mixed_euler_term (a : K) (S : Finset (Fin 8)) {i j : Fin 8} (hij : i ≠ j) :
    X j * X i * pderiv j (pderiv i (term a S)) =
      if i ∈ S ∧ j ∈ S then term a S else 0 := by
  have h := congrArg (pderiv j) (euler_term a S i)
  simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne hij, mul_zero, add_zero] at h
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi] at h
    have h' := congrArg (fun z : MvPolynomial (Fin 8) K ↦ X j * z) h
    rw [euler_term] at h'
    simpa only [hi, true_and, mul_assoc] using h'
  · simp only [hi, ite_false, map_zero] at h
    have h' := congrArg (fun z : MvPolynomial (Fin 8) K ↦ X j * z) h
    simpa only [hi, false_and, ite_false, mul_zero, mul_assoc] using h'

/-- Every complementary binomial is multi-affine. -/
theorem polyMA_rule (a b : K) (S : Finset (Fin 8)) : PolyMA (rule a b S) := by
  have hd (c : K) (T : Finset (Fin 8)) (j : Fin 8) : (term c T).degreeOf j ≤ 1 := by
    apply (degreeOf_C_mul_le (∏ i ∈ T, X i) j c).trans
    apply (degreeOf_prod_le j T X).trans
    simp only [degreeOf_X]
    by_cases hj : j ∈ T <;> simp [eq_comm, hj]
  intro j
  exact (degreeOf_add_le j _ _).trans (max_le (hd a S j) (hd b Sᶜ j))

/-- The sign of a split determinant is positive for opposite monomial supports. -/
def sign (S : Finset (Fin 8)) (j : Fin 8) : K :=
  if (j ∈ S ↔ (7 : Fin 8) ∈ S) then -1 else 1

/-- The determinant signs square to one in every characteristic. -/
theorem sign_sq (S : Finset (Fin 8)) (j : Fin 8) : sign (K := K) S j ^ 2 = 1 := by
  unfold sign
  split_ifs <;> ring

/-- All weighted split determinants are the same product, up to an explicit sign. -/
theorem weighted_splitDet (a b : K) (S : Finset (Fin 8)) {j : Fin 8} (hj : j ≠ 7) :
    X j * X 7 * splitDet (rule a b S) j = C (sign S j) * term a S * term b Sᶜ := by
  have hUj := euler_term a S j
  have hVj := euler_term b Sᶜ j
  have hU7 := euler_term a S 7
  have hV7 := euler_term b Sᶜ 7
  have hUj7 := mixed_euler_term a S (Ne.symm hj)
  have hVj7 := mixed_euler_term b Sᶜ (Ne.symm hj)
  rw [splitDet_eq_pderiv_mul (polyMA_rule a b S) hj]
  have he : X j * X 7 * (pderiv 7 (rule a b S) * pderiv j (rule a b S) -
      rule a b S * pderiv j (pderiv 7 (rule a b S))) =
      (X 7 * pderiv 7 (term a S) + X 7 * pderiv 7 (term b Sᶜ)) *
        (X j * pderiv j (term a S) + X j * pderiv j (term b Sᶜ)) -
          (term a S + term b Sᶜ) * (X j * X 7 * pderiv j (pderiv 7 (term a S)) +
            X j * X 7 * pderiv j (pderiv 7 (term b Sᶜ))) := by
    simp only [rule, map_add]
    ring
  rw [he, hUj, hVj, hU7, hV7, hUj7, hVj7]
  by_cases hjs : j ∈ S <;> by_cases h7s : (7 : Fin 8) ∈ S <;>
    simp [sign, hjs, h7s] <;> ring

/-- The explicit coordinate ratio between any two split determinants of a complementary binomial. -/
theorem coordinate_ratio (a b : K) (S : Finset (Fin 8)) {i j : Fin 8}
    (hi : i ≠ 7) (hj : j ≠ 7) :
    splitDet (rule a b S) i * X i =
      C (sign S i * sign S j) * splitDet (rule a b S) j * X j := by
  have hi' := weighted_splitDet a b S hi
  have hj' := weighted_splitDet a b S hj
  have hs : C (sign S j) * C (sign S j) = (1 : MvPolynomial (Fin 8) K) := by
    rw [← map_mul, ← pow_two, sign_sq, map_one]
  apply mul_right_cancel₀ (X_ne_zero (7 : Fin 8))
  rw [map_mul]
  linear_combination hi' - C (sign S i) * C (sign S j) * hj' -
    C (sign S i) * term a S * term b Sᶜ * hs

/-- Every complementary binomial has the first E2 escape. -/
theorem escapeE2 (a b : K) (S : Finset (Fin 8)) : EscapeE2_12_24 (rule a b S) := by
  refine ⟨C (sign S 2 * sign S 4) * X 3, X 2, X_ne_zero _, ?_⟩
  simpa [face12LoMap, map_mul, mul_assoc, mul_left_comm] using
    (coordinate_ratio a b S (by decide : (2 : Fin 8) ≠ 7) (by decide : (4 : Fin 8) ≠ 7))

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotBinomial
