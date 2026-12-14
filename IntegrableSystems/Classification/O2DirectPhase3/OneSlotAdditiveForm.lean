/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAdditivePair
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPolynomial

/-!
# The polynomial representation in the additive infinity frame

The actual pair lemma supplies a polynomial affine in slots 4,5,6 whose
three coefficients are parallel forms in slot 7. This module extracts all
coefficients in the four base variables. The GA pole argument that removes
the common output-dependent factor is a separate next step.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditiveForm

open Function Finset MvPolynomial O2Direct ParityPencil OneSlotNormalized OneSlotAdditivePair

noncomputable section

variable {K : Type*} [Field K]

/-- The three double-index slots. -/
def high : Fin 3 → Fin 8 := ![4, 5, 6]

/-- A base-polynomial affine form in the output variable. -/
def coefficient (A B : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 8) K :=
  rename baseSlots A * X 7 + rename baseSlots B

/-- General polynomial affine in slots 4,5,6, with coefficients affine in slot 7. -/
def rule (F1 F0 : MvPolynomial (Fin 4) K) (A B : Fin 3 → MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 8) K := coefficient F1 F0 + ∑ i, coefficient (A i) (B i) * X (high i)

/-- Base polynomials have no high-coordinate derivative. -/
theorem pderiv_base (i : Fin 8) (hi : 4 ≤ i) (F : MvPolynomial (Fin 4) K) :
    pderiv i (rename baseSlots F) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename baseSlots F h)
  have hb : baseSlots s < 4 := by fin_cases s <;> decide
  exact (ne_of_lt (hb.trans_le hi)) hs

/-- The output derivative of a coefficient form is its base slope. -/
theorem pderiv_coefficient_seven (A B : MvPolynomial (Fin 4) K) :
    pderiv 7 (coefficient A B) = rename baseSlots A := by
  simp [coefficient, Derivation.leibniz, smul_eq_mul, pderiv_base 7 (by decide)]

/-- The three non-output high derivatives of a coefficient form vanish. -/
theorem pderiv_coefficient_high (A B : MvPolynomial (Fin 4) K) (i : Fin 3) :
    pderiv (high i) (coefficient A B) = 0 := by
  have hi4 : 4 ≤ high i := by fin_cases i <;> decide
  have hi7 : (7 : Fin 8) ≠ high i := by fin_cases i <;> decide
  simp [coefficient, Derivation.leibniz, smul_eq_mul, pderiv_base _ hi4,
    pderiv_X_of_ne hi7]

/-- Differentiation in a high slot recovers its coefficient form. -/
theorem pderiv_rule_high (F1 F0 : MvPolynomial (Fin 4) K)
    (A B : Fin 3 → MvPolynomial (Fin 4) K) (i : Fin 3) :
    pderiv (high i) (rule F1 F0 A B) = coefficient (A i) (B i) := by
  simp only [rule, map_add, map_sum, Derivation.leibniz, smul_eq_mul,
    pderiv_coefficient_high, mul_zero, zero_add]
  fin_cases i <;> simp [high, Fin.sum_univ_three, pderiv_X]

/-- The output slope retains the three affine high-coordinate terms. -/
theorem pderiv_rule_seven (F1 F0 : MvPolynomial (Fin 4) K)
    (A B : Fin 3 → MvPolynomial (Fin 4) K) :
    pderiv 7 (rule F1 F0 A B) =
      rename baseSlots F1 + ∑ i, rename baseSlots (A i) * X (high i) := by
  have hi : ∀ i, high i ≠ (7 : Fin 8) := by decide
  simp only [rule, map_add, map_sum, Derivation.leibniz, smul_eq_mul,
    pderiv_coefficient_seven, pderiv_X_of_ne (hi _), zero_mul, zero_add, mul_comm]

/-- A polynomial free of 4,5,6 and affine in 7 has two base coefficients. -/
theorem exists_coefficient {Q : MvPolynomial (Fin 8) K} (h7 : Q.degreeOf 7 ≤ 1)
    (hfree : ∀ i : Fin 3, high i ∉ Q.vars) :
    ∃ A B : MvPolynomial (Fin 4) K, Q = coefficient A B := by
  have hcases : ∀ j : Fin 8, 4 ≤ j → j = 7 ∨ ∃ i, high i = j := by decide
  obtain ⟨A, hA⟩ := OneSlotPolynomial.exists_base_of_no_high_vars
    (P := pderiv 7 Q) (fun j hj ↦ by
      rcases hcases j hj with rfl | ⟨i, rfl⟩
      · exact notMem_vars_pderiv_of_deg_le_one h7
      · exact fun h ↦ hfree i (vars_pderiv_subset 7 Q h))
  obtain ⟨B, hB⟩ := OneSlotPolynomial.exists_base_of_no_high_vars
    (P := evalVarZero 7 Q) (fun j hj ↦ by
      rcases hcases j hj with rfl | ⟨i, rfl⟩
      · exact notMem_vars_evalVarZero 7 Q
      · exact fun h ↦ hfree i (vars_evalVarZero_subset 7 Q h))
  refine ⟨A, B, ?_⟩
  rw [coefficient, hA, hB]
  exact eq_pderiv_mul_X_add_of_deg_le_one h7

/-- Vanishing mixed high derivatives gives the full base-coefficient representation. -/
theorem exists_rule_of_mixed_zero [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hmix : ∀ i j : Fin 3, pderiv (high i) (pderiv (high j) P) = 0) :
    ∃ F1 F0 : MvPolynomial (Fin 4) K, ∃ A B : Fin 3 → MvPolynomial (Fin 4) K,
      P = rule F1 F0 A B := by
  let V := fun i : Fin 3 ↦ pderiv (high i) P
  have hVfree : ∀ i j, high j ∉ (V i).vars := fun i j ↦
    notMem_vars_of_pderiv_eq_zero (hmix j i)
  have hV7 : ∀ i, (V i).degreeOf 7 ≤ 1 := fun i ↦
    (degreeOf_pderiv_le_self (high i) 7 P).trans (hMA 7)
  choose A B hAB using fun i ↦ exists_coefficient (hV7 i) (hVfree i)
  let S := ∑ i, V i * X (high i)
  let R := P - S
  have hdS : ∀ i : Fin 3, pderiv (high i) S = V i := by
    intro i
    have hvd : ∀ j, pderiv (high i) (V j) = 0 := fun j ↦ hmix i j
    simp only [S, map_sum, Derivation.leibniz, smul_eq_mul, hvd]
    fin_cases i <;> simp [high, Fin.sum_univ_three, pderiv_X]
  have hRfree : ∀ i : Fin 3, high i ∉ R.vars := by
    intro i
    apply notMem_vars_of_pderiv_eq_zero
    change pderiv (high i) (P - S) = 0
    rw [map_sub, hdS]
    exact sub_self _
  have hR7 : R.degreeOf 7 ≤ 1 := by
    apply (degreeOf_sub_le 7 P S).trans
    apply max_le (hMA 7)
    apply (degreeOf_sum_le 7 univ (fun i ↦ V i * X (high i))).trans
    apply Finset.sup_le
    intro i _
    apply (degreeOf_mul_le 7 (V i) (X (high i))).trans
    have hi7 : (7 : Fin 8) ≠ high i := by fin_cases i <;> decide
    rw [degreeOf_X_of_ne hi7]
    simpa using hV7 i
  obtain ⟨F1, F0, hF⟩ := exists_coefficient hR7 hRfree
  refine ⟨F1, F0, A, B, ?_⟩
  have hS : S = ∑ i, coefficient (A i) (B i) * X (high i) := by
    dsimp only [S]
    simp only [hAB]
  change P - S = coefficient F1 F0 at hF
  rw [rule, ← hS]
  linear_combination hF

/-- The output Wronskian of coefficient forms is their base coefficient determinant. -/
theorem wronskian_coefficient (A B C D : MvPolynomial (Fin 4) K) :
    wronskian (coefficient A B) (coefficient C D) = rename baseSlots (B * C - A * D) := by
  change coefficient A B * pderiv 7 (coefficient C D) -
    pderiv 7 (coefficient A B) * coefficient C D = _
  rw [pderiv_coefficient_seven, pderiv_coefficient_seven]
  simp only [coefficient, map_sub, map_mul]
  ring

/-- Parallel coefficient forms give the corresponding polynomial proportionality in the base ring. -/
theorem coefficient_cross_of_wronskian {A B C D : MvPolynomial (Fin 4) K}
    (h : wronskian (coefficient A B) (coefficient C D) = 0) : A * D = C * B := by
  rw [wronskian_coefficient] at h
  have hz : B * C - A * D = 0 := (rename_injective baseSlots (by decide)) (by simpa using h)
  linear_combination -hz

/-- Parallelism cancels all high-coordinate contributions to a split determinant. -/
theorem splitDet_high_of_parallel {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {F1 F0 : MvPolynomial (Fin 4) K} {A B : Fin 3 → MvPolynomial (Fin 4) K}
    (hform : P = rule F1 F0 A B) (hpar : ∀ i j, A i * B j = A j * B i) (j : Fin 3) :
    splitDet P (high j) = rename baseSlots (F1 * B j - F0 * A j) := by
  rw [splitDet_eq_neg_wronskian hMA (by fin_cases j <;> decide), hform,
    pderiv_rule_high]
  change -(rule F1 F0 A B * pderiv 7 (coefficient (A j) (B j)) -
    pderiv 7 (rule F1 F0 A B) * coefficient (A j) (B j)) = _
  rw [pderiv_coefficient_seven, pderiv_rule_seven]
  have h (i : Fin 3) := congrArg (rename baseSlots) (hpar i j)
  simp only [map_mul] at h
  simp only [rule, coefficient, Fin.sum_univ_three, map_sub, map_mul]
  linear_combination X (high 0) * h 0 + X (high 1) * h 1 + X (high 2) * h 2

/-- If one parallel nonzero coefficient form has an output slope, they all do. -/
theorem slopes_ne_zero_of_one {A B : Fin 3 → MvPolynomial (Fin 4) K}
    (hpar : ∀ i j, A i * B j = A j * B i) (hne : ∀ i, ¬(A i = 0 ∧ B i = 0))
    {j : Fin 3} (hj : A j ≠ 0) (i : Fin 3) : A i ≠ 0 := by
  intro hi
  have h := hpar j i
  rw [hi, zero_mul] at h
  exact hne i ⟨hi, (mul_eq_zero.mp h).resolve_left hj⟩

/-- In the output-dependent case the three parallel forms have the same rational root. -/
theorem common_root {A B : Fin 3 → MvPolynomial (Fin 4) K}
    (hpar : ∀ i j, A i * B j = A j * B i) (hA : ∀ i, A i ≠ 0) (i j : Fin 3) :
    -toRat (B i) / toRat (A i) = -toRat (B j) / toRat (A j) := by
  apply (div_eq_div_iff (toRat_ne_zero_iff.mpr (hA i)) (toRat_ne_zero_iff.mpr (hA j))).mpr
  have h := congrArg toRat (hpar i j)
  simp only [map_mul] at h
  linear_combination h

/-- In the additive infinity frame, extract the actual eight base polynomials and their parallelism. -/
theorem exists_parallel_rule [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hfree : ∀ i j : Fin 3, (splitDet P (high i)).degreeOf (high j) = 0) :
    ∃ F1 F0 : MvPolynomial (Fin 4) K, ∃ A B : Fin 3 → MvPolynomial (Fin 4) K,
      P = rule F1 F0 A B ∧ (∀ i, ¬(A i = 0 ∧ B i = 0)) ∧
        ∀ i j, A i * B j = A j * B i := by
  have hpair : ∀ i j : Fin 3, pderiv (high i) (pderiv (high j) P) = 0 ∧
      wronskian (pderiv (high i) P) (pderiv (high j) P) = 0 := by
    intro i j
    exact additive_pair_of_degree_zero hirr hMA hvars (by norm_num)
      (by fin_cases i <;> decide) (by fin_cases j <;> decide) (hfree i j) (hfree j i)
  obtain ⟨F1, F0, A, B, heq⟩ := exists_rule_of_mixed_zero hMA (fun i j ↦ (hpair i j).1)
  refine ⟨F1, F0, A, B, heq, ?_, ?_⟩
  · intro i ⟨hA, hB⟩
    have hd : pderiv (high i) P = 0 := by
      rw [heq, pderiv_rule_high, hA, hB]
      simp [coefficient]
    have hnot := notMem_vars_of_pderiv_eq_zero hd
    rw [hvars] at hnot
    exact hnot (mem_univ _)
  · intro i j
    apply coefficient_cross_of_wronskian
    have h := (hpair i j).2
    simpa only [heq, pderiv_rule_high] using h

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditiveForm
