/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAdditivePair
public import IntegrableSystems.Classification.O2DirectPhase3.SplitDetMobius

/-!
# Actual polynomial coefficients of a pair of slots

Four coefficient forms, and the two displayed split-determinant expansions
in the reviewed pair lemma (dossier §10.4).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPairCoefficients

open Function Finset MvPolynomial O2Direct ParityPencil OneSlotAdditivePair OneSlotPair

noncomputable section

variable {K : Type*} [Field K]

/-- The four coefficients are ordered as constant, first, second, mixed. -/
def rule (q : Fin 4 → MvPolynomial (Fin 8) K) (j k : Fin 8) : MvPolynomial (Fin 8) K :=
  q 0 + q 1 * X j + q 2 * X k + q 3 * X j * X k

/-- Every multi-affine polynomial has four coefficient forms free of the selected slots. -/
theorem exists_rule {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (j k : Fin 8) :
    ∃ q : Fin 4 → MvPolynomial (Fin 8) K, P = rule q j k ∧
      ∀ i, pderiv j (q i) = 0 ∧ pderiv k (q i) = 0 := by
  let R := evalVarZero j P
  let S := pderiv j P
  have hRk : R.degreeOf k ≤ 1 := (SplitDetMobius.degreeOf_evalVarZero_le j k P).trans (hMA k)
  have hSk : S.degreeOf k ≤ 1 := (degreeOf_pderiv_le_self j k P).trans (hMA k)
  let q : Fin 4 → MvPolynomial (Fin 8) K :=
    ![evalVarZero k R, evalVarZero k S, pderiv k R, pderiv k S]
  refine ⟨q, ?_, ?_⟩
  · have hP := eq_pderiv_mul_X_add_of_deg_le_one (hMA j)
    have hR := eq_pderiv_mul_X_add_of_deg_le_one hRk
    have hS := eq_pderiv_mul_X_add_of_deg_le_one hSk
    change P = S * X j + R at hP
    rw [hP, hR, hS]
    simp only [rule, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · have hRj : j ∉ R.vars := notMem_vars_evalVarZero j P
    have hSj : j ∉ S.vars := notMem_vars_pderiv_of_deg_le_one (hMA j)
    have hvRj : j ∉ (evalVarZero k R).vars := fun h ↦ hRj (vars_evalVarZero_subset k R h)
    have hvSj : j ∉ (evalVarZero k S).vars := fun h ↦ hSj (vars_evalVarZero_subset k S h)
    have hdRj : j ∉ (pderiv k R).vars := fun h ↦ hRj (vars_pderiv_subset k R h)
    have hdSj : j ∉ (pderiv k S).vars := fun h ↦ hSj (vars_pderiv_subset k S h)
    intro i
    fin_cases i
    · exact ⟨pderiv_eq_zero_of_notMem_vars hvRj,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_evalVarZero k R)⟩
    · exact ⟨pderiv_eq_zero_of_notMem_vars hvSj,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_evalVarZero k S)⟩
    · exact ⟨pderiv_eq_zero_of_notMem_vars hdRj,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one hRk)⟩
    · exact ⟨pderiv_eq_zero_of_notMem_vars hdSj,
        pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one hSk)⟩

/-- The first pair derivative has the expected two coefficient forms. -/
theorem pderiv_rule_first (q : Fin 4 → MvPolynomial (Fin 8) K) {j k : Fin 8}
    (hjk : j ≠ k) (hj : ∀ i, pderiv j (q i) = 0) :
    pderiv j (rule q j k) = q 1 + q 3 * X k := by
  simp [rule, Derivation.leibniz, smul_eq_mul, hj, pderiv_X_of_ne (Ne.symm hjk), mul_comm]

/-- The second pair derivative has the expected two coefficient forms. -/
theorem pderiv_rule_second (q : Fin 4 → MvPolynomial (Fin 8) K) {j k : Fin 8}
    (hjk : j ≠ k) (hk : ∀ i, pderiv k (q i) = 0) :
    pderiv k (rule q j k) = q 2 + q 3 * X j := by
  simp [rule, Derivation.leibniz, smul_eq_mul, hk, pderiv_X_of_ne hjk]

/-- The first split determinant is the quadratic from the pair lemma. -/
theorem splitDet_first {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {q : Fin 4 → MvPolynomial (Fin 8) K} {j k : Fin 8} (hjk : j ≠ k)
    (hj7 : j ≠ 7) (hk7 : k ≠ 7) (hform : P = rule q j k)
    (hj : ∀ i, pderiv j (q i) = 0) :
    splitDet P j = -(wronskian (q 0) (q 1) +
      (wronskian (q 0) (q 3) + wronskian (q 2) (q 1)) * X k +
        wronskian (q 2) (q 3) * X k ^ 2) := by
  rw [splitDet_eq_neg_wronskian hMA hj7, hform, pderiv_rule_first q hjk hj]
  simp only [wronskian, jet, bracket, rule, map_add, Derivation.leibniz, smul_eq_mul,
    pderiv_X_of_ne hj7, pderiv_X_of_ne hk7, mul_zero, zero_add]
  ring

/-- The second split determinant is the companion quadratic with the opposite middle sign. -/
theorem splitDet_second {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {q : Fin 4 → MvPolynomial (Fin 8) K} {j k : Fin 8} (hjk : j ≠ k)
    (hj7 : j ≠ 7) (hk7 : k ≠ 7) (hform : P = rule q j k)
    (hk : ∀ i, pderiv k (q i) = 0) :
    splitDet P k = -(wronskian (q 0) (q 2) +
      (wronskian (q 0) (q 3) - wronskian (q 2) (q 1)) * X j +
        wronskian (q 1) (q 3) * X j ^ 2) := by
  rw [splitDet_eq_neg_wronskian hMA hk7, hform, pderiv_rule_second q hjk hk]
  simp only [wronskian, jet, bracket, rule, map_add, Derivation.leibniz, smul_eq_mul,
    pderiv_X_of_ne hj7, pderiv_X_of_ne hk7, mul_zero, zero_add]
  ring

/-- Wronskians of coefficient forms omit every coordinate omitted by both forms. -/
theorem pderiv_wronskian_eq_zero {U V : MvPolynomial (Fin 8) K} {j : Fin 8}
    (hU : pderiv j U = 0) (hV : pderiv j V = 0) : pderiv j (wronskian U V) = 0 := by
  rw [pderiv_wronskian, hU, hV]
  simp [wronskian, jet, bracket]

/-- Setting a variable to zero fixes a polynomial with zero derivative in that variable. -/
theorem evalVarZero_eq_self [CharZero K] {Q : MvPolynomial (Fin 8) K} {j : Fin 8}
    (h : pderiv j Q = 0) : evalVarZero j Q = Q := by
  have hn := notMem_vars_of_pderiv_eq_zero h
  unfold evalVarZero
  calc
    _ = aeval (X : Fin 8 → MvPolynomial (Fin 8) K) Q := by
      apply aeval_congr_vars
      intro i hi
      exact update_of_ne (show i ≠ j from fun he ↦ hn (he ▸ hi)) _ _
    _ = Q := aeval_X_left_apply Q

/-- The constant and quadratic coefficients vanish when a free-coefficient quadratic is linear
with zero constant term. -/
theorem outer_coefficients_eq_zero [CharZero K] {j : Fin 8}
    {A B C' : MvPolynomial (Fin 8) K}
    (hA : pderiv j A = 0) (hB : pderiv j B = 0) (hC : pderiv j C' = 0)
    (h0 : evalVarZero j (-(A + B * X j + C' * X j^2)) = 0)
    (h2 : pderiv j (pderiv j (-(A + B * X j + C' * X j^2))) = 0) : A = 0 ∧ C' = 0 := by
  have hA0 : A = 0 := by
    have heA := evalVarZero_eq_self hA
    have heB := evalVarZero_eq_self hB
    have heC := evalVarZero_eq_self hC
    unfold evalVarZero at h0 heA heB heC
    simpa only [map_neg, map_add, map_mul, map_pow, aeval_X, update_self,
      heA, heB, heC, zero_pow two_ne_zero, mul_zero, add_zero, neg_eq_zero] using h0
  have hd : pderiv j (pderiv j (-(A + B * X j + C' * X j^2))) = -(2 * C') := by
    simp only [pow_two, map_neg, map_add, pderiv_mul, hA, hB, hC, pderiv_X_self,
      zero_mul, mul_one, one_mul, zero_add]
    ring
  rw [hd, neg_eq_zero] at h2
  exact ⟨hA0, (mul_eq_zero.mp h2).resolve_left (by norm_num)⟩

/-- The normalized multiplicative pair lemma for the actual polynomial. -/
theorem multiplicative_pair [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {j k : Fin 8} (hjk : j ≠ k) (hj7 : j ≠ 7) (hk7 : k ≠ 7)
    (hj0 : evalVarZero k (splitDet P j) = 0) (hk0 : evalVarZero j (splitDet P k) = 0)
    (hj2 : pderiv k (pderiv k (splitDet P j)) = 0)
    (hk2 : pderiv j (pderiv j (splitDet P k)) = 0) :
    ∃ q : Fin 4 → MvPolynomial (Fin 8) K, P = rule q j k ∧
      (∀ i, pderiv j (q i) = 0 ∧ pderiv k (q i) = 0) ∧
      ((q 1 = 0 ∧ q 2 = 0 ∧ wronskian (q 0) (q 3) ≠ 0) ∨
        (q 0 = 0 ∧ q 3 = 0 ∧ wronskian (q 2) (q 1) ≠ 0)) := by
  obtain ⟨q, hform, hf⟩ := exists_rule hMA j k
  have heJ := splitDet_first hMA hjk hj7 hk7 hform (fun i ↦ (hf i).1)
  have heK := splitDet_second hMA hjk hj7 hk7 hform (fun i ↦ (hf i).2)
  rw [heJ] at hj0 hj2
  rw [heK] at hk0 hk2
  have hwj (a b : Fin 4) := pderiv_wronskian_eq_zero (hf a).1 (hf b).1
  have hwk (a b : Fin 4) := pderiv_wronskian_eq_zero (hf a).2 (hf b).2
  obtain ⟨h01, h23⟩ := outer_coefficients_eq_zero (hwk 0 1)
    (by simp only [map_add, hwk, zero_add]) (hwk 2 3) hj0 hj2
  obtain ⟨h02, h13⟩ := outer_coefficients_eq_zero (hwj 0 2)
    (by simp only [map_sub, hwj, sub_zero]) (hwj 1 3) hk0 hk2
  have hmid : wronskian (q 0) (q 3) + wronskian (q 2) (q 1) ≠ 0 := by
    intro hz
    apply splitDet_ne_zero_of_irrFull hirr hMA hvars hj7
    simp [heJ, h01, h23, hz]
  have hn := multiplicative_normal_form (i := jet (q 0)) (b' := jet (q 1))
    (b := jet (q 2)) (a := jet (q 3)) h01 h23 h02 h13 hmid
  refine ⟨q, hform, hf, ?_⟩
  rcases hn with ⟨h2, h1, h03⟩ | ⟨h0, h3, h21⟩
  · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2, h03⟩
  · exact Or.inr ⟨congrArg Prod.fst h0, congrArg Prod.fst h3, h21⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPairCoefficients
