/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPairCoefficients
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAdditiveForm

/-!
# Two opposite corners in the multiplicative frame

The normalized pair conclusions restrict the high-coordinate support to two
opposite corners. Coordinate Euler operators give the coefficient extraction
without enumerating all monomials of the original polynomial (§10.6).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeSupport

open Function Finset MvPolynomial O2Direct ParityPencil
open OneSlotPairCoefficients OneSlotAdditiveForm

noncomputable section

variable {K : Type*} [Field K]

/-- The coordinate Euler operator. -/
def euler (j : Fin 8) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K := X j * pderiv j P

/-- The two allowed projections of the monomial support on a coordinate pair. -/
def PairEuler (P : MvPolynomial (Fin 8) K) (j k : Fin 8) : Prop :=
  ∃ b : Bool, if b then euler j P + euler k P = P else euler j P = euler k P

/-- The actual normalized pair lemma yields the corresponding Euler identity. -/
theorem pairEuler_of_multiplicative [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {j k : Fin 8} (hjk : j ≠ k) (hj7 : j ≠ 7) (hk7 : k ≠ 7)
    (hj0 : evalVarZero k (splitDet P j) = 0) (hk0 : evalVarZero j (splitDet P k) = 0)
    (hj2 : pderiv k (pderiv k (splitDet P j)) = 0)
    (hk2 : pderiv j (pderiv j (splitDet P k)) = 0) : PairEuler P j k := by
  obtain ⟨q, hform, hf, hn⟩ := multiplicative_pair hirr hMA hvars hjk hj7 hk7 hj0 hk0 hj2 hk2
  rcases hn with ⟨h1, h2, _⟩ | ⟨h0, h3, _⟩
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ite_false, euler, hform,
      pderiv_rule_first q hjk (fun i ↦ (hf i).1),
      pderiv_rule_second q hjk (fun i ↦ (hf i).2), h1, h2]
    ring
  · refine ⟨true, ?_⟩
    simp only [ite_true, euler, hform, pderiv_rule_first q hjk (fun i ↦ (hf i).1),
      pderiv_rule_second q hjk (fun i ↦ (hf i).2)]
    simp only [OneSlotPairCoefficients.rule, h0, h3]
    ring

/-- A selected coordinate is present or absent in a squarefree factor. -/
def bitFactor (j : Fin 8) (b : Bool) : MvPolynomial (Fin 8) K := if b then X j else 1

/-- Extract the coefficient belonging to one bit of a multi-affine polynomial. -/
def bitCoeff (j : Fin 8) (b : Bool) (P : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  if b then pderiv j P else evalVarZero j P

/-- The selected squarefree factor is nonzero. -/
theorem bitFactor_ne_zero (j : Fin 8) (b : Bool) : bitFactor (K := K) j b ≠ 0 := by
  cases b <;> simp [bitFactor]

/-- A bit factor omits the other coordinates. -/
theorem pderiv_bitFactor {j k : Fin 8} (hjk : j ≠ k) (b : Bool) :
    pderiv j (bitFactor (K := K) k b) = 0 := by
  cases b <;> simp [bitFactor, pderiv_X_of_ne (Ne.symm hjk)]

/-- Extracting a bit preserves multi-affinity. -/
theorem polyMA_bitCoeff {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (j : Fin 8) (b : Bool) :
    PolyMA (bitCoeff j b P) := by
  intro k
  cases b
  · exact (SplitDetMobius.degreeOf_evalVarZero_le j k P).trans (hMA k)
  · exact (degreeOf_pderiv_le_self j k P).trans (hMA k)

/-- The selected coefficient omits its own coordinate. -/
theorem pderiv_bitCoeff_self {P : MvPolynomial (Fin 8) K} {j : Fin 8} (hMA : P.degreeOf j ≤ 1)
    (b : Bool) : pderiv j (bitCoeff j b P) = 0 := by
  cases b
  · exact pderiv_eq_zero_of_notMem_vars (notMem_vars_evalVarZero j P)
  · exact pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one hMA)

/-- Bit extraction preserves independence of every other coordinate. -/
theorem pderiv_bitCoeff_of_free [CharZero K] {P : MvPolynomial (Fin 8) K} {k : Fin 8}
    (hk : pderiv k P = 0) (j : Fin 8) (b : Bool) : pderiv k (bitCoeff j b P) = 0 := by
  have hn := notMem_vars_of_pderiv_eq_zero hk
  apply pderiv_eq_zero_of_notMem_vars
  cases b
  · exact fun h ↦ hn (vars_evalVarZero_subset j P h)
  · exact fun h ↦ hn (vars_pderiv_subset j P h)

/-- An Euler eigenvector is its selected coefficient times the selected bit factor. -/
theorem eq_bitCoeff_mul {P : MvPolynomial (Fin 8) K} {j : Fin 8} (hMA : P.degreeOf j ≤ 1)
    (b : Bool) (he : euler j P = if b then P else 0) : P = bitCoeff j b P * bitFactor j b := by
  cases b
  · have hd : pderiv j P = 0 := (mul_eq_zero.mp he).resolve_left (X_ne_zero j)
    simpa [bitCoeff, bitFactor, hd] using eq_pderiv_mul_X_add_of_deg_le_one hMA
  · simpa [euler, bitCoeff, bitFactor, mul_comm] using he.symm

private theorem pderiv_euler_of_free {Q : MvPolynomial (Fin 8) K} {t j : Fin 8}
    (htj : t ≠ j) (hQ : pderiv t Q = 0) : pderiv t (euler j Q) = 0 := by
  rw [euler, pderiv_mul, pderiv_X_of_ne (Ne.symm htj), MvPolynomial.pderiv_comm, hQ, map_zero]
  ring

private theorem linear_coefficients {A B : MvPolynomial (Fin 8) K} {t : Fin 8}
    (hA : pderiv t A = 0) (hB : pderiv t B = 0) (h : A * X t + B = 0) : A = 0 ∧ B = 0 := by
  have ha := congrArg (pderiv t) h
  simp [hA, hB] at ha
  exact ⟨ha, by simpa [ha] using h⟩

/-- Splitting in the first coordinate turns a pair identity into complementary Euler eigenvalues. -/
theorem split_euler {P A B : MvPolynomial (Fin 8) K} {t j : Fin 8} (htj : t ≠ j)
    (hA : pderiv t A = 0) (hB : pderiv t B = 0) (hP : P = A * X t + B)
    (b : Bool) (h : if b then euler t P + euler j P = P else euler t P = euler j P) :
    euler j B = (if b then B else 0) ∧ euler j A = (if b then 0 else A) := by
  have heA := pderiv_euler_of_free htj hA
  have heB := pderiv_euler_of_free htj hB
  cases b
  · have hr : (A - euler j A) * X t + -euler j B = 0 := by
      simp only [Bool.false_eq_true, ite_false, euler, hP, map_add, pderiv_mul, hA, hB,
        pderiv_X_self, pderiv_X_of_ne htj, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
      dsimp only [euler]
      linear_combination h
    obtain ⟨ha, hb⟩ := linear_coefficients (by simp [hA, heA]) (by simp [heB]) hr
    exact ⟨neg_eq_zero.mp hb, (sub_eq_zero.mp ha).symm⟩
  · have hr : euler j A * X t + (euler j B - B) = 0 := by
      simp only [ite_true, euler, hP, map_add, pderiv_mul, hA, hB,
        pderiv_X_self, pderiv_X_of_ne htj, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
      dsimp only [euler]
      linear_combination h
    obtain ⟨ha, hb⟩ := linear_coefficients heA (by simp [heB, hB]) hr
    exact ⟨sub_eq_zero.mp hb, ha⟩

/-- Two Euler eigenvalues extract a single squarefree factor and a coefficient free of 4,5,6. -/
theorem exists_two_factor [CharZero K] {Q : MvPolynomial (Fin 8) K} (hMA : PolyMA Q)
    (h4 : pderiv 4 Q = 0) (b5 b6 : Bool)
    (h5 : euler 5 Q = if b5 then Q else 0) (h6 : euler 6 Q = if b6 then Q else 0) :
    ∃ U : MvPolynomial (Fin 8) K, PolyMA U ∧
      (∀ i : Fin 3, pderiv (high i) U = 0) ∧ Q = U * bitFactor 5 b5 * bitFactor 6 b6 := by
  let R := bitCoeff 5 b5 Q
  have hRMA : PolyMA R := polyMA_bitCoeff hMA 5 b5
  have hQ : Q = R * bitFactor 5 b5 := eq_bitCoeff_mul (hMA 5) b5 h5
  have he : euler 6 Q = euler 6 R * bitFactor 5 b5 := by
    rw [hQ]
    simp only [euler, pderiv_mul, pderiv_bitFactor (by decide : (6 : Fin 8) ≠ 5),
      mul_zero, add_zero]
    ring
  have hR6 : euler 6 R = if b6 then R else 0 := by
    apply mul_right_cancel₀ (bitFactor_ne_zero 5 b5)
    rw [← he, h6, hQ]
    cases b6 <;> simp
  let U := bitCoeff 6 b6 R
  have hU : R = U * bitFactor 6 b6 := eq_bitCoeff_mul (hRMA 6) b6 hR6
  refine ⟨U, polyMA_bitCoeff hRMA 6 b6, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact pderiv_bitCoeff_of_free (pderiv_bitCoeff_of_free h4 5 b5) 6 b6
    · exact pderiv_bitCoeff_of_free (pderiv_bitCoeff_self (hMA 5) b5) 6 b6
    · exact pderiv_bitCoeff_self (hRMA 6) b6
  · rw [hQ, hU]
    ring

/-- The two opposite high-coordinate monomials, with general coefficient forms. -/
def oppositeRule (U V : MvPolynomial (Fin 8) K) (b5 b6 : Bool) : MvPolynomial (Fin 8) K :=
  U * bitFactor 5 b5 * bitFactor 6 b6 +
    V * X 4 * bitFactor 5 (!b5) * bitFactor 6 (!b6)

/-- Two normalized pair restrictions already force the two opposite corners. -/
theorem exists_opposite_rule [CharZero K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (h45 : PairEuler P 4 5) (h46 : PairEuler P 4 6) :
    ∃ b5 b6 : Bool, ∃ U V : MvPolynomial (Fin 8) K,
      PolyMA U ∧ PolyMA V ∧ (∀ i : Fin 3, pderiv (high i) U = 0 ∧ pderiv (high i) V = 0) ∧
        P = oppositeRule U V b5 b6 := by
  obtain ⟨b5, h5⟩ := h45
  obtain ⟨b6, h6⟩ := h46
  let A := pderiv 4 P
  let B := evalVarZero 4 P
  have hA : pderiv 4 A = 0 := pderiv_eq_zero_of_notMem_vars
    (notMem_vars_pderiv_of_deg_le_one (hMA 4))
  have hB : pderiv 4 B = 0 := pderiv_eq_zero_of_notMem_vars (notMem_vars_evalVarZero 4 P)
  have hP : P = A * X 4 + B := eq_pderiv_mul_X_add_of_deg_le_one (hMA 4)
  obtain ⟨hB5, hA5⟩ := split_euler (by decide : (4 : Fin 8) ≠ 5) hA hB hP b5 h5
  obtain ⟨hB6, hA6⟩ := split_euler (by decide : (4 : Fin 8) ≠ 6) hA hB hP b6 h6
  have hAMA : PolyMA A := fun j ↦ (degreeOf_pderiv_le_self 4 j P).trans (hMA j)
  have hBMA : PolyMA B := fun j ↦ (SplitDetMobius.degreeOf_evalVarZero_le 4 j P).trans (hMA j)
  have he5 : euler 5 A = if !b5 then A else 0 := by cases b5 <;> exact hA5
  have he6 : euler 6 A = if !b6 then A else 0 := by cases b6 <;> exact hA6
  obtain ⟨U, hUMA, hUf, hU⟩ := exists_two_factor hBMA hB b5 b6 hB5 hB6
  obtain ⟨V, hVMA, hVf, hV⟩ := exists_two_factor hAMA hA (!b5) (!b6) he5 he6
  refine ⟨b5, b6, U, V, hUMA, hVMA, fun i ↦ ⟨hUf i, hVf i⟩, ?_⟩
  rw [hP, hU, hV, oppositeRule]
  ring

/-- The two surviving corner coefficients are affine output forms in four base variables. -/
theorem exists_opposite_base_rule [CharZero K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (h45 : PairEuler P 4 5) (h46 : PairEuler P 4 6) :
    ∃ b5 b6 : Bool, ∃ U1 U0 V1 V0 : MvPolynomial (Fin 4) K,
      P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6 := by
  obtain ⟨b5, b6, U, V, hUMA, hVMA, hf, hform⟩ := exists_opposite_rule hMA h45 h46
  obtain ⟨U1, U0, hU⟩ := exists_coefficient (hUMA 7)
    (fun i ↦ notMem_vars_of_pderiv_eq_zero (hf i).1)
  obtain ⟨V1, V0, hV⟩ := exists_coefficient (hVMA 7)
    (fun i ↦ notMem_vars_of_pderiv_eq_zero (hf i).2)
  exact ⟨b5, b6, U1, U0, V1, V0, hform.trans (by rw [hU, hV])⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeSupport
