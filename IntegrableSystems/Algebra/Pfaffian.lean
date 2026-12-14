module

public import IntegrableSystems.Algebra.Plucker
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Recursive finite Pfaffians

The first-row expansion of Okada, *Pfaffian Formulas and Schur Q-Function
Identities*, §2, equation (2.4), defines a finite Pfaffian over any commutative ring.
It also agrees with the recursive definition in Hirota–Ohta, *Hierarchies of
Coupled Soliton Equations. I*, equation (2.7), printed p. 801.
The empty Pfaffian is one and odd orders are zero. No division or nonzero pivot
is needed for this definition. Its four-index specialization agrees with the
existing Plücker polynomial.

The definition uses the upper entries of a matrix. Its interpretation as a
Pfaffian concerns alternating matrices; general permutation covariance and the
equivalence with Okada's matching sum are separate proof obligations.
-/

@[expose] public section

namespace IntegrableSystems.Pfaffian

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- Delete the first index and its partner `j.succ`, preserving the remaining order. -/
def removePair {n : ℕ} (j : Fin (n + 1)) : Fin n → Fin (n + 2) :=
  fun i ↦ (j.succAbove i).succ

/-- The first-row recursion, with empty value one and odd-order base value zero. -/
def pfaffian : {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, A => ∑ j : Fin (n + 1),
      (-1 : R) ^ (j : ℕ) * A 0 j.succ * pfaffian (A.submatrix (removePair j) (removePair j))

/-- The Pfaffian on a prescribed ordered list of indices, including repeated indices. -/
def minor {ι : Type*} {n : ℕ} (A : Matrix ι ι R) (v : Fin n → ι) : R :=
  pfaffian (A.submatrix v v)

@[simp]
theorem pfaffian_zero (A : Matrix (Fin 0) (Fin 0) R) : pfaffian A = 1 := rfl

@[simp]
theorem pfaffian_one (A : Matrix (Fin 1) (Fin 1) R) : pfaffian A = 0 := rfl

/-- Expansion along the first row, with signs for the order of the remaining indices. -/
theorem pfaffian_expand {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    pfaffian A = ∑ j : Fin (n + 1),
      (-1 : R) ^ (j : ℕ) * A 0 j.succ * pfaffian (A.submatrix (removePair j) (removePair j)) :=
  rfl

@[simp]
theorem pfaffian_two (A : Matrix (Fin 2) (Fin 2) R) : pfaffian A = A 0 1 := by
  simp [pfaffian]

/-- The recursive four-by-four Pfaffian is exactly the library's Plücker expression. -/
theorem pfaffian_four (A : Matrix (Fin 4) (Fin 4) R) :
    pfaffian A = Plucker.pfaffian A 0 1 2 3 := by
  simp [pfaffian_expand, Fin.sum_univ_succ, removePair, Matrix.submatrix,
    Plucker.pfaffian, sub_eq_add_neg, add_assoc]

/-- Ring homomorphisms commute with Pfaffians in every finite order. -/
theorem map_pfaffian {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : φ (pfaffian A) = pfaffian (A.map φ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    simp only [pfaffian_expand, map_sum, map_mul, map_pow, map_neg, map_one]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    rfl

/-- Odd orders vanish over every commutative ring. -/
theorem pfaffian_odd {n : ℕ} (hn : n % 2 = 1) (A : Matrix (Fin n) (Fin n) R) :
    pfaffian A = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => rfl
  | more n ih _ =>
    rw [pfaffian_expand]
    apply Finset.sum_eq_zero
    intro j _
    rw [ih (by omega)]
    simp

/-- The Pfaffian is homogeneous of degree half the order, including its zero odd part. -/
theorem pfaffian_smul {n : ℕ} (c : R) (A : Matrix (Fin n) (Fin n) R) :
    pfaffian (c • A) = c ^ (n / 2) * pfaffian A := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    simp only [pfaffian_expand, Matrix.submatrix_smul, Pi.smul_apply, ih, hdiv,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, pow_succ]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Deleting the first index and a partner preserves the order of all other indices. -/
theorem removePair_strictMono {n : ℕ} (j : Fin (n + 1)) : StrictMono (removePair j) :=
  Fin.strictMono_succ.comp (Fin.strictMono_succAbove j)

/-- Only entries strictly above the diagonal affect the recursive Pfaffian. -/
theorem pfaffian_congr_upper {n : ℕ} (A B : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, i < j → A i j = B i j) : pfaffian A = pfaffian B := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
    rw [pfaffian_expand, pfaffian_expand]
    apply Finset.sum_congr rfl
    intro j _
    rw [h 0 j.succ (Fin.succ_pos j)]
    congr 1
    apply ih
    intro k l hkl
    exact h _ _ (removePair_strictMono j hkl)

/-- Every Pfaffian of order at least four of a decomposable two-form vanishes. -/
theorem pfaffian_wedge {n : ℕ} (r s : Fin (n + 4) → R) :
    pfaffian (Matrix.of (Plucker.wedge r s)) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [pfaffian_four]
    exact Plucker.wedge_relations r s 0 1 2 3
  | one => exact pfaffian_odd (by decide) _
  | more n ih _ =>
    rw [pfaffian_expand]
    apply Finset.sum_eq_zero
    intro j _
    have hz := ih (r ∘ removePair j) (s ∘ removePair j)
    change _ * pfaffian (Matrix.of (Plucker.wedge (r ∘ removePair j)
      (s ∘ removePair j))) = 0
    rw [hz, mul_zero]

/-- Ordered minors commute with changing the ambient index type. -/
theorem minor_submatrix {ι κ : Type*} {n : ℕ} (A : Matrix ι ι R)
    (e : κ → ι) (v : Fin n → κ) :
    minor (A.submatrix e e) v = minor A (e ∘ v) := rfl

/-- Okada's Sylvester identity for a two-index pivot and four additional indices,
in denominator-free form. It holds even when the pivot vanishes. -/
theorem condensation_six (A : Matrix (Fin 6) (Fin 6) R) :
    A 0 1 * pfaffian A =
      minor A ![0, 1, 2, 3] * minor A ![0, 1, 4, 5] -
        minor A ![0, 1, 2, 4] * minor A ![0, 1, 3, 5] +
        minor A ![0, 1, 2, 5] * minor A ![0, 1, 3, 4] := by
  simp [minor, pfaffian_expand, Fin.sum_univ_succ, removePair, Matrix.submatrix]
  norm_num [Fin.succAbove]
  ring

/-- The determinant-square identity in order four, including characteristic two. -/
theorem det_four_eq_sq (A : Matrix (Fin 4) (Fin 4) R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    A.det = pfaffian A ^ 2 := by
  rw [Matrix.det_succ_row_zero, pfaffian_four]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, hdiag,
    hskew 1 0, hskew 2 0, hskew 3 0, hskew 2 1, hskew 3 1, hskew 3 2,
    Plucker.pfaffian]
  norm_num [Fin.succAbove, hdiag, hskew 1 0, hskew 2 0, hskew 3 0,
    hskew 2 1, hskew 3 1, hskew 3 2]
  ring

/-- The four-index minors bordering the first two indices of an ambient matrix. -/
def borderedMinors {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j ↦ minor A ![0, 1, i.succ.succ, j.succ.succ]

section Field

variable {K : Type*} [Field K]

/-- Okada §2, Proposition 2.1(1), for a two-by-two pivot and four extra indices.
The denominator is the actual pivot Pfaffian `A 0 1`. -/
theorem sylvester_two_four (A : Matrix (Fin 6) (Fin 6) K) (h : A 0 1 ≠ 0) :
    pfaffian ((A 0 1)⁻¹ • borderedMinors A) = pfaffian A / A 0 1 := by
  rw [pfaffian_smul, pfaffian_four]
  norm_num
  dsimp [borderedMinors, Plucker.pfaffian]
  field_simp
  linear_combination -(condensation_six A)

end Field

end IntegrableSystems.Pfaffian
