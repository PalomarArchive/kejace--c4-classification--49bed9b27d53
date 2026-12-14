module

public import IntegrableSystems.Algebra.PfaffianAlternating
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Pfaffian Plücker identities with an arbitrary common core

Gilson–Nimmo–Tsujimoto (2001), *Pfaffianization of the discrete KP equation*,
§5, equations (8)–(9), printed p. 10573 (PDF p. 6). The public identities use
the printed core-first order and permit arbitrary, possibly repeated labels.

The general bilinear deletion identity follows from first-row expansion and skew
symmetry. Its common-core specializations cancel all repeated-label terms using
`minor_eq_zero_of_eq`. This proves the four-term polynomials over every commutative
ring, without a pivot hypothesis or division, including characteristic two. The
source gives the nontrivial even/odd core parities; the opposite parities have zero
factors and are included here as well.
-/

@[expose] public section

namespace IntegrableSystems.Pfaffian

open scoped BigOperators

variable {R ι : Type*} [CommRing R]

private theorem removeNth_cons_succ {n : ℕ} (a : ι) (v : Fin (n + 1) → ι)
    (i : Fin (n + 1)) :
    Fin.removeNth (α := fun _ ↦ ι) i.succ (Fin.cons a v) = Fin.cons a (i.removeNth v) :=
  Fin.cons_comp_succ_succAbove a v i

private theorem removeNth_cons_zero {n : ℕ} (a : ι) (v : Fin n → ι) :
    Fin.removeNth (α := fun _ ↦ ι) (0 : Fin (n + 1)) (Fin.cons a v) = v := rfl

/-- The bilinear deletion identity follows by expanding the two prefixed minors.
It does not require distinct labels, zero diagonal, or a nonzero pivot. -/
theorem bilinear_deletion {m n : ℕ} (A : Matrix ι ι R)
    (hskew : ∀ i j, A i j = -A j i) (u : Fin (m + 1) → ι) (v : Fin (n + 1) → ι) :
    (∑ i : Fin (m + 1), (-1 : R) ^ (i : ℕ) * minor A (u ∘ i.succAbove) *
      minor A (Fin.cons (u i) v)) +
    (∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) * minor A (Fin.cons (v j) u) *
      minor A (v ∘ j.succAbove)) = 0 := by
  simp_rw [minor_cons, contraction, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [hskew (u i) (v j)]
  ring

/-- A prefixed label already in the remaining list gives zero, including characteristic two. -/
theorem minor_cons_eq_zero_of_mem {n : ℕ} (A : Matrix ι ι R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (v : Fin n → ι) (i : Fin n) : minor A (Fin.cons (v i) v) = 0 := by
  exact minor_eq_zero_of_eq A hdiag hskew _ 0 i.succ
    (Fin.succ_ne_zero i).symm (by simp)

private theorem minor_cycle_four {n : ℕ} (A : Matrix ι ι R)
    (hskew : ∀ i j, A i j = -A j i) (v : Fin n → ι) (a b c d : ι) :
    minor A (Fin.cons d (Fin.cons a (Fin.cons b (Fin.cons c v)))) =
      -minor A (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v)))) := by
  let w : Fin (n + 4) → ι := Fin.cons d (Fin.cons a (Fin.cons b (Fin.cons c v)))
  let k : Fin (n + 4) := ⟨3, by omega⟩
  have hw : w ∘ k.cycleRange = Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v))) := by
    funext i
    refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ Fin.cases ?_
      (fun l ↦ Fin.cases ?_ (fun t ↦ ?_) l) j) i) i
    · simp only [Function.comp_apply, Fin.cycleRange_apply]
      norm_num [w, k, Fin.lt_def, Fin.ext_iff, Fin.cons, Fin.add_def, Nat.add_assoc,
        Nat.mod_eq_of_lt (show 2 < n + 4 by omega),
        Nat.mod_eq_of_lt (show 3 < n + 4 by omega),
        Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
    · simp only [Function.comp_apply, Fin.cycleRange_apply]
      norm_num [w, k, Fin.lt_def, Fin.ext_iff, Fin.cons, Fin.add_def, Nat.add_assoc,
        Nat.mod_eq_of_lt (show 2 < n + 4 by omega),
        Nat.mod_eq_of_lt (show 3 < n + 4 by omega),
        Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
      rfl
    · simp only [Function.comp_apply, Fin.cycleRange_apply]
      norm_num [w, k, Fin.lt_def, Fin.ext_iff, Fin.cons, Fin.add_def, Nat.add_assoc,
        Nat.mod_eq_of_lt (show 2 < n + 4 by omega),
        Nat.mod_eq_of_lt (show 3 < n + 4 by omega),
        Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
      rfl
    · simp only [Function.comp_apply, Fin.cycleRange_apply]
      norm_num [w, k, Fin.lt_def, Fin.ext_iff, Fin.cons, Fin.add_def, Nat.add_assoc,
        Nat.mod_eq_of_lt (show 2 < n + 4 by omega),
        Nat.mod_eq_of_lt (show 3 < n + 4 by omega),
        Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
    · have ht : k < t.succ.succ.succ.succ := by
        simp only [Fin.lt_def, Fin.val_succ, k]
        omega
      simp only [Function.comp_apply, Fin.cycleRange_of_gt ht, w, Fin.cons_succ]
  have hp := minor_perm A hskew w k.cycleRange
  have hs : k.cycleRange.sign = -1 := by
    rw [Fin.sign_cycleRange]
    change (-1 : ℤˣ) ^ 3 = -1
    decide
  rw [hw, hs] at hp
  simpa using (congrArg Neg.neg hp).symm

/-- The common-core four-term relation with the distinguished labels written first.
Its nontrivial parity is an even core; odd cores give zero factors automatically. -/
theorem plucker_even_prepend {n : ℕ} (A : Matrix ι ι R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (v : Fin n → ι) (a b c d : ι) :
    minor A (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v)))) * minor A v -
      minor A (Fin.cons a (Fin.cons b v)) * minor A (Fin.cons c (Fin.cons d v)) +
      minor A (Fin.cons a (Fin.cons c v)) * minor A (Fin.cons b (Fin.cons d v)) -
      minor A (Fin.cons a (Fin.cons d v)) * minor A (Fin.cons b (Fin.cons c v)) = 0 := by
  have h := bilinear_deletion A hskew (Fin.cons a (Fin.cons b (Fin.cons c v)))
    (Fin.cons d v)
  have hz (i : Fin n) : minor A (Fin.cons (v i) (Fin.cons d v)) = 0 := by
    simpa only [Fin.cons_succ] using
      minor_cons_eq_zero_of_mem A hdiag hskew (Fin.cons d v) i.succ
  have hz' (i : Fin n) :
      minor A (Fin.cons (v i) (Fin.cons a (Fin.cons b (Fin.cons c v)))) = 0 := by
    simpa only [Fin.cons_succ] using minor_cons_eq_zero_of_mem A hdiag hskew
      (Fin.cons a (Fin.cons b (Fin.cons c v))) i.succ.succ.succ
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.cons_comp_succ_succAbove, Fin.succAbove_zero, Fin.cons_comp_succ,
    removeNth_cons_succ, removeNth_cons_zero, Fin.val_zero, Fin.val_succ, pow_zero, one_mul,
    hz, hz', mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
  rw [minor_cycle_four A hskew] at h
  linear_combination -h

/-- The second common-core four-term relation, with the distinguished labels first.
Its nontrivial parity is an odd core. No distinctness hypothesis is imposed. -/
theorem plucker_odd_prepend {n : ℕ} (A : Matrix ι ι R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (v : Fin n → ι) (a b c d : ι) :
    minor A (Fin.cons a (Fin.cons b (Fin.cons c v))) * minor A (Fin.cons d v) -
      minor A (Fin.cons a (Fin.cons b (Fin.cons d v))) * minor A (Fin.cons c v) +
      minor A (Fin.cons a (Fin.cons c (Fin.cons d v))) * minor A (Fin.cons b v) -
      minor A (Fin.cons b (Fin.cons c (Fin.cons d v))) * minor A (Fin.cons a v) = 0 := by
  cases n with
  | zero => simp [minor]
  | succ n =>
    have h := bilinear_deletion A hskew
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v)))) v
    have hz (i : Fin (n + 1)) : minor A (Fin.cons (v i) v) = 0 :=
      minor_cons_eq_zero_of_mem A hdiag hskew v i
    have hz' (i : Fin (n + 1)) :
        minor A (Fin.cons (v i) (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v))))) =
          0 := by
      simpa only [Fin.cons_succ] using minor_cons_eq_zero_of_mem A hdiag hskew
        (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v)))) i.succ.succ.succ.succ
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.cons_comp_succ_succAbove, Fin.succAbove_zero, Fin.cons_comp_succ,
      removeNth_cons_succ, removeNth_cons_zero, Fin.val_zero, Fin.val_succ, pow_zero, one_mul,
      hz, hz', mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
    linear_combination -h

/-- Moving the last label to the front negates a Pfaffian of skew entries.
The odd-order case is zero, so the rule holds without a parity restriction. -/
theorem minor_snoc {n : ℕ} (A : Matrix ι ι R)
    (hskew : ∀ i j, A i j = -A j i) (v : Fin n → ι) (a : ι) :
    minor A (Fin.snoc v a) = -minor A (Fin.cons a v) := by
  by_cases hn : Odd n
  · have h := minor_perm A hskew (Fin.cons a v) (finRotate (n + 1))
    have hw : Fin.cons a v ∘ finRotate (n + 1) = Fin.snoc v a :=
      (Fin.snoc_eq_cons_rotate v a).symm
    rw [hw, sign_finRotate, Nat.add_sub_cancel, hn.neg_one_pow] at h
    simpa using h
  · have hz : (n + 1) % 2 = 1 := by
      have := Nat.not_odd_iff.mp hn
      omega
    simp [minor, pfaffian_odd hz]

/-- Gilson–Nimmo–Tsujimoto (2001), equation (8), in the printed core-first order.
The core is arbitrary and may repeat labels. The source's even-core case is the
nontrivial one; for an odd core every factor vanishes. No pivot is inverted. -/
theorem plucker_even {n : ℕ} (A : Matrix ι ι R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (v : Fin n → ι) (a b c d : ι) :
    minor A (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) b) c) d) * minor A v -
      minor A (Fin.snoc (Fin.snoc v a) b) * minor A (Fin.snoc (Fin.snoc v c) d) +
      minor A (Fin.snoc (Fin.snoc v a) c) * minor A (Fin.snoc (Fin.snoc v b) d) -
      minor A (Fin.snoc (Fin.snoc v a) d) * minor A (Fin.snoc (Fin.snoc v b) c) = 0 := by
  simpa only [minor_snoc A hskew, Fin.cons_snoc_eq_snoc_cons, neg_neg] using
    plucker_even_prepend A hdiag hskew v a b c d

/-- Gilson–Nimmo–Tsujimoto (2001), equation (9), in the printed core-first order.
Odd cores give the substantive identity. Repeated labels and singular matrices
are allowed over every commutative ring, including characteristic two. -/
theorem plucker_odd {n : ℕ} (A : Matrix ι ι R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (v : Fin n → ι) (a b c d : ι) :
    minor A (Fin.snoc (Fin.snoc (Fin.snoc v a) b) c) * minor A (Fin.snoc v d) -
      minor A (Fin.snoc (Fin.snoc (Fin.snoc v a) b) d) * minor A (Fin.snoc v c) +
      minor A (Fin.snoc (Fin.snoc (Fin.snoc v a) c) d) * minor A (Fin.snoc v b) -
      minor A (Fin.snoc (Fin.snoc (Fin.snoc v b) c) d) * minor A (Fin.snoc v a) = 0 := by
  simpa only [minor_snoc A hskew, Fin.cons_snoc_eq_snoc_cons, neg_neg, neg_mul_neg] using
    plucker_odd_prepend A hdiag hskew v a b c d

end IntegrableSystems.Pfaffian
