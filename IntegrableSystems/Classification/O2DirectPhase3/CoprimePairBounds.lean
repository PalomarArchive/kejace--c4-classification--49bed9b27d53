/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Algebra.EuclideanDomain.Field
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Degree bounds for relatively prime multivariate polynomial pairs

Standard algebra helpers for reduced fractions of multivariate polynomials over a field:

1. If `IsRelPrime a b` and `a * d = b * c` in `MvPolynomial σ K`, then `a ∣ c` and `b ∣ d`.
   This uses `IsRelPrime` (every common divisor is a unit), not the stronger Bézout
   predicate `IsCoprime`.
2. If in addition `d ≠ 0`, then `a.degreeOf i ≤ c.degreeOf i` and
   `b.degreeOf i ≤ d.degreeOf i` for every variable `i : σ` (including the case `c = 0`).
3. Consequently, separate degree `≤ 1` bounds (and in particular separate affinity)
   propagate from `(c, d)` to `(a, b)`.
4. Over a field extension `F / K`, assuming `IsRelPrime (map (algebraMap K F) a)
   (map (algebraMap K F) b)` explicitly, injectivity of `algebraMap K F` transports
   the variable-wise degree bounds back to `K`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.CoprimePairBounds

open MvPolynomial

noncomputable section

variable {σ K : Type*} [Field K]

/-- If `a` and `b` are relatively prime and `a * d = b * c`, then `a ∣ c`. -/
theorem dvd_left_of_mul_eq {a b c d : MvPolynomial σ K}
    (hcop : IsRelPrime a b) (heq : a * d = b * c) : a ∣ c := by
  have hdvd : a ∣ b * c := ⟨d, heq.symm⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- If `a` and `b` are relatively prime and `a * d = b * c`, then `b ∣ d`. -/
theorem dvd_right_of_mul_eq {a b c d : MvPolynomial σ K}
    (hcop : IsRelPrime a b) (heq : a * d = b * c) : b ∣ d := by
  have hdvd : b ∣ a * d := ⟨c, heq⟩
  exact hcop.symm.dvd_of_dvd_mul_left hdvd

/-- Combined divisibility from `IsRelPrime a b` and `a * d = b * c`. -/
theorem dvd_pair_of_mul_eq {a b c d : MvPolynomial σ K}
    (hcop : IsRelPrime a b) (heq : a * d = b * c) : a ∣ c ∧ b ∣ d :=
  ⟨dvd_left_of_mul_eq hcop heq, dvd_right_of_mul_eq hcop heq⟩

/-- Divisibility into a nonzero multivariate polynomial bounds the degree in every variable. -/
theorem degreeOf_le_of_dvd {p q : MvPolynomial σ K}
    (hdvd : p ∣ q) (hq : q ≠ 0) (i : σ) :
    p.degreeOf i ≤ q.degreeOf i := by
  obtain ⟨r, rfl⟩ := hdvd
  have hp : p ≠ 0 := left_ne_zero_of_mul hq
  have hr : r ≠ 0 := right_ne_zero_of_mul hq
  rw [degreeOf_mul_eq hp hr]
  exact Nat.le_add_right _ _

/-- Degree bound for the numerator `a` from `IsRelPrime a b`, `a * d = b * c`, and `d ≠ 0`
(including the case `c = 0`, where `a = 0`). -/
theorem degreeOf_left_le_of_mul_eq {a b c d : MvPolynomial σ K}
    (hcop : IsRelPrime a b) (heq : a * d = b * c) (hd : d ≠ 0) (i : σ) :
    a.degreeOf i ≤ c.degreeOf i := by
  by_cases hc : c = 0
  · subst hc
    rw [mul_zero] at heq
    have ha : a = 0 := (mul_eq_zero.mp heq).resolve_right hd
    simp [ha]
  · exact degreeOf_le_of_dvd (dvd_left_of_mul_eq hcop heq) hc i

/-- Degree bound for the denominator `b` from `IsRelPrime a b`, `a * d = b * c`, and `d ≠ 0`. -/
theorem degreeOf_right_le_of_mul_eq {a b c d : MvPolynomial σ K}
    (hcop : IsRelPrime a b) (heq : a * d = b * c) (hd : d ≠ 0) (i : σ) :
    b.degreeOf i ≤ d.degreeOf i :=
  degreeOf_le_of_dvd (dvd_right_of_mul_eq hcop heq) hd i

/-- Combined variable-wise degree bounds from `IsRelPrime a b`, `a * d = b * c`, and `d ≠ 0`. -/
theorem degreeOf_pair_le_of_mul_eq {a b c d : MvPolynomial σ K}
    (hcop : IsRelPrime a b) (heq : a * d = b * c) (hd : d ≠ 0) (i : σ) :
    a.degreeOf i ≤ c.degreeOf i ∧ b.degreeOf i ≤ d.degreeOf i :=
  ⟨degreeOf_left_le_of_mul_eq hcop heq hd i, degreeOf_right_le_of_mul_eq hcop heq hd i⟩

/-- A per-variable degree `≤ 1` bound propagates from `(c, d)` to a relatively prime pair `(a, b)`. -/
theorem degreeOf_le_one_of_mul_eq {a b c d : MvPolynomial σ K}
    (hcop : IsRelPrime a b) (heq : a * d = b * c) (hd : d ≠ 0) {i : σ}
    (hc : c.degreeOf i ≤ 1) (hd1 : d.degreeOf i ≤ 1) :
    a.degreeOf i ≤ 1 ∧ b.degreeOf i ≤ 1 :=
  ⟨(degreeOf_left_le_of_mul_eq hcop heq hd i).trans hc,
    (degreeOf_right_le_of_mul_eq hcop heq hd i).trans hd1⟩

/-- If `c` and `d` are separately affine, then so are `a` and `b`. -/
theorem separatelyAffine_of_mul_eq {a b c d : MvPolynomial σ K}
    (hcop : IsRelPrime a b) (heq : a * d = b * c) (hd : d ≠ 0)
    (hc : ∀ i, c.degreeOf i ≤ 1) (hd1 : ∀ i, d.degreeOf i ≤ 1) :
    (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) :=
  ⟨fun i ↦ (degreeOf_left_le_of_mul_eq hcop heq hd i).trans (hc i),
    fun i ↦ (degreeOf_right_le_of_mul_eq hcop heq hd i).trans (hd1 i)⟩

/-- An injective coefficient homomorphism preserves `degreeOf` in every variable. -/
theorem degreeOf_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) (i : σ) :
    (map f p).degreeOf i = p.degreeOf i := by
  classical
  rw [degreeOf_def, degreeOf_def, degrees_map_of_injective p hf]

/-- Extension of coefficients between fields preserves `degreeOf` in every variable. -/
theorem degreeOf_map_algebraMap {F : Type*} [Field F] [Algebra K F]
    (p : MvPolynomial σ K) (i : σ) :
    (map (algebraMap K F) p).degreeOf i = p.degreeOf i :=
  degreeOf_map_of_injective (RingHom.injective (algebraMap K F)) p i

/-- Extension-of-coefficients degree bounds: assuming relative primality of the mapped
pair over `F`, injectivity of `algebraMap K F` transports the variable-wise degree bounds
back to `K`. -/
theorem degreeOf_pair_le_of_map_mul_eq {F : Type*} [Field F] [Algebra K F]
    {a b : MvPolynomial σ K} {c d : MvPolynomial σ F}
    (hcop : IsRelPrime (map (algebraMap K F) a) (map (algebraMap K F) b))
    (heq : map (algebraMap K F) a * d = map (algebraMap K F) b * c)
    (hd : d ≠ 0) (i : σ) :
    a.degreeOf i ≤ c.degreeOf i ∧ b.degreeOf i ≤ d.degreeOf i := by
  have h := degreeOf_pair_le_of_mul_eq hcop heq hd i
  rw [degreeOf_map_algebraMap, degreeOf_map_algebraMap] at h
  exact h

/-- Extension-of-coefficients per-variable degree `≤ 1` bound, with mapped relative primality
assumed explicitly. -/
theorem degreeOf_le_one_of_map_mul_eq {F : Type*} [Field F] [Algebra K F]
    {a b : MvPolynomial σ K} {c d : MvPolynomial σ F}
    (hcop : IsRelPrime (map (algebraMap K F) a) (map (algebraMap K F) b))
    (heq : map (algebraMap K F) a * d = map (algebraMap K F) b * c)
    (hd : d ≠ 0) {i : σ}
    (hc : c.degreeOf i ≤ 1) (hd1 : d.degreeOf i ≤ 1) :
    a.degreeOf i ≤ 1 ∧ b.degreeOf i ≤ 1 := by
  obtain ⟨ha, hb⟩ := degreeOf_pair_le_of_map_mul_eq hcop heq hd i
  exact ⟨ha.trans hc, hb.trans hd1⟩

/-- Extension-of-coefficients separate affinity, with mapped relative primality assumed
explicitly. -/
theorem separatelyAffine_of_map_mul_eq {F : Type*} [Field F] [Algebra K F]
    {a b : MvPolynomial σ K} {c d : MvPolynomial σ F}
    (hcop : IsRelPrime (map (algebraMap K F) a) (map (algebraMap K F) b))
    (heq : map (algebraMap K F) a * d = map (algebraMap K F) b * c)
    (hd : d ≠ 0)
    (hc : ∀ i, c.degreeOf i ≤ 1) (hd1 : ∀ i, d.degreeOf i ≤ 1) :
    (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) :=
  ⟨fun i ↦ (degreeOf_pair_le_of_map_mul_eq hcop heq hd i).1.trans (hc i),
    fun i ↦ (degreeOf_pair_le_of_map_mul_eq hcop heq hd i).2.trans (hd1 i)⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.CoprimePairBounds
