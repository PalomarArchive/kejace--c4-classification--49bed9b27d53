module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Lowest-coefficient certificates for polynomial substitutions

`Initial p n a` records that all coefficients below `n` vanish and the coefficient
at `n` is `a`. The coefficient is allowed to be zero. The finite-sum and product
rules therefore remain valid on every coefficient stratum, including degenerate
ones. This module is algebraic infrastructure; it makes no cube-classification
or generic-agreement assertion.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.LowestCoefficient

open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- A lower bound on the powers of `p`, together with its coefficient at that bound. -/
structure Initial (p : R[X]) (n : ℕ) (a : R) : Prop where
  dvd : X ^ n ∣ p
  coeff : p.coeff n = a

namespace Initial

variable {p q : R[X]} {n m : ℕ} {a b : R}

theorem zero (n : ℕ) : Initial (0 : R[X]) n 0 := ⟨dvd_zero _, by simp⟩

theorem constant (a : R) : Initial (C a) 0 a := ⟨by simp, by simp⟩

theorem one : Initial (1 : R[X]) 0 1 := by simpa using constant (1 : R)

theorem X_pow (n : ℕ) : Initial (X ^ n : R[X]) n 1 := ⟨dvd_refl _, by simp⟩

theorem lower (h : Initial p n a) (hm : m < n) : Initial p m 0 := by
  refine ⟨X_pow_dvd_iff.mpr ?_, X_pow_dvd_iff.mp h.dvd m hm⟩
  intro d hd
  exact X_pow_dvd_iff.mp h.dvd d (hd.trans hm)

theorem add (hp : Initial p n a) (hq : Initial q n b) : Initial (p + q) n (a + b) :=
  ⟨dvd_add hp.dvd hq.dvd, by simp [hp.coeff, hq.coeff]⟩

theorem neg (hp : Initial p n a) : Initial (-p) n (-a) :=
  ⟨dvd_neg.mpr hp.dvd, by simp [hp.coeff]⟩

theorem sub (hp : Initial p n a) (hq : Initial q n b) : Initial (p - q) n (a - b) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem mul (hp : Initial p n a) (hq : Initial q m b) : Initial (p * q) (n + m) (a * b) := by
  obtain ⟨r, hr⟩ := hp.dvd
  obtain ⟨s, hs⟩ := hq.dvd
  have hp' : r.coeff 0 = a := by simpa [hr, coeff_X_pow_mul'] using hp.coeff
  have hq' : s.coeff 0 = b := by simpa [hs, coeff_X_pow_mul'] using hq.coeff
  have heq : p * q = X ^ (n + m) * (r * s) := by rw [hr, hs, pow_add]; ring
  refine ⟨⟨r * s, heq⟩, ?_⟩
  simp [heq, coeff_X_pow_mul', hp', hq']

theorem sum {ι : Type*} (s : Finset ι) (p : ι → R[X]) (a : ι → R) (n : ℕ)
    (h : ∀ i ∈ s, Initial (p i) n (a i)) : Initial (∑ i ∈ s, p i) n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (R := R) n
  | @insert i s hi ih =>
    simpa [hi] using (h i (mem_insert_self i s)).add
      (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) (p : ι → R[X]) (n : ι → ℕ) (a : ι → R)
    (h : ∀ i ∈ s, Initial (p i) (n i) (a i)) :
    Initial (∏ i ∈ s, p i) (∑ i ∈ s, n i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (R := R)
  | @insert i s hi ih =>
    simpa [hi] using (h i (mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem sum_unique_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → R[X]) (n : ι → ℕ) (a : ι → R) (j : ι)
    (h : ∀ i, Initial (p i) (n i) (a i)) (hmin : ∀ i, i ≠ j → n j < n i) :
    Initial (∑ i, p i) (n j) (a j) := by
  have hh : ∀ i ∈ (univ : Finset ι), Initial (p i) (n j) (if i = j then a j else 0) := by
    intro i _
    by_cases hij : i = j
    · simpa [hij] using h j
    · simpa [hij] using (h i).lower (hmin i hij)
  simpa using sum univ p (fun i ↦ if i = j then a j else 0) (n j) hh

end Initial

end IntegrableSystems.CubeType.LowestCoefficient
