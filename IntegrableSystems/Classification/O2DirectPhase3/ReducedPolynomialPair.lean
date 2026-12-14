/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.CoprimePairBounds
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Final reduction of a bounded multivariate polynomial pair over the same field

Given `a, b : MvPolynomial σ K` over a field `K` with `b ≠ 0`, we extract a reduced pair
`a₀, b₀ : MvPolynomial σ K` over the same field `K` satisfying:

1. `b₀ ≠ 0` and `IsRelPrime a₀ b₀` (using `IsRelPrime`, not Bézout `IsCoprime`);
2. the cross-multiplication identity `a₀ * b = b₀ * a`;
3. variable-wise degree bounds `a₀.degreeOf i ≤ a.degreeOf i` and
   `b₀.degreeOf i ≤ b.degreeOf i` for every `i : σ` (handling `a = 0` uniformly and
   avoiding division by a zero `gcd`).

As an evaluation consequence, for any injective ring homomorphism
`e : MvPolynomial σ K →+* L` into a field `L`, the quotient `e a / e b` is represented by
a relatively prime pair `(a₀, b₀)` with surviving evaluated denominator `e b₀ ≠ 0` and
inherited variable-wise degree bounds (in particular, separate degree `≤ 1`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.ReducedPolynomialPair

open MvPolynomial

noncomputable section

variable {σ K : Type*} [Field K]

/-- Every pair `(a, b)` of multivariate polynomials over a field `K` with `b ≠ 0` reduces
over `K` to a relatively prime pair `(a₀, b₀)` with `b₀ ≠ 0`, cross identity `a₀ * b = b₀ * a`,
and variable-wise degree bounds inherited from `(a, b)` (including the case `a = 0`). -/
theorem exists_reduced_pair {a b : MvPolynomial σ K} (hb : b ≠ 0) :
    ∃ a₀ b₀ : MvPolynomial σ K,
      b₀ ≠ 0 ∧
      IsRelPrime a₀ b₀ ∧
      a₀ * b = b₀ * a ∧
      ∀ i : σ, a₀.degreeOf i ≤ a.degreeOf i ∧ b₀.degreeOf i ≤ b.degreeOf i := by
  let _ : GCDMonoid (MvPolynomial σ K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ K)
  obtain ⟨a₀, b₀, ha_eq, hb_eq, hgcd_unit⟩ := extract_gcd a b
  have hb₀ : b₀ ≠ 0 := by
    intro h
    apply hb
    rw [hb_eq, h, mul_zero]
  have hrel : IsRelPrime a₀ b₀ := gcd_isUnit_iff_isRelPrime.mp hgcd_unit
  have hcross : a₀ * b = b₀ * a := by
    calc
      a₀ * b = a₀ * (gcd a b * b₀) := congrArg (fun q ↦ a₀ * q) hb_eq
      _ = gcd a b * (a₀ * b₀) := mul_left_comm _ _ _
      _ = gcd a b * (b₀ * a₀) := by rw [mul_comm a₀ b₀]
      _ = b₀ * (gcd a b * a₀) := (mul_left_comm _ _ _).symm
      _ = b₀ * a := by rw [← ha_eq]
  have hdeg : ∀ i : σ, a₀.degreeOf i ≤ a.degreeOf i ∧ b₀.degreeOf i ≤ b.degreeOf i :=
    fun i ↦ CoprimePairBounds.degreeOf_pair_le_of_mul_eq hrel hcross hb i
  exact ⟨a₀, b₀, hb₀, hrel, hcross, hdeg⟩

/-- Specialization of `exists_reduced_pair` to separately affine (`degreeOf ≤ 1`) pairs. -/
theorem exists_reduced_pair_separatelyAffine {a b : MvPolynomial σ K} (hb : b ≠ 0)
    (ha_deg : ∀ i : σ, a.degreeOf i ≤ 1) (hb_deg : ∀ i : σ, b.degreeOf i ≤ 1) :
    ∃ a₀ b₀ : MvPolynomial σ K,
      b₀ ≠ 0 ∧
      IsRelPrime a₀ b₀ ∧
      a₀ * b = b₀ * a ∧
      (∀ i : σ, a₀.degreeOf i ≤ 1) ∧
      (∀ i : σ, b₀.degreeOf i ≤ 1) := by
  obtain ⟨a₀, b₀, hb₀, hrel, hcross, hdeg⟩ := exists_reduced_pair hb
  exact ⟨a₀, b₀, hb₀, hrel, hcross,
    fun i ↦ (hdeg i).1.trans (ha_deg i),
    fun i ↦ (hdeg i).2.trans (hb_deg i)⟩

/-- Evaluation consequence for any injective ring homomorphism `e : MvPolynomial σ K →+* L`
into a field `L`: given `b ≠ 0`, the quotient `e a / e b` is represented by a relatively
prime pair `(a₀, b₀)` with `b₀ ≠ 0`, surviving evaluated denominator `e b₀ ≠ 0`,
`a₀ * b = b₀ * a`, and inherited variable-wise degree bounds. -/
theorem exists_reduced_pair_eval_div {L : Type*} [Field L]
    (e : MvPolynomial σ K →+* L) (he : Function.Injective e)
    {a b : MvPolynomial σ K} (hb : b ≠ 0) :
    ∃ a₀ b₀ : MvPolynomial σ K,
      b₀ ≠ 0 ∧
      e b₀ ≠ 0 ∧
      IsRelPrime a₀ b₀ ∧
      a₀ * b = b₀ * a ∧
      e a / e b = e a₀ / e b₀ ∧
      ∀ i : σ, a₀.degreeOf i ≤ a.degreeOf i ∧ b₀.degreeOf i ≤ b.degreeOf i := by
  obtain ⟨a₀, b₀, hb₀, hrel, hcross, hdeg⟩ := exists_reduced_pair hb
  have heb : e b ≠ 0 := fun h ↦ hb (he (h.trans (map_zero e).symm))
  have heb₀ : e b₀ ≠ 0 := fun h ↦ hb₀ (he (h.trans (map_zero e).symm))
  have hquot : e a / e b = e a₀ / e b₀ := by
    have heq : e a₀ * e b = e b₀ * e a := by
      rw [← map_mul, ← map_mul, hcross]
    apply mul_right_cancel₀ heb
    apply mul_right_cancel₀ heb₀
    calc
      e a / e b * e b * e b₀ = e a * e b₀ := by
        rw [div_eq_mul_inv, inv_mul_cancel_right₀ heb]
      _ = e b₀ * e a := mul_comm _ _
      _ = e a₀ * e b := heq.symm
      _ = e a₀ * (e b₀)⁻¹ * e b₀ * e b := by
        rw [inv_mul_cancel_right₀ heb₀]
      _ = e a₀ / e b₀ * e b * e b₀ := by
        rw [div_eq_mul_inv, mul_right_comm]
  exact ⟨a₀, b₀, hb₀, heb₀, hrel, hcross, hquot, hdeg⟩

/-- Variant of `exists_reduced_pair_eval_div` assuming `e b ≠ 0` directly. -/
theorem exists_reduced_pair_eval_div_of_eval_ne_zero {L : Type*} [Field L]
    (e : MvPolynomial σ K →+* L) (he : Function.Injective e)
    {a b : MvPolynomial σ K} (heb : e b ≠ 0) :
    ∃ a₀ b₀ : MvPolynomial σ K,
      b₀ ≠ 0 ∧
      e b₀ ≠ 0 ∧
      IsRelPrime a₀ b₀ ∧
      a₀ * b = b₀ * a ∧
      e a / e b = e a₀ / e b₀ ∧
      ∀ i : σ, a₀.degreeOf i ≤ a.degreeOf i ∧ b₀.degreeOf i ≤ b.degreeOf i := by
  have hb : b ≠ 0 := fun h ↦ heb (by rw [h, map_zero])
  exact exists_reduced_pair_eval_div e he hb

/-- Evaluation consequence specialized to separately affine (`degreeOf ≤ 1`) bounds. -/
theorem exists_reduced_separatelyAffine_pair_eval_div {L : Type*} [Field L]
    (e : MvPolynomial σ K →+* L) (he : Function.Injective e)
    {a b : MvPolynomial σ K} (hb : b ≠ 0)
    (ha_deg : ∀ i : σ, a.degreeOf i ≤ 1) (hb_deg : ∀ i : σ, b.degreeOf i ≤ 1) :
    ∃ a₀ b₀ : MvPolynomial σ K,
      b₀ ≠ 0 ∧
      e b₀ ≠ 0 ∧
      IsRelPrime a₀ b₀ ∧
      a₀ * b = b₀ * a ∧
      e a / e b = e a₀ / e b₀ ∧
      (∀ i : σ, a₀.degreeOf i ≤ 1) ∧
      (∀ i : σ, b₀.degreeOf i ≤ 1) := by
  obtain ⟨a₀, b₀, hb₀, heb₀, hrel, hcross, hquot, hdeg⟩ :=
    exists_reduced_pair_eval_div e he hb
  exact ⟨a₀, b₀, hb₀, heb₀, hrel, hcross, hquot,
    fun i ↦ (hdeg i).1.trans (ha_deg i),
    fun i ↦ (hdeg i).2.trans (hb_deg i)⟩

/-- Variant of `exists_reduced_separatelyAffine_pair_eval_div` assuming `e b ≠ 0` directly. -/
theorem exists_reduced_separatelyAffine_pair_eval_div_of_eval_ne_zero {L : Type*} [Field L]
    (e : MvPolynomial σ K →+* L) (he : Function.Injective e)
    {a b : MvPolynomial σ K} (heb : e b ≠ 0)
    (ha_deg : ∀ i : σ, a.degreeOf i ≤ 1) (hb_deg : ∀ i : σ, b.degreeOf i ≤ 1) :
    ∃ a₀ b₀ : MvPolynomial σ K,
      b₀ ≠ 0 ∧
      e b₀ ≠ 0 ∧
      IsRelPrime a₀ b₀ ∧
      a₀ * b = b₀ * a ∧
      e a / e b = e a₀ / e b₀ ∧
      (∀ i : σ, a₀.degreeOf i ≤ 1) ∧
      (∀ i : σ, b₀.degreeOf i ≤ 1) := by
  have hb : b ≠ 0 := fun h ↦ heb (by rw [h, map_zero])
  exact exists_reduced_separatelyAffine_pair_eval_div e he hb ha_deg hb_deg

end

end IntegrableSystems.CubeType.O2DirectPhase3.ReducedPolynomialPair
