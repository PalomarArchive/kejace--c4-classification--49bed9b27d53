/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagGraphKernel
public import Mathlib.RingTheory.EuclideanDomain

/-!
# Polynomial representatives of diagonal roots

A diagonal-root identity is graph divisibility of a single polynomial.
This permits cancellation of a common polynomial factor from a homogeneous
root pair, including at the exceptional source values where that factor
vanishes. Reduced representatives then come from the polynomial gcd.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagRootNormalize

open Function Finset MvPolynomial O2Direct ParityPencil DiagGraphKernel

noncomputable section

variable {K : Type*} [Field K]

/-- The polynomial whose restriction to the diagonal is the homogeneous root identity. -/
def rootPolynomial (P : MvPolynomial (Fin 8) K) (u : Fin 8) (n d : Polynomial K) :
    MvPolynomial (Fin 8) K :=
  pderiv 7 P * n.toMvPolynomial u + evalVarZero 7 P * d.toMvPolynomial u

/-- Evaluation of the root polynomial is the defining homogeneous expression. -/
theorem eval_rootPolynomial (P : MvPolynomial (Fin 8) K) (u : Fin 8)
    (n d : Polynomial K) (x : Fin 8 → K) :
    MvPolynomial.eval x (rootPolynomial P u n d) =
      MvPolynomial.eval x (pderiv 7 P) * n.eval (x u) +
        MvPolynomial.eval x (evalVarZero 7 P) * d.eval (x u) := by
  simp [rootPolynomial]

/-- Graph divisibility is exactly the diagonal-root predicate over an infinite field. -/
theorem vanish_iff_graph_dvd [Infinite K] {P : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0) {u v : Fin 8} (huv : u ≠ v)
    {n d : Polynomial K} :
    VanishOnDiagRoot P g u v n d ↔ mobGraph g u v ∣ rootPolynomial P u n d := by
  constructor
  · intro h
    apply mobGraph_dvd_of_eval hg huv ∅
    intro x _ _ hx
    rw [eval_rootPolynomial]
    exact h x (x u) rfl hx
  · rintro ⟨L, he⟩ x a hu hg
    have hz : MvPolynomial.eval x (mobGraph g u v) = 0 := by
      simp only [mobGraph, map_sub, map_add, map_mul, eval_C, eval_X, hu]
      exact sub_eq_zero.mpr hg
    have h := congrArg (MvPolynomial.eval x) he
    simpa only [eval_rootPolynomial, hu, map_mul, hz, zero_mul] using h

/-- A nonzero common polynomial multiplier has no effect on a diagonal-root identity. -/
theorem cancel_common_factor [Infinite K] {P : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0) {u v : Fin 8} (huv : u ≠ v)
    {f n d : Polynomial K} (hf : f ≠ 0) :
    VanishOnDiagRoot P g u v (f * n) (f * d) ↔ VanishOnDiagRoot P g u v n d := by
  constructor
  · intro h
    apply (vanish_iff_graph_dvd hg huv).mpr
    apply dvd_of_weighted_vanish hg huv hf
    intro x hx
    have hr := h x (x u) rfl hx
    rw [eval_rootPolynomial]
    simp only [Polynomial.eval_mul] at hr
    linear_combination hr
  · intro h x a hu hx
    have hr := h x a hu hx
    simp only [Polynomial.eval_mul]
    linear_combination f.eval a * hr

/-- Every nonzero polynomial pair has a coprime representative without increasing degrees. -/
theorem exists_coprime_pair {n d : Polynomial K} (hpair : ¬(n = 0 ∧ d = 0)) :
    ∃ f n' d' : Polynomial K, f ≠ 0 ∧ IsCoprime n' d' ∧
      n = f * n' ∧ d = f * d' ∧ n'.natDegree ≤ n.natDegree ∧
      d'.natDegree ≤ d.natDegree ∧ ¬(n' = 0 ∧ d' = 0) := by
  classical
  let f := GCDMonoid.gcd n d
  have hf : f ≠ 0 := fun hz ↦ hpair ((gcd_eq_zero_iff n d).mp hz)
  have hn : n = f * (n / f) := (EuclideanDomain.mul_div_cancel' hf (gcd_dvd_left n d)).symm
  have hd : d = f * (d / f) := (EuclideanDomain.mul_div_cancel' hf (gcd_dvd_right n d)).symm
  have hdeg {q q' : Polynomial K} (hq : q = f * q') : q'.natDegree ≤ q.natDegree := by
    by_cases hz : q' = 0
    · simp [hz]
    · rw [hq, Polynomial.natDegree_mul hf hz]
      omega
  refine ⟨f, n / f, d / f, hf, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hf,
    hn, hd, hdeg hn, hdeg hd, ?_⟩
  rintro ⟨hn0, hd0⟩
  exact hpair ⟨hn.trans (by rw [hn0, mul_zero]), hd.trans (by rw [hd0, mul_zero])⟩

/-- Coprime normalization preserves the full pointwise diagonal-root predicate. -/
theorem exists_coprime_root [Infinite K] {P : MvPolynomial (Fin 8) K}
    {g : K × K × K × K} (hg : gdet g ≠ 0) {u v : Fin 8} (huv : u ≠ v)
    {n d : Polynomial K} (hpair : ¬(n = 0 ∧ d = 0))
    (hr : VanishOnDiagRoot P g u v n d) :
    ∃ n' d' : Polynomial K, IsCoprime n' d' ∧ ¬(n' = 0 ∧ d' = 0) ∧
      n'.natDegree ≤ n.natDegree ∧ d'.natDegree ≤ d.natDegree ∧
      VanishOnDiagRoot P g u v n' d' := by
  obtain ⟨f, n', d', hf, hcop, hn, hd, hdn, hdd, hpair'⟩ := exists_coprime_pair hpair
  refine ⟨n', d', hcop, hpair', hdn, hdd, ?_⟩
  exact (cancel_common_factor hg huv hf).mp (by simpa only [hn, hd] using hr)

/-- A homogeneous polynomial pair represents a constant projective point. -/
def IsConstantPair (n d : Polynomial K) : Prop :=
  ∃ n₀ d₀ : K, ¬(n₀ = 0 ∧ d₀ = 0) ∧ Polynomial.C d₀ * n - Polynomial.C n₀ * d = 0

/-- A nonconstant projective pair has nonzero numerator and denominator. -/
theorem nonconstant_ne_zero {n d : Polynomial K} (h : ¬ IsConstantPair n d) : n ≠ 0 ∧ d ≠ 0 := by
  constructor
  · intro hn
    exact h ⟨0, 1, by simp, by simp [hn]⟩
  · intro hd
    exact h ⟨1, 0, by simp, by simp [hd]⟩

/-- Constancy is unchanged when a nonzero common factor is removed. -/
theorem constant_cancel_common_factor {f n d : Polynomial K} (hf : f ≠ 0) :
    IsConstantPair (f * n) (f * d) ↔ IsConstantPair n d := by
  constructor
  · rintro ⟨n₀, d₀, hnd, he⟩
    refine ⟨n₀, d₀, hnd, (mul_eq_zero.mp ?_).resolve_left hf⟩
    linear_combination he
  · rintro ⟨n₀, d₀, hnd, he⟩
    refine ⟨n₀, d₀, hnd, ?_⟩
    linear_combination f * he

/-- A nonzero pair of affine polynomials is either constant projectively
or exactly the numerator and denominator of an invertible Möbius map. -/
theorem affine_pair_dichotomy {n d : Polynomial K} (hpair : ¬(n = 0 ∧ d = 0))
    (hn : n.natDegree ≤ 1) (hd : d.natDegree ≤ 1) :
    IsConstantPair n d ∨ ∃ g : K × K × K × K,
      gdet g ≠ 0 ∧ n = mobNum g ∧ d = mobDen g := by
  obtain ⟨p, q, hn⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hn
  obtain ⟨r, s, hd⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hd
  by_cases hg : p * s - q * r = 0
  · left
    by_cases hp : p = 0
    · by_cases hr : r = 0
      · refine ⟨q, s, ?_, ?_⟩
        · rintro ⟨hq, hs⟩
          exact hpair ⟨by simp [hn, hp, hq], by simp [hd, hr, hs]⟩
        · simp [hn, hd, hp, hr, mul_comm]
      · refine ⟨p, r, fun hh ↦ hr hh.2, ?_⟩
        rw [hn, hd]
        have hh : Polynomial.C (p * s - q * r) = (0 : Polynomial K) := by rw [hg, map_zero]
        simp only [map_sub, map_mul] at hh
        linear_combination -hh
    · refine ⟨p, r, fun hh ↦ hp hh.1, ?_⟩
      rw [hn, hd]
      have hh : Polynomial.C (p * s - q * r) = (0 : Polynomial K) := by rw [hg, map_zero]
      simp only [map_sub, map_mul] at hh
      linear_combination -hh
  · exact Or.inr ⟨(p, q, r, s), hg, hn, hd⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagRootNormalize
