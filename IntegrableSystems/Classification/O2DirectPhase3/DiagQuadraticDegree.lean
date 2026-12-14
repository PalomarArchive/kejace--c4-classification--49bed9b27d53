/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagCoprimeRestriction
public import IntegrableSystems.Classification.O2DirectPhase3.DiagQuadraticSlice

/-!
# Degree separation for quadratic roots

A coprime quadratic pair admits no nonzero relation with affine coefficients.
The numerator and denominator of an invertible Möbius map are independent.
These polynomial statements avoid rational-function evaluation at poles.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticDegree

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- A relation below the degree of a coprime pair has zero coefficients. -/
theorem eq_zero_of_strict_degree_bound {n d A B : Polynomial K} {N : ℕ}
    (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hA : A.natDegree < N) (hB : B.natDegree < N)
    (hdeg : n.natDegree = N ∨ d.natDegree = N) (h : n * A + d * B = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨L, heA, heB⟩ := DiagCoprimeRestriction.pair_factor hd hcop h
  have hL : L = 0 := by
    by_contra hL
    rcases hdeg with hnN | hdN
    · rw [heB, natDegree_neg, natDegree_mul hn hL, hnN] at hB
      omega
    · rw [heA, natDegree_mul hd hL, hdN] at hA
      omega
  exact ⟨by simpa [hL] using heA, by simpa [hL] using heB⟩

/-- A quadratic reduced root differs from every nonzero affine pair. -/
theorem quadratic_cross_ne_zero {n d p q : Polynomial K}
    (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) (hpq : ¬(p = 0 ∧ q = 0)) :
    d * p - n * q ≠ 0 := by
  intro hz
  have he : n * q + d * (-p) = 0 := by linear_combination -hz
  have hh := eq_zero_of_strict_degree_bound hn hd hcop
    (by omega : q.natDegree < 2) (by simpa using (show p.natDegree < 2 by omega)) hdeg he
  exact hpq ⟨neg_eq_zero.mp hh.2, hh.1⟩

/-- Invertibility makes the numerator and denominator linearly independent. -/
theorem mob_linear_independent {g : K × K × K × K} (hg : gdet g ≠ 0) {a b : K}
    (h : C a * mobDen g + C b * mobNum g = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) h
  have h1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h
  simp [mobNum, mobDen] at h0 h1
  have ha : gdet g * a = 0 := by
    unfold gdet
    linear_combination g.1 * h0 - g.2.1 * h1
  have hb : gdet g * b = 0 := by
    unfold gdet
    linear_combination g.2.2.2 * h1 - g.2.2.1 * h0
  exact ⟨(mul_eq_zero.mp ha).resolve_left hg, (mul_eq_zero.mp hb).resolve_left hg⟩

/-- A scalar linear combination of the graph numerator and denominator is affine. -/
theorem mob_linear_degree (g : K × K × K × K) (a b : K) :
    (C a * mobDen g + C b * mobNum g).natDegree ≤ 1 := by
  have hlin (x y : K) : (C x * X + C y : Polynomial K).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (by simpa [mobDen] using hlin g.2.2.1 g.2.2.2))
    (natDegree_mul_le.trans (by simpa [mobNum] using hlin g.1 g.2.1)))

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticDegree
