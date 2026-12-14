/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootNormalize
public import IntegrableSystems.Classification.O2DirectPhase3.DiagCoprimeRestriction

/-!
# Cleared restriction to a Möbius graph

Restricting a four-slot multi-affine form to one graph, with its linear
denominator cleared, gives four univariate coefficient polynomials of degree
at most two. A genuinely quadratic coprime root makes each coefficient pair
a scalar multiple of the root pair. The graph-kernel case is a separate step.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticSlice

open Polynomial DiagTwoSlices

noncomputable section

variable {K : Type*} [Field K]

/-- Restriction of one biaffine coefficient block to a graph, clearing its denominator. -/
def clearedBlock (g : K × K × K × K) (k₀ k₁ k₂ k₃ : K) : Polynomial K :=
  mobDen g * (C k₀ + C k₂ * X) + mobNum g * (C k₁ + C k₃ * X)

/-- The four coefficients after clearing the graph denominator, in order `1,t,c,ct`. -/
def sliceCoefficients (g : K × K × K × K) (k : Fin 16 → K) : Fin 4 → Polynomial K :=
  ![clearedBlock g (k 0) (k 4) (k 8) (k 12),
    clearedBlock g (k 1) (k 5) (k 9) (k 13),
    clearedBlock g (k 2) (k 6) (k 10) (k 14),
    clearedBlock g (k 3) (k 7) (k 11) (k 15)]

/-- The polynomial degree of a cleared biaffine block is at most two. -/
theorem clearedBlock_degree (g : K × K × K × K) (k₀ k₁ k₂ k₃ : K) :
    (clearedBlock g k₀ k₁ k₂ k₃).natDegree ≤ 2 := by
  have hlin (a b : K) : (C a * X + C b : Polynomial K).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  have hlin' (a b : K) : (C a + C b * X : Polynomial K).natDegree ≤ 1 := by
    simpa only [add_comm] using hlin b a
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add (hlin _ _) (hlin' _ _)))
    (natDegree_mul_le.trans (add_le_add (hlin _ _) (hlin' _ _))))

/-- All four cleared coefficients obey the same quadratic bound. -/
theorem sliceCoefficients_degree (g : K × K × K × K) (k : Fin 16 → K) (j : Fin 4) :
    (sliceCoefficients g k j).natDegree ≤ 2 := by
  fin_cases j <;> exact clearedBlock_degree _ _ _ _ _

/-- The cleared restriction identity requires only the graph equation, not division. -/
theorem cleared_evaluation (g : K × K × K × K) (k : Fin 16 → K) (a b c t : K)
    (h : (g.2.2.1 * a + g.2.2.2) * b = g.1 * a + g.2.1) :
    (g.2.2.1 * a + g.2.2.2) * form k a b c t =
      (sliceCoefficients g k 0).eval a + (sliceCoefficients g k 1).eval a * t +
      (sliceCoefficients g k 2).eval a * c + (sliceCoefficients g k 3).eval a * c * t := by
  simp only [sliceCoefficients, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    clearedBlock, mobNum, mobDen, eval_add, eval_mul, eval_C, eval_X]
  unfold form
  linear_combination (k 4 + k 5 * t + k 6 * c + k 7 * c * t + k 12 * a +
    k 13 * a * t + k 14 * a * c + k 15 * a * c * t) * h

/-- An invertible graph has a nonzero denominator polynomial. -/
theorem mobDen_ne_zero {g : K × K × K × K} (hg : gdet g ≠ 0) : mobDen g ≠ 0 := by
  intro hz
  have h0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hz
  have h1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hz
  simp [mobDen] at h0 h1
  exact hg (by simp [gdet, h0, h1])

/-- A homogeneous root on the graph gives two univariate coefficient relations. -/
theorem root_relations [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0)
    (k : Fin 16 → K) (n d : Polynomial K)
    (hroot : ∀ a b c : K, (g.2.2.1 * a + g.2.2.2) * b = g.1 * a + g.2.1 →
      (form k a b c 1 - form k a b c 0) * n.eval a + form k a b c 0 * d.eval a = 0) :
    n * sliceCoefficients g k 1 + d * sliceCoefficients g k 0 = 0 ∧
    n * sliceCoefficients g k 3 + d * sliceCoefficients g k 2 = 0 := by
  have hc (c : K) : n * (sliceCoefficients g k 1 + C c * sliceCoefficients g k 3) +
      d * (sliceCoefficients g k 0 + C c * sliceCoefficients g k 2) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (mobDen_ne_zero hg)
    apply Polynomial.funext
    intro a
    rw [eval_mul, eval_zero]
    by_cases hd : (mobDen g).eval a = 0
    · simp [hd]
    · have hda : g.2.2.1 * a + g.2.2.2 ≠ 0 := by simpa [mobDen] using hd
      let b := (g.1 * a + g.2.1) / (g.2.2.1 * a + g.2.2.2)
      have hb : (g.2.2.1 * a + g.2.2.2) * b = g.1 * a + g.2.1 := by
        dsimp [b]
        field_simp
      have h0 := cleared_evaluation g k a b c 0 hb
      have h1 := cleared_evaluation g k a b c 1 hb
      have hr := hroot a b c hb
      have hz : (n * (sliceCoefficients g k 1 + C c * sliceCoefficients g k 3) +
          d * (sliceCoefficients g k 0 + C c * sliceCoefficients g k 2)).eval a = 0 := by
        simp only [eval_add, eval_mul, eval_C]
        simp only [mul_zero, add_zero, mul_one] at h0 h1
        linear_combination (g.2.2.1 * a + g.2.2.2) * hr - n.eval a * (h1 - h0) - d.eval a * h0
      rw [hz, mul_zero]
  have h0 := hc 0
  have h1 := hc 1
  simp only [C_0, zero_mul, add_zero] at h0
  simp only [C_1, one_mul] at h1
  exact ⟨h0, by linear_combination h1 - h0⟩

/-- A coprime quadratic pair restricts the four coefficients to two scalar parameters. -/
theorem two_parameters_of_quadratic [Infinite K] {g : K × K × K × K} (hg : gdet g ≠ 0)
    (k : Fin 16 → K) {n d : Polynomial K} (hn : n ≠ 0) (hd : d ≠ 0)
    (hcop : IsCoprime n d) (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hroot : ∀ a b c : K, (g.2.2.1 * a + g.2.2.2) * b = g.1 * a + g.2.1 →
      (form k a b c 1 - form k a b c 0) * n.eval a + form k a b c 0 * d.eval a = 0) :
    ∃ α β : K,
      sliceCoefficients g k 0 = -(n * C α) ∧ sliceCoefficients g k 1 = d * C α ∧
      sliceCoefficients g k 2 = -(n * C β) ∧ sliceCoefficients g k 3 = d * C β := by
  have hr := root_relations hg k n d hroot
  obtain ⟨α, hA, hB⟩ := DiagCoprimeRestriction.scalar_of_degree_bound hn hd hcop
    (sliceCoefficients_degree g k 1) (sliceCoefficients_degree g k 0) hdeg hr.1
  obtain ⟨β, hA', hB'⟩ := DiagCoprimeRestriction.scalar_of_degree_bound hn hd hcop
    (sliceCoefficients_degree g k 3) (sliceCoefficients_degree g k 2) hdeg hr.2
  exact ⟨α, β, hB, hA, hB', hA'⟩

/-- The root relation for a genuine odd section agrees with the coefficient form. -/
theorem form_root_of_vanish {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (hv : Q.vars ⊆ ParityPencil.oddSlots) {g : K × K × K × K} {n d : Polynomial K}
    (hr : VanishOnDiagRoot Q g 1 2 n d) (a b c : K)
    (hab : (g.2.2.1 * a + g.2.2.2) * b = g.1 * a + g.2.1) :
    (form (oddCoordinates Q) a b c 1 - form (oddCoordinates Q) a b c 0) * n.eval a +
      form (oddCoordinates Q) a b c 0 * d.eval a = 0 := by
  have he := eq_form_oddCoordinates hQ hv
  have hh := hr ![0, a, b, c, 0, 0, 0, 0] a (by simp) (by simpa using hab)
  rw [he] at hh
  simp [form, O2Direct.evalVarZero, MvPolynomial.pderiv_X] at hh
  simp only [form, mul_one, mul_zero, add_zero]
  linear_combination hh

/-- The two-parameter restriction applies to the actual extracted coefficients. -/
theorem actual_two_parameters [Infinite K] {Q : MvPolynomial (Fin 8) K}
    (hQ : PolyMA Q) (hv : Q.vars ⊆ ParityPencil.oddSlots)
    {g : K × K × K × K} (hg : gdet g ≠ 0) {n d : Polynomial K}
    (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hr : VanishOnDiagRoot Q g 1 2 n d) :
    ∃ α β : K,
      sliceCoefficients g (oddCoordinates Q) 0 = -(n * C α) ∧
      sliceCoefficients g (oddCoordinates Q) 1 = d * C α ∧
      sliceCoefficients g (oddCoordinates Q) 2 = -(n * C β) ∧
      sliceCoefficients g (oddCoordinates Q) 3 = d * C β :=
  two_parameters_of_quadratic hg _ hn hd hcop hdeg (form_root_of_vanish hQ hv hr)

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticSlice
