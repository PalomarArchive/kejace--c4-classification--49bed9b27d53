/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagQuadraticDegree
public import IntegrableSystems.Classification.O2DirectPhase3.DiagQuadraticImage

/-!
# A second quadratic root kills the graph kernel

For the two surfaces with a common source coordinate, a graph-divisible odd
section has a bilinear cofactor. A second coprime quadratic root forces that
cofactor to vanish. The pointwise cancellations use invertible graph matrices,
so poles do not require extra assumptions.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticKernel

open MvPolynomial Finset DiagTwoSlices DiagQuadraticDegree

noncomputable section

variable {K : Type*} [Field K]

/-- A multi-affine polynomial supported in the last two odd slots is bilinear. -/
theorem exists_bilinear_form {L : MvPolynomial (Fin 8) K} (hL : PolyMA L)
    (hv : L.vars ⊆ {3, 7}) :
    ∃ l₀ l₁ l₂ l₃ : K, L = C l₀ + C l₁ * X 7 + C l₂ * X 3 + C l₃ * X 3 * X 7 := by
  refine ⟨Multiaffine.recover L ∅, Multiaffine.recover L {7},
    Multiaffine.recover L {3}, Multiaffine.recover L {3, 7}, ?_⟩
  have hs : ({3, 7} : Finset (Fin 8)).powerset = {∅, {7}, {3}, {3, 7}} := by decide
  conv_lhs => rw [block_expansion hL hv, hs]
  simp (disch := decide) [Finset.sum_insert, Finset.prod_insert]
  ring

/-- The free second coordinate cancels a graph factor from a bilinear root identity. -/
theorem bilinear_root_of_graph_product
    {g h : K × K × K × K} (hg : gdet g ≠ 0)
    {Q : MvPolynomial (Fin 8) K} {l₀ l₁ l₂ l₃ : K} {n d : Polynomial K}
    (he : Q = mobGraph g 1 2 * (C l₀ + C l₁ * X 7 + C l₂ * X 3 + C l₃ * X 3 * X 7))
    (hr : VanishOnDiagRoot Q h 1 3 n d) (a c : K)
    (hac : (h.2.2.1 * a + h.2.2.2) * c = h.1 * a + h.2.1) :
    (l₁ + l₃ * c) * n.eval a + (l₀ + l₂ * c) * d.eval a = 0 := by
  have hr0 := hr ![0, a, 0, c, 0, 0, 0, 0] a (by simp) (by simpa using hac)
  have hr1 := hr ![0, a, 1, c, 0, 0, 0, 0] a (by simp) (by simpa using hac)
  rw [he] at hr0 hr1
  simp [mobGraph, O2Direct.evalVarZero, pderiv_X] at hr0 hr1
  have hz : gdet g * ((l₁ + l₃ * c) * n.eval a + (l₀ + l₂ * c) * d.eval a) = 0 := by
    unfold gdet
    linear_combination g.1 * (hr1 - hr0) + g.2.2.1 * hr0
  exact (mul_eq_zero.mp hz).resolve_left hg

/-- Clearing the second graph turns a bilinear root identity into affine
univariate coefficients. -/
theorem bilinear_polynomial_relation [Infinite K]
    {h : K × K × K × K} (hh : gdet h ≠ 0) (l₀ l₁ l₂ l₃ : K)
    (n d : Polynomial K)
    (hr : ∀ a c : K, (h.2.2.1 * a + h.2.2.2) * c = h.1 * a + h.2.1 →
      (l₁ + l₃ * c) * n.eval a + (l₀ + l₂ * c) * d.eval a = 0) :
    n * (Polynomial.C l₁ * mobDen h + Polynomial.C l₃ * mobNum h) +
      d * (Polynomial.C l₀ * mobDen h + Polynomial.C l₂ * mobNum h) = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left (DiagQuadraticSlice.mobDen_ne_zero hh)
  apply Polynomial.funext
  intro a
  rw [Polynomial.eval_mul, Polynomial.eval_zero]
  by_cases hd : (mobDen h).eval a = 0
  · simp [hd]
  · have hd' : h.2.2.1 * a + h.2.2.2 ≠ 0 := by simpa [mobDen] using hd
    let c := (h.1 * a + h.2.1) / (h.2.2.1 * a + h.2.2.2)
    have hc : (h.2.2.1 * a + h.2.2.2) * c = h.1 * a + h.2.1 := by
      dsimp [c]
      field_simp
    have hz := hr a c hc
    have he : (n * (Polynomial.C l₁ * mobDen h + Polynomial.C l₃ * mobNum h) +
        d * (Polynomial.C l₀ * mobDen h + Polynomial.C l₂ * mobNum h)).eval a = 0 := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        mobDen, mobNum, Polynomial.eval_X]
      linear_combination (h.2.2.1 * a + h.2.2.2) * hz -
        (l₃ * n.eval a + l₂ * d.eval a) * hc
    rw [he, mul_zero]

/-- A graph-divisible odd section with a second quadratic root is zero. -/
theorem eq_zero_of_graph_dvd_of_quadratic [Infinite K]
    {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0)
    {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (hv : Q.vars ⊆ ParityPencil.oddSlots)
    {n d : Polynomial K} (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hdiv : mobGraph g 1 2 ∣ Q) (hr : VanishOnDiagRoot Q h 1 3 n d) : Q = 0 := by
  obtain ⟨L, he, hL, hLv⟩ := DiagGraphKernel.factor_free hg (by decide) hQ hdiv
  have hLvars : L.vars ⊆ {3, 7} := by
    intro j hj
    have hh := mem_sdiff.mp (hLv hj)
    have hjodd := hv hh.1
    simp only [ParityPencil.oddSlots, mem_insert, mem_singleton] at hjodd hh ⊢
    tauto
  obtain ⟨l₀, l₁, l₂, l₃, hLf⟩ := exists_bilinear_form hL hLvars
  have he' : Q = mobGraph g 1 2 * (C l₀ + C l₁ * X 7 + C l₂ * X 3 + C l₃ * X 3 * X 7) := by
    rw [he, hLf]
  have hp := bilinear_polynomial_relation hh l₀ l₁ l₂ l₃ n d
    (bilinear_root_of_graph_product hg he' hr)
  have hz := eq_zero_of_strict_degree_bound hn hd hcop
    (Nat.lt_succ_of_le (mob_linear_degree h l₁ l₃))
    (Nat.lt_succ_of_le (mob_linear_degree h l₀ l₂)) hdeg hp
  obtain ⟨h1, h3⟩ := mob_linear_independent hh hz.1
  obtain ⟨h0, h2⟩ := mob_linear_independent hh hz.2
  simp [he', h0, h1, h2, h3]

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticKernel
