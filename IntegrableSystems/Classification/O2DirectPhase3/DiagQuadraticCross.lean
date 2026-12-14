/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagQuadraticKernel

/-!
# A quadratic root and an affine root force a common graph factor

The two surfaces have the same source coordinate. Their cleared restrictions
can be compared at their intersection without assuming independent values for
functions of that coordinate.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticCross

open Polynomial DiagTwoSlices DiagQuadraticSlice DiagQuadraticDegree DiagQuadraticImage

noncomputable section

variable {K : Type*} [Field K]

/-- The second surface's homogeneous root identity in actual coefficient coordinates. -/
theorem form_root_of_vanish_13 {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q)
    (hv : Q.vars ⊆ ParityPencil.oddSlots) {h : K × K × K × K} {p q : Polynomial K}
    (hr : VanishOnDiagRoot Q h 1 3 p q) (a b c : K)
    (hac : (h.2.2.1 * a + h.2.2.2) * c = h.1 * a + h.2.1) :
    (form (oddCoordinates Q) a b c 1 - form (oddCoordinates Q) a b c 0) * p.eval a +
      form (oddCoordinates Q) a b c 0 * q.eval a = 0 := by
  have he := eq_form_oddCoordinates hQ hv
  have hh := hr ![0, a, b, c, 0, 0, 0, 0] a (by simp) (by simpa using hac)
  rw [he] at hh
  simp [form, O2Direct.evalVarZero, MvPolynomial.pderiv_X] at hh
  simp only [form, mul_one, mul_zero, add_zero]
  linear_combination hh

/-- Comparing two actual restrictions gives a polynomial product identity. -/
theorem restriction_cross [Infinite K] {Q : MvPolynomial (Fin 8) K}
    (hQ : PolyMA Q) (hv : Q.vars ⊆ ParityPencil.oddSlots)
    {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0)
    {n d p q : Polynomial K} {α β : K}
    (h0 : sliceCoefficients g (oddCoordinates Q) 0 = -(n * C α))
    (h1 : sliceCoefficients g (oddCoordinates Q) 1 = d * C α)
    (h2 : sliceCoefficients g (oddCoordinates Q) 2 = -(n * C β))
    (h3 : sliceCoefficients g (oddCoordinates Q) 3 = d * C β)
    (hr : VanishOnDiagRoot Q h 1 3 p q) :
    (d * p - n * q) * (C α * mobDen h + C β * mobNum h) = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left
    (mul_ne_zero (mobDen_ne_zero hg) (mobDen_ne_zero hh))
  apply Polynomial.funext
  intro a
  rw [eval_mul, eval_mul, eval_zero]
  by_cases hdg : (mobDen g).eval a = 0
  · simp [hdg]
  by_cases hdh : (mobDen h).eval a = 0
  · simp [hdh]
  have hdg' : g.2.2.1 * a + g.2.2.2 ≠ 0 := by simpa [mobDen] using hdg
  have hdh' : h.2.2.1 * a + h.2.2.2 ≠ 0 := by simpa [mobDen] using hdh
  let b := (g.1 * a + g.2.1) / (g.2.2.1 * a + g.2.2.2)
  let c := (h.1 * a + h.2.1) / (h.2.2.1 * a + h.2.2.2)
  have hb : (g.2.2.1 * a + g.2.2.2) * b = g.1 * a + g.2.1 := by
    dsimp [b]
    field_simp
  have hc : (h.2.2.1 * a + h.2.2.2) * c = h.1 * a + h.2.1 := by
    dsimp [c]
    field_simp
  have he0 := cleared_evaluation g (oddCoordinates Q) a b c 0 hb
  have he1 := cleared_evaluation g (oddCoordinates Q) a b c 1 hb
  rw [h0, h1, h2, h3] at he0 he1
  simp only [eval_neg, eval_mul, eval_C, mul_zero, add_zero, mul_one] at he0 he1
  have hroot := form_root_of_vanish_13 hQ hv hr a b c hc
  have hz : ((d * p - n * q) * (C α * mobDen h + C β * mobNum h)).eval a = 0 := by
    simp only [eval_mul, eval_sub, eval_add, eval_C, mobDen, mobNum, eval_X]
    linear_combination
      (g.2.2.1 * a + g.2.2.2) * (h.2.2.1 * a + h.2.2.2) * hroot -
      (h.2.2.1 * a + h.2.2.2) * p.eval a * (he1 - he0) -
      (h.2.2.1 * a + h.2.2.2) * q.eval a * he0 -
      β * (d.eval a * p.eval a - n.eval a * q.eval a) * hc
  rw [hz, mul_zero]

/-- Every section with a quadratic root and an affine root is graph-divisible. -/
theorem graph_dvd_of_quadratic_affine [Infinite K]
    {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (hv : Q.vars ⊆ ParityPencil.oddSlots)
    {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0)
    {n d p q : Polynomial K} (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) (hpq : ¬(p = 0 ∧ q = 0))
    (hr1 : VanishOnDiagRoot Q g 1 2 n d) (hr2 : VanishOnDiagRoot Q h 1 3 p q) :
    mobGraph g 1 2 ∣ Q := by
  obtain ⟨α, β, h0, h1, h2, h3⟩ := actual_two_parameters hQ hv hg hn hd hcop hdeg hr1
  have hz := restriction_cross hQ hv hg hh h0 h1 h2 h3 hr2
  have hl := (mul_eq_zero.mp hz).resolve_left
    (quadratic_cross_ne_zero hn hd hcop hdeg hp hq hpq)
  obtain ⟨ha, hb⟩ := mob_linear_independent hh hl
  apply graph_dvd_of_slice_zero hg hQ hv
  funext j
  fin_cases j
  · simpa [sliceMap, ha] using h0
  · simpa [sliceMap, ha] using h1
  · simpa [sliceMap, hb] using h2
  · simpa [sliceMap, hb] using h3

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticCross
