/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.GraphOrbitAlgebra

/-!
# Polynomial decomposition along two distinct graph factors

This is the polynomial coefficient argument of the reviewed private-graph
Lemma 8(c). Two scalar evaluation functionals select the graph components.
Their remainder is divisible by both active face factors and is affine in
slot 4, so it vanishes. Dividing out the face factors leaves nonzero
separately affine coefficients on slots 1, 2, 5 and 6.

The argument works over an infinite field once the two supported normal
forms are given. It does not assume generic agreement in this algebraic step.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.TwoGraphDecomposition
open Function Finset MvPolynomial O2Direct FaceLemmaAux MobiusGraphFactor GraphOrbitAlgebra
noncomputable section
variable {K : Type*} [Field K]

/-- The first-order slice operator; it agrees with evaluation for an affine slot. -/
def slotSlice (i : Fin 8) (c : K) (P : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K := evalVarZero i P + C c * pderiv i P

/-- Apply the first-order slice operators in slots 7 and 3. -/
def pairSlice (u : Fin 8 → K) (P : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K := slotSlice 3 (u 3) (slotSlice 7 (u 7) P)

/-- The first-order slice operator is additive. -/
theorem slotSlice_add (i : Fin 8) (c : K) (P Q : MvPolynomial (Fin 8) K) :
    slotSlice i c (P + Q) = slotSlice i c P + slotSlice i c Q := by
  simp only [slotSlice, evalVarZero, map_add, mul_add, add_add_add_comm]

private theorem evalZero_eq {i : Fin 8} {P : MvPolynomial (Fin 8) K}
    (hi : i ∉ P.vars) : evalVarZero i P = P := by
  have e : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i 0) P = aeval X P :=
    aeval_congr_vars fun j hj ↦ update_of_ne (fun (e : j = i) ↦ hi (e ▸ hj)) _ _
  rw [evalVarZero, e, aeval_X_left_apply]

/-- A factor omitting the sliced slot passes through the slice operator. -/
theorem slotSlice_mul_left (i : Fin 8) (c : K) (P Q : MvPolynomial (Fin 8) K)
    (hi : i ∉ P.vars) : slotSlice i c (P * Q) = P * slotSlice i c Q := by
  simp only [slotSlice, evalVarZero, map_mul, pderiv_mul,
    pderiv_eq_zero_of_notMem_vars hi,
    show aeval (update X i 0) P = P from evalZero_eq hi, zero_mul, zero_add, mul_add, mul_left_comm]

/-- The two-slot slice operator is additive. -/
theorem pairSlice_add (u : Fin 8 → K) (P Q : MvPolynomial (Fin 8) K) :
    pairSlice u (P + Q) = pairSlice u P + pairSlice u Q := by
  simp only [pairSlice, slotSlice_add]

/-- A factor omitting both graph slots passes through the two-slot operator. -/
theorem pairSlice_mul_left (u : Fin 8 → K) (P Q : MvPolynomial (Fin 8) K)
    (h3 : (3 : Fin 8) ∉ P.vars) (h7 : (7 : Fin 8) ∉ P.vars) :
    pairSlice u (P * Q) = P * pairSlice u Q := by
  simp only [pairSlice, slotSlice_mul_left _ _ _ _ h7, slotSlice_mul_left _ _ _ _ h3]

/-- A first-order slice never increases any variable degree. -/
theorem slotSlice_degree_le (i j : Fin 8) (c : K) (P : MvPolynomial (Fin 8) K) :
    (slotSlice i c P).degreeOf j ≤ P.degreeOf j := by
  exact (degreeOf_add_le _ _ _).trans (max_le
    ((evalVarZero_eq_evalSetZero i P).symm ▸ degreeOf_evalSetZero_le {i} P j)
    ((degreeOf_C_mul_le _ _ _).trans (degreeOf_pderiv_le_self i j P)))

/-- A first-order slice introduces no new variables. -/
theorem slotSlice_vars_subset (i : Fin 8) (c : K) (P : MvPolynomial (Fin 8) K) :
    (slotSlice i c P).vars ⊆ P.vars := by
  exact (vars_add_subset _ _).trans (union_subset (vars_evalVarZero_subset i P)
    ((show (C c * pderiv i P).vars ⊆ (pderiv i P).vars by
      simpa only [vars_C, empty_union] using vars_mul (C c) (pderiv i P)).trans
        (vars_pderiv_subset i P)))

/-- Slicing an affine slot removes that slot. -/
theorem notMem_slotSlice {i : Fin 8} (c : K) {P : MvPolynomial (Fin 8) K}
    (hP : P.degreeOf i ≤ 1) : i ∉ (slotSlice i c P).vars := by
  exact fun hi ↦ (not_or.mpr ⟨notMem_vars_evalVarZero i P,
    fun hv ↦ notMem_vars_pderiv_of_deg_le_one hP (by
      simpa only [vars_C, empty_union] using vars_mul (C c) (pderiv i P) hv)⟩)
        (mem_union.mp (vars_add_subset _ _ hi))

/-- The two-slot operator never increases any variable degree. -/
theorem pairSlice_degree_le (u : Fin 8 → K) (j : Fin 8) (P : MvPolynomial (Fin 8) K) :
    (pairSlice u P).degreeOf j ≤ P.degreeOf j := by
  exact (slotSlice_degree_le 3 j _ _).trans (slotSlice_degree_le 7 j _ _)

/-- On a separately affine polynomial, the two-slot operator omits slots 3 and 7. -/
theorem pairSlice_vars_subset (u : Fin 8 → K) {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) : (pairSlice u P).vars ⊆ {0, 1, 2, 4, 5, 6} := by
  have h3 : (3 : Fin 8) ∉ (pairSlice u P).vars :=
    notMem_slotSlice (u 3) ((slotSlice_degree_le 7 3 (u 7) P).trans (hP 3))
  have h7 : (7 : Fin 8) ∉ (pairSlice u P).vars := fun hi ↦
    notMem_slotSlice (u 7) (hP 7) (slotSlice_vars_subset 3 (u 3) _ hi)
  exact fun i hi ↦ (by decide : ∀ i : Fin 8, i ≠ 3 → i ≠ 7 →
    i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8))) i
      (fun he ↦ h3 (he ▸ hi)) (fun he ↦ h7 (he ▸ hi))

/-- The two-slot operator evaluates an opposite-slot graph to a constant. -/
theorem pairSlice_graph (u : Fin 8 → K) (m : K × K × K × K) :
    pairSlice u (mobGraph m 3 7) = C (eval u (mobGraph m 3 7)) := by
  simp [pairSlice, slotSlice, mobGraph, evalVarZero]
  ring

/-- A nonzero polynomial over an infinite field has a nonzero evaluation. -/
theorem exists_eval_ne_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : P ≠ 0) :
    ∃ u : Fin 8 → K, eval u P ≠ 0 := by
  simpa only [not_forall, map_zero] using
    (mt (MvPolynomial.funext (p := P) (q := 0)) hP)

/-- Distinct irreducible polynomials have a nonsingular two-evaluation minor. -/
theorem exists_eval_minor [Infinite K] {L M : MvPolynomial (Fin 8) K}
    (hL : Irreducible L) (hM : Irreducible M) (hne : ¬ Associated L M) :
    ∃ u v : Fin 8 → K, eval u L * eval v M - eval v L * eval u M ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_eval_ne_zero hL.ne_zero
  by_contra! h
  have he : M = L * C (eval u M / eval u L) := by
    apply MvPolynomial.funext
    exact fun v ↦ by
      simpa only [map_mul, eval_C, mul_div_assoc] using
        (show eval v M = eval v L * eval u M / eval u L from
          (eq_div_iff hu).mpr ((mul_comm _ _).trans (sub_eq_zero.mp (h u v))))
  exact hne (hL.associated_of_dvd hM ⟨C (eval u M / eval u L), he⟩)

/-- A constant linear combination of two two-slot slice operators. -/
def pairFunctional (u v : Fin 8 → K) (r s : K) (P : MvPolynomial (Fin 8) K) :
    MvPolynomial (Fin 8) K := C r * pairSlice u P + C s * pairSlice v P

/-- The graph coefficient functional is additive. -/
theorem pairFunctional_add (u v : Fin 8 → K) (r s : K)
    (P Q : MvPolynomial (Fin 8) K) :
    pairFunctional u v r s (P + Q) =
      pairFunctional u v r s P + pairFunctional u v r s Q := by
  simp only [pairFunctional, pairSlice_add, mul_add, add_add_add_comm]

/-- A factor omitting both graph slots passes through the coefficient functional. -/
theorem pairFunctional_mul_left (u v : Fin 8 → K) (r s : K)
    (P Q : MvPolynomial (Fin 8) K)
    (h3 : (3 : Fin 8) ∉ P.vars) (h7 : (7 : Fin 8) ∉ P.vars) :
    pairFunctional u v r s (P * Q) = P * pairFunctional u v r s Q := by
  simp only [pairFunctional, pairSlice_mul_left _ _ _ h3 h7, mul_add, mul_left_comm]

/-- The coefficient functional acts on a graph by its two scalar evaluations. -/
theorem pairFunctional_graph (u v : Fin 8 → K) (r s : K) (m : K × K × K × K) :
    pairFunctional u v r s (mobGraph m 3 7) =
      C (r * eval u (mobGraph m 3 7) + s * eval v (mobGraph m 3 7)) := by
  simp only [pairFunctional, pairSlice_graph, map_add, map_mul]

/-- The coefficient functional never increases a variable degree. -/
theorem pairFunctional_degree_le (u v : Fin 8 → K) (r s : K)
    (P : MvPolynomial (Fin 8) K) (j : Fin 8) :
    (pairFunctional u v r s P).degreeOf j ≤ P.degreeOf j := by
  exact (degreeOf_add_le _ _ _).trans (max_le
    ((degreeOf_C_mul_le _ _ _).trans (pairSlice_degree_le u j P))
    ((degreeOf_C_mul_le _ _ _).trans (pairSlice_degree_le v j P)))

/-- On a separately affine polynomial, the coefficient functional omits slots 3 and 7. -/
theorem pairFunctional_vars_subset (u v : Fin 8 → K) (r s : K)
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) :
    (pairFunctional u v r s P).vars ⊆ {0, 1, 2, 4, 5, 6} := by
  exact (vars_add_subset _ _).trans (union_subset
    ((show (C r * pairSlice u P).vars ⊆ (pairSlice u P).vars by
      simpa only [vars_C, empty_union] using vars_mul (C r) (pairSlice u P)).trans
        (pairSlice_vars_subset u hP))
    ((show (C s * pairSlice v P).vars ⊆ (pairSlice v P).vars by
      simpa only [vars_C, empty_union] using vars_mul (C s) (pairSlice v P)).trans
        (pairSlice_vars_subset v hP)))

/-- The functional extracts the graph component and preserves the face-factor remainder. -/
theorem pairFunctional_normal_form (u v : Fin 8 → K) (r s : K)
    (α h Γ : MvPolynomial (Fin 8) K) (m : K × K × K × K)
    (hα3 : (3 : Fin 8) ∉ α.vars) (hα7 : (7 : Fin 8) ∉ α.vars)
    (hh3 : (3 : Fin 8) ∉ h.vars) (hh7 : (7 : Fin 8) ∉ h.vars) :
    pairFunctional u v r s (α * mobGraph m 3 7 + h * Γ) =
      α * C (r * eval u (mobGraph m 3 7) + s * eval v (mobGraph m 3 7)) +
      h * pairFunctional u v r s Γ := by
  simp only [pairFunctional_add, pairFunctional_mul_left _ _ _ _ _ _ hα3 hα7,
    pairFunctional_mul_left _ _ _ _ _ _ hh3 hh7, pairFunctional_graph]

/-- Multiplication by an opposite-slot graph does not increase the degree in slot 4. -/
theorem graph_mul_degree_four_le (Q : MvPolynomial (Fin 8) K) (m : K × K × K × K) :
    (Q * mobGraph m 3 7).degreeOf 4 ≤ Q.degreeOf 4 := by
  simpa only [show (mobGraph m 3 7).degreeOf 4 = 0 from
    (by simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using
      (show (4 : Fin 8) ∉ (mobGraph m 3 7).vars from fun hv ↦ by
        simpa using vars_mobGraphGen_subset m 3 7 hv)), add_zero] using
        degreeOf_mul_le 4 Q (mobGraph m 3 7)

/-- Dual graph selectors reconstruct the rule: two distinct active face factors force
the affine reconstruction remainder to vanish. Both coefficient divisibilities are retained. -/
theorem decomposition_of_selectors {P h g α Γ β Δ : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hh : Irreducible h) (hg : Irreducible g)
    (hfg : ¬ Associated h g) (h4 : (4 : Fin 8) ∈ h.vars) (g4 : (4 : Fin 8) ∈ g.vars)
    (hhs : h.vars ⊆ {0, 1, 2, 4, 5, 6}) (hgs : g.vars ⊆ {0, 1, 2, 4, 5, 6})
    (hαs : α.vars ⊆ {0, 1, 2, 4, 5, 6}) (hβs : β.vars ⊆ {0, 1, 2, 4, 5, 6})
    {m n : K × K × K × K}
    (he : P = α * mobGraph m 3 7 + h * Γ)
    (he' : P = β * mobGraph n 3 7 + g * Δ)
    (u v : Fin 8 → K) (r s t w : K)
    (hm1 : r * eval u (mobGraph m 3 7) + s * eval v (mobGraph m 3 7) = 1)
    (hn0 : r * eval u (mobGraph n 3 7) + s * eval v (mobGraph n 3 7) = 0)
    (hm0 : t * eval u (mobGraph m 3 7) + w * eval v (mobGraph m 3 7) = 0)
    (hn1 : t * eval u (mobGraph n 3 7) + w * eval v (mobGraph n 3 7) = 1) :
    P = pairFunctional u v r s P * mobGraph m 3 7 +
        pairFunctional u v t w P * mobGraph n 3 7 ∧
      g ∣ pairFunctional u v r s P ∧ h ∣ pairFunctional u v t w P := by
  have hf (Q : MvPolynomial (Fin 8) K) (hs : Q.vars ⊆ {0, 1, 2, 4, 5, 6}) :
      (3 : Fin 8) ∉ Q.vars ∧ (7 : Fin 8) ∉ Q.vars :=
    ⟨fun hv ↦ by simpa using hs hv, fun hv ↦ by simpa using hs hv⟩
  have ha : pairFunctional u v r s P = α + h * pairFunctional u v r s Γ := by
    rw [he, pairFunctional_normal_form _ _ _ _ _ _ _ _
      (hf α hαs).1 (hf α hαs).2 (hf h hhs).1 (hf h hhs).2, hm1, map_one, mul_one]
  have hb : pairFunctional u v t w P = h * pairFunctional u v t w Γ := by
    rw [he, pairFunctional_normal_form _ _ _ _ _ _ _ _
      (hf α hαs).1 (hf α hαs).2 (hf h hhs).1 (hf h hhs).2, hm0, map_zero, mul_zero,
      zero_add]
  have ha' : pairFunctional u v r s P = g * pairFunctional u v r s Δ := by
    rw [he', pairFunctional_normal_form _ _ _ _ _ _ _ _
      (hf β hβs).1 (hf β hβs).2 (hf g hgs).1 (hf g hgs).2, hn0, map_zero, mul_zero,
      zero_add]
  have hb' : pairFunctional u v t w P = β + g * pairFunctional u v t w Δ := by
    rw [he', pairFunctional_normal_form _ _ _ _ _ _ _ _
      (hf β hβs).1 (hf β hβs).2 (hf g hgs).1 (hf g hgs).2, hn1, map_one, mul_one]
  have hhR : h ∣ P - pairFunctional u v r s P * mobGraph m 3 7 -
      pairFunctional u v t w P * mobGraph n 3 7 :=
    ⟨Γ - pairFunctional u v r s Γ * mobGraph m 3 7 -
      pairFunctional u v t w Γ * mobGraph n 3 7, by
        linear_combination he - mobGraph m 3 7 * ha - mobGraph n 3 7 * hb⟩
  have hgR : g ∣ P - pairFunctional u v r s P * mobGraph m 3 7 -
      pairFunctional u v t w P * mobGraph n 3 7 :=
    ⟨Δ - pairFunctional u v r s Δ * mobGraph m 3 7 -
      pairFunctional u v t w Δ * mobGraph n 3 7, by
        linear_combination he' - mobGraph m 3 7 * ha' - mobGraph n 3 7 * hb'⟩
  have hd (a b : K) (k : K × K × K × K) :
      (pairFunctional u v a b P * mobGraph k 3 7).degreeOf 4 ≤ 1 :=
    (graph_mul_degree_four_le _ k).trans ((pairFunctional_degree_le u v a b P 4).trans
      (hMA 4))
  have hR := eq_zero_of_two_active_divisors hh hg hfg h4 g4
    ((degreeOf_sub_le _ _ _).trans (max_le
      ((degreeOf_sub_le _ _ _).trans (max_le (hMA 4) (hd r s m))) (hd t w n))) hhR hgR
  exact ⟨by linear_combination hR,
    ⟨pairFunctional u v r s Δ, ha'⟩, ⟨pairFunctional u v t w Γ, hb⟩⟩

/-- A nonzero two-by-two determinant supplies the two dual coefficient rows. -/
theorem exists_selector_scalars (a b c d : K) (hd : a * d - b * c ≠ 0) :
    ∃ r s t w : K, r * a + s * b = 1 ∧ r * c + s * d = 0 ∧
      t * a + w * b = 0 ∧ t * c + w * d = 1 := by
  refine ⟨d / (a * d - b * c), -c / (a * d - b * c),
    -b / (a * d - b * c), a / (a * d - b * c), ?_, ?_, ?_, ?_⟩
  · linear_combination mul_inv_cancel₀ hd
  · ring
  · ring
  · linear_combination mul_inv_cancel₀ hd

/-- Two supported graph normal forms yield a polynomial graph decomposition over
an infinite field, retaining separate affinity, supports and face-factor divisibilities. -/
theorem exists_supported_decomposition [Infinite K]
    {P h g α Γ β Δ : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hh : Irreducible h) (hg : Irreducible g)
    (hfg : ¬ Associated h g) (h4 : (4 : Fin 8) ∈ h.vars) (g4 : (4 : Fin 8) ∈ g.vars)
    (hhs : h.vars ⊆ {0, 1, 2, 4, 5, 6}) (hgs : g.vars ⊆ {0, 1, 2, 4, 5, 6})
    (hαs : α.vars ⊆ {0, 1, 2, 4, 5, 6}) (hβs : β.vars ⊆ {0, 1, 2, 4, 5, 6})
    {m n : K × K × K × K} (hm : gdet m ≠ 0) (hn : gdet n ≠ 0)
    (hmn : ¬ Associated (mobGraph m 3 7) (mobGraph n 3 7))
    (he : P = α * mobGraph m 3 7 + h * Γ)
    (he' : P = β * mobGraph n 3 7 + g * Δ) :
    ∃ a b : MvPolynomial (Fin 8) K,
      P = a * mobGraph m 3 7 + b * mobGraph n 3 7 ∧ g ∣ a ∧ h ∣ b ∧
      PolyMA a ∧ PolyMA b ∧
      a.vars ⊆ {0, 1, 2, 4, 5, 6} ∧ b.vars ⊆ {0, 1, 2, 4, 5, 6} := by
  obtain ⟨u, v, hδ⟩ := exists_eval_minor
    (irreducible_mobGraph hm (by decide : (3 : Fin 8) ≠ 7))
    (irreducible_mobGraph hn (by decide : (3 : Fin 8) ≠ 7)) hmn
  obtain ⟨r, s, t, w, hm1, hn0, hm0, hn1⟩ := exists_selector_scalars _ _ _ _ hδ
  obtain ⟨heq, hga, hhb⟩ := decomposition_of_selectors hMA hh hg hfg h4 g4
    hhs hgs hαs hβs he he' u v r s t w hm1 hn0 hm0 hn1
  exact ⟨pairFunctional u v r s P, pairFunctional u v t w P, heq, hga, hhb,
    fun i ↦ (pairFunctional_degree_le u v r s P i).trans (hMA i),
    fun i ↦ (pairFunctional_degree_le u v t w P i).trans (hMA i),
    pairFunctional_vars_subset u v r s hMA, pairFunctional_vars_subset u v t w hMA⟩

/-- Dividing a separately affine six-slot coefficient by a factor active in slots
0 and 4 leaves a separately affine coefficient supported on the four middle slots. -/
theorem quotient_supported {a h q : MvPolynomial (Fin 8) K}
    (hh : h ≠ 0) (h0 : (0 : Fin 8) ∈ h.vars) (h4 : (4 : Fin 8) ∈ h.vars)
    (ha : a = h * q) (hMA : PolyMA a) (hs : a.vars ⊆ {0, 1, 2, 4, 5, 6}) :
    PolyMA q ∧ q.vars ⊆ {1, 2, 5, 6} := by
  by_cases hq : q = 0
  · exact ⟨fun i ↦ by simp [hq], by simp [hq]⟩
  have hd (i : Fin 8) : h.degreeOf i + q.degreeOf i = a.degreeOf i := by
    rw [ha, degreeOf_mul_eq hh hq]
  have hv : q.vars ⊆ a.vars := fun i hi ↦ mem_vars_iff_degreeOf_ne_zero.mpr (by
    have := mem_vars_iff_degreeOf_ne_zero.mp hi
    have := hd i
    omega)
  have hfree (i : Fin 8) (hi : i ∈ h.vars) : i ∉ q.vars := by
    have hhi := mem_vars_iff_degreeOf_ne_zero.mp hi
    have hdi := hd i
    have hmi := hMA i
    simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using
      (show q.degreeOf i = 0 by omega)
  exact ⟨fun i ↦ by have := hd i; have := hMA i; omega,
    fun i hi ↦ (by decide : ∀ i : Fin 8,
      i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8)) → i ≠ 0 → i ≠ 4 →
      i ∈ ({1, 2, 5, 6} : Finset (Fin 8))) i (hs (hv hi))
        (fun he ↦ hfree 0 h0 (he ▸ hi)) (fun he ↦ hfree 4 h4 (he ▸ hi))⟩

/-- For an irreducible full-support rule, two distinct supported graph normal forms
have nonzero, separately affine polynomial coefficients on slots 1, 2, 5 and 6. -/
theorem two_term_of_normal_forms [Infinite K]
    {P h g α Γ β Δ : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hh : Irreducible h) (hg : Irreducible g) (hfg : ¬ Associated h g)
    (h0 : (0 : Fin 8) ∈ h.vars) (h4 : (4 : Fin 8) ∈ h.vars)
    (g0 : (0 : Fin 8) ∈ g.vars) (g4 : (4 : Fin 8) ∈ g.vars)
    (hhs : h.vars ⊆ {0, 4}) (hgs : g.vars ⊆ {0, 4})
    (hαs : α.vars ⊆ {0, 1, 2, 4, 5, 6}) (hβs : β.vars ⊆ {0, 1, 2, 4, 5, 6})
    {m n : K × K × K × K} (hm : gdet m ≠ 0) (hn : gdet n ≠ 0)
    (hmn : ¬ Associated (mobGraph m 3 7) (mobGraph n 3 7))
    (he : P = α * mobGraph m 3 7 + h * Γ)
    (he' : P = β * mobGraph n 3 7 + g * Δ) :
    ∃ q r : MvPolynomial (Fin 8) K,
      P = g * q * mobGraph m 3 7 + h * r * mobGraph n 3 7 ∧
      q ≠ 0 ∧ r ≠ 0 ∧ q.vars ⊆ {1, 2, 5, 6} ∧ r.vars ⊆ {1, 2, 5, 6} ∧
      PolyMA q ∧ PolyMA r := by
  obtain ⟨a, b, heq, hga, hhb, ham, hbm, has, hbs⟩ := exists_supported_decomposition
    hMA hh hg hfg h4 g4 (hhs.trans (by decide)) (hgs.trans (by decide))
    hαs hβs hm hn hmn he he'
  have hnz : a ≠ 0 ∧ b ≠ 0 :=
    ⟨fun hz ↦ graph_not_dvd_full hP hvars hn ⟨b, by simpa [hz, mul_comm] using heq⟩,
     fun hz ↦ graph_not_dvd_full hP hvars hm ⟨a, by simpa [hz, mul_comm] using heq⟩⟩
  obtain ⟨⟨q, hq⟩, ⟨r, hr⟩⟩ := And.intro hga hhb
  obtain ⟨⟨hqm, hqs⟩, ⟨hrm, hrs⟩⟩ := And.intro
    (quotient_supported hg.ne_zero g0 g4 hq ham has)
    (quotient_supported hh.ne_zero h0 h4 hr hbm hbs)
  exact ⟨q, r, by simpa only [hq, hr] using heq,
    fun hz ↦ hnz.1 (by simpa [hz] using hq),
    fun hz ↦ hnz.2 (by simpa [hz] using hr), hqs, hrs, hqm, hrm⟩

/-- Distinctness of face graphs persists on the opposite graph slots. -/
theorem not_associated_graph_opposite {m n : K × K × K × K}
    (h : ¬ Associated (mobGraph m 0 4) (mobGraph n 0 4)) :
    ¬ Associated (mobGraph m 3 7) (mobGraph n 3 7) := by
  exact fun hn ↦ h (by
    simpa [mobGraph] using hn.map
      (rename (fun k : Fin 8 ↦ if k = 3 then 0 else if k = 7 then 4 else k)))

/-- Associated face graphs differ on the opposite slots by a constant scalar. -/
theorem associated_graph_scalar {m n : K × K × K × K}
    (h : Associated (mobGraph m 0 4) (mobGraph n 0 4)) :
    ∃ c : K, mobGraph n 3 7 = C c * mobGraph m 3 7 := by
  obtain ⟨u, hu⟩ := associated_graph_relocate h 3 7
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c, by rw [← hu, hc, mul_comm]⟩

end
end IntegrableSystems.CubeType.O2DirectPhase3.TwoGraphDecomposition
