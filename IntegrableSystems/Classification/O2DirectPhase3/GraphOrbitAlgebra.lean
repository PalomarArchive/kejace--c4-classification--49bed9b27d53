/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MobiusAnnihilatorNormalForm

/-!
# Degree bounds for consecutive Möbius graph factors

The degree argument behind private-graph Lemma 8(c) also compares the
second successor directly: three different active factors cannot divide
a nonzero polynomial of degree at most two in their common active slot.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.GraphOrbitAlgebra

open Function Finset MvPolynomial O2Direct
open FaceLemmaAux MobiusGraphFactor MobiusNormalForm

noncomputable section

variable {K : Type*} [Field K]

/-- The degrees of two relatively prime divisors add below the ambient degree. -/
theorem sum_degree_le_of_relPrime_dvd {f g Q : MvPolynomial (Fin 8) K}
    (hQ : Q ≠ 0) (hfg : IsRelPrime f g) (hf : f ∣ Q) (hg : g ∣ Q) (i : Fin 8) :
    f.degreeOf i + g.degreeOf i ≤ Q.degreeOf i := by
  obtain ⟨R, hR⟩ := hfg.mul_dvd hf hg
  have hn : f ≠ 0 ∧ g ≠ 0 ∧ R ≠ 0 := by
    simpa only [hR, ne_eq, mul_eq_zero, not_or, and_assoc] using hQ
  rw [hR, degreeOf_mul_eq (mul_ne_zero hn.1 hn.2.1) hn.2.2,
    degreeOf_mul_eq hn.1 hn.2.1]
  exact Nat.le_add_right _ _

/-- Two distinct active prime factors force an affine common multiple to vanish. -/
theorem eq_zero_of_two_active_divisors {f g Q : MvPolynomial (Fin 8) K}
    (hf : Irreducible f) (hg : Irreducible g) (hfg : ¬ Associated f g)
    {i : Fin 8} (hfi : i ∈ f.vars) (hgi : i ∈ g.vars)
    (hd : Q.degreeOf i ≤ 1) (hfQ : f ∣ Q) (hgQ : g ∣ Q) : Q = 0 := by
  by_contra hQ
  have hb := sum_degree_le_of_relPrime_dvd hQ
    (hf.isRelPrime_iff_not_dvd.mpr (fun h ↦ hfg (hf.associated_of_dvd hg h))) hfQ hgQ i
  simp only [mem_vars_iff_degreeOf_ne_zero] at hfi hgi
  omega

/-- A third active irreducible divisor of a quadratic is associate to one of two distinct ones. -/
theorem associated_of_three_active_divisors {f g h Q : MvPolynomial (Fin 8) K}
    (hf : Irreducible f) (hg : Irreducible g) (hh : Irreducible h)
    (hfg : ¬ Associated f g) {i : Fin 8}
    (hfi : i ∈ f.vars) (hgi : i ∈ g.vars) (hhi : i ∈ h.vars)
    (hQ : Q ≠ 0) (hd : Q.degreeOf i ≤ 2)
    (hfQ : f ∣ Q) (hgQ : g ∣ Q) (hhQ : h ∣ Q) :
    Associated h f ∨ Associated h g := by
  by_contra! hn
  have hc : IsRelPrime f g ∧ IsRelPrime f h ∧ IsRelPrime g h :=
    ⟨hf.isRelPrime_iff_not_dvd.mpr (fun hd ↦ hfg (hf.associated_of_dvd hg hd)),
     (hh.isRelPrime_iff_not_dvd.mpr (fun hd ↦ hn.1 (hh.associated_of_dvd hf hd))).symm,
     (hh.isRelPrime_iff_not_dvd.mpr (fun hd ↦ hn.2 (hh.associated_of_dvd hg hd))).symm⟩
  have hb := sum_degree_le_of_relPrime_dvd hQ
    (hc.2.1.mul_left hc.2.2) (hc.1.mul_dvd hfQ hgQ) hhQ i
  rw [degreeOf_mul_eq hf.ne_zero hg.ne_zero] at hb
  simp only [mem_vars_iff_degreeOf_ne_zero] at hfi hgi hhi
  omega

/-- Graph association is independent of the chosen pair of slots. -/
theorem associated_graph_relocate {m n : K × K × K × K}
    (h : Associated (mobGraph m 0 4) (mobGraph n 0 4)) (i j : Fin 8) :
    Associated (mobGraph m i j) (mobGraph n i j) := by
  simpa [mobGraph] using h.map
    (rename (fun k : Fin 8 ↦ if k = 0 then i else if k = 4 then j else k))

/-- An opposite-slot graph cannot divide an irreducible full-support rule. -/
theorem graph_not_dvd_full {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hvars : P.vars = univ)
    {m : K × K × K × K} (hm : gdet m ≠ 0) : ¬ mobGraph m 3 7 ∣ P := by
  intro hd
  exact
    let hi := irreducible_mobGraph hm (by decide : (3 : Fin 8) ≠ 7)
    (by decide : (0 : Fin 8) ∉ ({3, 7} : Finset (Fin 8)))
      ((vars_mobGraph hm (by decide : (3 : Fin 8) ≠ 7)) ▸
        (vars_subset_of_dvd hi.ne_zero (hi.associated_of_dvd hP hd).symm.dvd)
          (hvars.symm ▸ mem_univ (0 : Fin 8)))

/-- The cleared opposite-root equation of a full irreducible rule is nonzero. -/
theorem annihilator_ne_zero {P : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {m : K × K × K × K} (hm : gdet m ≠ 0) : annihilator P m ≠ 0 := by
  intro hQ
  have he := pencil_identity (pderiv 7 P) (evalVarZero 7 P) hm
  change pderiv 7 P * X 7 + evalVarZero 7 P =
    (C (gdet m)⁻¹ * (C m.1 * pderiv 7 P + C m.2.2.1 * evalVarZero 7 P)) *
      mobGraph m 3 7 + C (gdet m)⁻¹ * (C m.1 - C m.2.2.1 * X 7) *
      annihilator P m at he
  rw [← eq_pderiv_mul_X_add_of_deg_le_one (hMA 7), hQ, mul_zero, add_zero] at he
  exact graph_not_dvd_full hP hvars hm
    ⟨C (gdet m)⁻¹ * (C m.1 * pderiv 7 P + C m.2.2.1 * evalVarZero 7 P),
      he.trans (mul_comm _ _)⟩

/-- A Möbius annihilator is still affine in any slot outside its input. -/
theorem annihilator_degree_four_le {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (m : K × K × K × K) : (annihilator P m).degreeOf 4 ≤ 1 := by
  have hc (a b : K) : (C a * X 3 + C b : MvPolynomial (Fin 8) K).degreeOf 4 ≤ 0 :=
    (degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_C_mul_le _ _ _).trans (by simp [degreeOf_X])) (by simp))
  exact (degreeOf_add_le _ _ _).trans (max_le
    ((degreeOf_mul_le _ _ _).trans
      (Nat.add_le_add (hc _ _) ((evalVarZero_eq_evalSetZero 7 P).symm ▸
        ((degreeOf_evalSetZero_le {7} P 4).trans (hMA 4)))))
    ((degreeOf_mul_le _ _ _).trans
      (Nat.add_le_add (hc _ _) ((degreeOf_pderiv_le_self 7 4 P).trans (hMA 4)))))

private theorem evalVarZero_of_notMem {i : Fin 8} {Q : MvPolynomial (Fin 8) K}
    (hi : i ∉ Q.vars) : evalVarZero i Q = Q := by
  have e : aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) i 0) Q = aeval X Q :=
    aeval_congr_vars fun j hj ↦ update_of_ne (fun (e : j = i) ↦ hi (e ▸ hj)) _ _
  rw [evalVarZero, e, aeval_X_left_apply]

/-- A supported graph normal form gives its exact annihilator multiple. -/
theorem annihilator_normal_form {α h Γ : MvPolynomial (Fin 8) K}
    (hα : (7 : Fin 8) ∉ α.vars) (hh : (7 : Fin 8) ∉ h.vars)
    (m : K × K × K × K) :
    annihilator (α * mobGraph m 3 7 + h * Γ) m = h * annihilator Γ m := by
  simp only [annihilator, pderiv_mul,
    pderiv_eq_zero_of_notMem_vars hα, pderiv_eq_zero_of_notMem_vars hh,
    evalVarZero, map_add, map_mul]
  rw [show aeval (update X 7 0) α = α from evalVarZero_of_notMem hα,
    show aeval (update X 7 0) h = h from evalVarZero_of_notMem hh]
  simp [mobGraph, numerator, denominator]
  ring

/-- Distinct active face factors cannot transfer to the same output graph. -/
theorem output_graphs_not_associated {P h g α Γ β Δ : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hh : Irreducible h) (hg : Irreducible g) (h4 : (4 : Fin 8) ∈ h.vars)
    (g4 : (4 : Fin 8) ∈ g.vars) (h7 : (7 : Fin 8) ∉ h.vars)
    (g7 : (7 : Fin 8) ∉ g.vars) (hfg : ¬ Associated h g)
    {m n : K × K × K × K} (hm : gdet m ≠ 0)
    (hα : (7 : Fin 8) ∉ α.vars) (hβ : (7 : Fin 8) ∉ β.vars)
    (he : P = α * mobGraph m 3 7 + h * Γ)
    (he' : P = β * mobGraph n 3 7 + g * Δ) :
    ¬ Associated (mobGraph m 0 4) (mobGraph n 0 4) := by
  intro hass
  obtain ⟨u, hu⟩ := associated_graph_relocate hass 3 7
  obtain ⟨c, _, hcu⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [← hu, hcu] at he'
  have hβc : (7 : Fin 8) ∉ (β * C c).vars :=
    fun hv ↦ hβ (by
      simpa only [vars_C, union_empty] using vars_mul β (C c) hv)
  have he'' : P = (β * C c) * mobGraph m 3 7 + g * Δ := by
    linear_combination he'
  have hd : h ∣ annihilator P m ∧ g ∣ annihilator P m :=
    ⟨⟨annihilator Γ m, by rw [he, annihilator_normal_form hα h7]⟩,
     ⟨annihilator Δ m, by rw [he'', annihilator_normal_form hβc g7]⟩⟩
  exact annihilator_ne_zero hP hMA hvars hm
    (eq_zero_of_two_active_divisors hh hg hfg h4 g4
      (annihilator_degree_four_le hMA m) hd.1 hd.2)

end

end IntegrableSystems.CubeType.O2DirectPhase3.GraphOrbitAlgebra
