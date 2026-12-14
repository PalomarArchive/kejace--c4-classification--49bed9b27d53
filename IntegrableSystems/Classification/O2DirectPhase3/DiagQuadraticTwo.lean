/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagQuadraticCross
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotProjectiveFibres
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Closure from two root surfaces with a quadratic root

The first graph is between slots 1 and 2, the second between 1 and 3.
Both root functions use slot 1 as their parameter. In this fixed orientation,
a quadratic first root and a coprime second root of degree at most two suffice.
No cube-consistency hypothesis or third surface is used.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticTwo

open MvPolynomial Finset ParityPencil DiagRootLinear
open DiagQuadraticImage DiagQuadraticKernel DiagQuadraticCross

noncomputable section

variable {K : Type*} [Field K]

/-- The odd section space with two fixed common-source root surfaces. -/
def twoRootSpace (g h : K × K × K × K) (n d p q : Polynomial K) :
    Submodule K (MvPolynomial (Fin 8) K) :=
  blockMA oddSlots ⊓ rootSpace g 1 2 n d ⊓ rootSpace h 1 3 p q

instance finiteDimensional_twoRootSpace (g h : K × K × K × K) (n d p q : Polynomial K) :
    FiniteDimensional K (twoRootSpace g h n d p q) := by
  unfold twoRootSpace
  infer_instance

/-- Even-coordinate sections preserve both root surfaces. -/
theorem freeze_mem_twoRootSpace [Infinite K] {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g h : K × K × K × K} {n d p q : Polynomial K}
    (hr1 : VanishOnDiagRoot P g 1 2 n d) (hr2 : VanishOnDiagRoot P h 1 3 p q)
    (z : Fin 8 → K) : freezePoly evenSlots z P ∈ twoRootSpace g h n d p q := by
  have hv : (freezePoly evenSlots z P).vars ⊆ oddSlots := by
    intro j hj
    have hnot := (mem_sdiff.mp (vars_freezePoly_subset evenSlots z P hj)).2
    exact (show evenSlotsᶜ = oddSlots by decide) ▸ mem_compl.mpr hnot
  exact ⟨⟨⟨polyMA_freezePoly hP evenSlots z, hv⟩,
    vanishOnDiagRoot_freezePoly hr1 (by decide) (by decide) (by decide) z⟩,
    vanishOnDiagRoot_freezePoly hr2 (by decide) (by decide) (by decide) z⟩

/-- Two quadratic roots with a common source give an at-most-two-dimensional space. -/
theorem finrank_twoRootSpace_le_two [Infinite K]
    {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0)
    {n d p q : Polynomial K} (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop' : IsCoprime p q)
    (hdeg' : p.natDegree = 2 ∨ q.natDegree = 2) :
    Module.finrank K (twoRootSpace g h n d p q) ≤ 2 := by
  apply finrank_le_two_of_graph_kernel_zero _ hg hn hd hcop hdeg
  · intro Q hQ
    exact hQ.1.1.1
  · intro Q hQ
    exact hQ.1.1.2
  · intro Q hQ
    exact hQ.1.2
  · intro Q hQ hdiv
    exact eq_zero_of_graph_dvd_of_quadratic hg hh hQ.1.1.1 hQ.1.1.2
      hp hq hcop' hdeg' hdiv hQ.2

/-- The two-quadratic dimension bound reconstructs the full polynomial. -/
theorem parityRankLE2_of_two_quadratic [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0)
    {n d p q : Polynomial K} (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop' : IsCoprime p q)
    (hdeg' : p.natDegree = 2 ∨ q.natDegree = 2)
    (hr1 : VanishOnDiagRoot P g 1 2 n d) (hr2 : VanishOnDiagRoot P h 1 3 p q) :
    ParityRankLE2 P := by
  obtain ⟨f, hf⟩ := exists_injective_pair
    (finrank_twoRootSpace_le_two hg hh hn hd hcop hdeg hp hq hcop' hdeg')
  exact parityRankLE2_of_sections_injective_pair hP (twoRootSpace g h n d p q)
    (fun _ hQ ↦ hQ.1.1) (fun S ↦ freeze_mem_twoRootSpace hP hr1 hr2 (boolVec S)) f hf

/-- An irreducible full-support rule cannot have a two-slot graph as a factor. -/
theorem graph_not_dvd_irreducible_full {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hP : PolyMA P) (hvars : P.vars = univ)
    {g : K × K × K × K} (hg : gdet g ≠ 0) : ¬ mobGraph g 1 2 ∣ P := by
  rintro ⟨L, he⟩
  rcases hirr.isUnit_or_isUnit he with hG | hL
  · obtain ⟨r, _, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hG
    have hv := (DiagGraphKernel.endpoints_mem_vars hg (by decide : (1 : Fin 8) ≠ 2)).1
    simp [hr] at hv
  · obtain ⟨r, _, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hL
    have hA := OneSlotProjectiveFibres.slope_ne_zero (hP 7) (hvars ▸ mem_univ (7 : Fin 8))
    apply hA
    rw [he, hr]
    simp [mobGraph, pderiv_X]

/-- A quadratic first root and affine second pair force a common factor of the full rule. -/
theorem graph_dvd_of_quadratic_affine_full [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0)
    {n d p q : Polynomial K} (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) (hpq : ¬(p = 0 ∧ q = 0))
    (hr1 : VanishOnDiagRoot P g 1 2 n d) (hr2 : VanishOnDiagRoot P h 1 3 p q) :
    mobGraph g 1 2 ∣ P := by
  rw [eq_sum_bool_sections hP evenSlots]
  apply Finset.dvd_sum
  intro S _
  have hS := freeze_mem_twoRootSpace hP hr1 hr2 (boolVec S)
  exact dvd_mul_of_dvd_right (graph_dvd_of_quadratic_affine hS.1.1.1 hS.1.1.2
    hg hh hn hd hcop hdeg hp hq hpq hS.1.2 hS.2) _

/-- In the fixed common-source orientation, a quadratic first root closes the rule. -/
theorem parityRankLE2_of_quadratic_first [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hP : PolyMA P)
    (hvars : P.vars = univ) {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0)
    {n d p q : Polynomial K} (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop' : IsCoprime p q)
    (hpdeg : p.natDegree ≤ 2) (hqdeg : q.natDegree ≤ 2)
    (hr1 : VanishOnDiagRoot P g 1 2 n d) (hr2 : VanishOnDiagRoot P h 1 3 p q) :
    ParityRankLE2 P := by
  by_cases hlin : p.natDegree ≤ 1 ∧ q.natDegree ≤ 1
  · exact (graph_not_dvd_irreducible_full hirr hP hvars hg
      (graph_dvd_of_quadratic_affine_full hP hg hh hn hd hcop hdeg hlin.1 hlin.2
        (fun hz ↦ hp hz.1) hr1 hr2)).elim
  · exact parityRankLE2_of_two_quadratic hP hg hh hn hd hcop hdeg hp hq hcop'
      (by omega) hr1 hr2

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagQuadraticTwo
