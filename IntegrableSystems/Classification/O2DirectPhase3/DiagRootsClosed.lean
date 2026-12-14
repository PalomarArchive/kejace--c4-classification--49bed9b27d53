/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagQuadraticTwo
public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootPermute
public import IntegrableSystems.Classification.O2DirectPhase3.DiagQuadraticReduction

/-!
# Closure of the diagonal-root algebra

The argument uses gcd normalization, the constant and affine cases, and the
quadratic two-surface argument. Slot permutations and an explicit reversed
Möbius root cover all three locations of a quadratic root.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.DiagRootClosure

open MvPolynomial Finset ParityPencil DiagRootNormalize DiagRootPermute
open DiagQuadraticTwo DiagQuadraticDegree DiagQuadraticSlice

noncomputable section

variable {K : Type*} [Field K]

/-- Interchanging the two graph targets covers a quadratic second root. -/
theorem parityRankLE2_of_quadratic_second [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hP : PolyMA P)
    (hvars : P.vars = univ) {g h : K × K × K × K} (hg : gdet g ≠ 0) (hh : gdet h ≠ 0)
    {n d p q : Polynomial K} (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hndeg : n.natDegree ≤ 2) (hddeg : d.natDegree ≤ 2)
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop' : IsCoprime p q)
    (hdeg : p.natDegree = 2 ∨ q.natDegree = 2)
    (hr1 : VanishOnDiagRoot P g 1 2 n d) (hr2 : VanishOnDiagRoot P h 1 3 p q) :
    ParityRankLE2 P := by
  let e : Equiv.Perm (Fin 8) := Equiv.swap 2 3
  have hr1' : VanishOnDiagRoot (rename e P) g 1 3 n d := by
    simpa only [show e 1 = 1 by decide, show e 2 = 3 by decide] using
      vanish_rename e (by decide) hr1
  have hr2' : VanishOnDiagRoot (rename e P) h 1 2 p q := by
    simpa only [show e 1 = 1 by decide, show e 3 = 2 by decide] using
      vanish_rename e (by decide) hr2
  have hnew := parityRankLE2_of_quadratic_first (irreducible_rename e hirr)
    (polyMA_rename e hP) (vars_full_rename e hvars) hh hg hp hq hcop' hdeg
    hn hd hcop hndeg hddeg hr2' hr1'
  have hinv : rename e.symm (rename e P) = P := by
    rw [rename_rename, e.symm_comp_self, rename_id_apply]
  rw [← hinv]
  exact parityRankLE2_rename_odd_perm (by decide) (by decide) hnew

/-- If the first root is Möbius, a quadratic third root forces a forbidden
common graph factor after reversing the first edge. -/
theorem quadratic_third_impossible [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hP : PolyMA P)
    (hvars : P.vars = univ) {g h φ : K × K × K × K}
    (hg : gdet g ≠ 0) (hh : gdet h ≠ 0) (hφ : gdet φ ≠ 0)
    {n d : Polynomial K} (hn : n ≠ 0) (hd : d ≠ 0) (hcop : IsCoprime n d)
    (hdeg : n.natDegree = 2 ∨ d.natDegree = 2)
    (hr1 : VanishOnDiagRoot P g 1 2 (mobNum φ) (mobDen φ))
    (hr3 : VanishOnDiagRoot P h 2 3 n d) : False := by
  let e : Equiv.Perm (Fin 8) := (Equiv.swap 1 2).trans (Equiv.swap 2 3)
  let ψ := gmul φ (gadj g)
  have hψ : gdet ψ ≠ 0 := by
    dsimp [ψ]
    rw [gdet_gmul, gdet_gadj]
    exact mul_ne_zero hφ hg
  have hgrev : gdet (gadj g) ≠ 0 := by simpa only [gdet_gadj] using hg
  have hr3' : VanishOnDiagRoot (rename e P) h 1 2 n d := by
    simpa only [show e 2 = 1 by decide, show e 3 = 2 by decide] using
      vanish_rename e (by decide) hr3
  have hr1' : VanishOnDiagRoot (rename e P) (gadj g) 1 3 (mobNum ψ) (mobDen ψ) := by
    simpa only [show e 2 = 1 by decide, show e 1 = 3 by decide] using
      vanish_rename e (by decide) (vanish_reverse_mob hr1)
  have hnψ : (mobNum ψ).natDegree ≤ 1 := by
    simpa using mob_linear_degree ψ (0 : K) 1
  have hdψ : (mobDen ψ).natDegree ≤ 1 := by
    simpa using mob_linear_degree ψ (1 : K) 0
  exact graph_not_dvd_irreducible_full (irreducible_rename e hirr)
    (polyMA_rename e hP) (vars_full_rename e hvars) hh
    (graph_dvd_of_quadratic_affine_full (polyMA_rename e hP) hh hgrev hn hd hcop hdeg
      hnψ hdψ (fun hz ↦ mobDen_ne_zero hψ hz.2) hr3' hr1')

/-- The remaining nonconstant coprime quadratic case holds over every infinite field. -/
theorem nonconstantQuadratic [Infinite K] : DiagQuadraticReduction.NonconstantQuadraticProp K := by
  intro P hirr hP hvars g n₄ d₄ n₅ d₅ n₆ d₆ hg hc4 hc5 hc6
    hnc4 hnc5 hnc6 hn4 hd4 hn5 hd5 hn6 hd6 hsome hr4 hr5 hr6
  have hp4 := nonconstant_ne_zero hnc4
  have hp5 := nonconstant_ne_zero hnc5
  have hp6 := nonconstant_ne_zero hnc6
  by_cases hq4 : n₄.natDegree = 2 ∨ d₄.natDegree = 2
  · exact parityRankLE2_of_quadratic_first hirr hP hvars hg hg
      hp4.1 hp4.2 hc4 hq4 hp5.1 hp5.2 hc5 hn5 hd5 hr4 hr5
  by_cases hq5 : n₅.natDegree = 2 ∨ d₅.natDegree = 2
  · exact parityRankLE2_of_quadratic_second hirr hP hvars hg hg
      hp4.1 hp4.2 hc4 hn4 hd4 hp5.1 hp5.2 hc5 hq5 hr4 hr5
  have hq6 : n₆.natDegree = 2 ∨ d₆.natDegree = 2 := by tauto
  have ha4 : n₄.natDegree ≤ 1 := by omega
  have hb4 : d₄.natDegree ≤ 1 := by omega
  obtain ⟨φ, hφ, heN, heD⟩ := (affine_pair_dichotomy
    (fun hz ↦ hp4.1 hz.1) ha4 hb4).resolve_left hnc4
  have hr4' : VanishOnDiagRoot P g 1 2 (mobNum φ) (mobDen φ) := by
    simpa only [heN, heD] using hr4
  exact (quadratic_third_impossible hirr hP hvars hg hg hφ
    hp6.1 hp6.2 hc6 hq6 hr4' hr6).elim

/-- Three degree-at-most-two diagonal root surfaces force parity rank at most two.
No cube-consistency assumption, algebraic closure or characteristic restriction is needed. -/
theorem diagRootsClosed [Infinite K] : DiagRootsClosedProp K :=
  DiagQuadraticReduction.diagRootsClosed_of_nonconstant_quadratic nonconstantQuadratic

/-- Full diagonal closure discharges this independent Branch B input. -/
theorem branchBDiagClosed [Infinite K] : BranchBDiagClosedProp K :=
  branchBDiagClosed_of_diagRootsClosed diagRootsClosed

end

end IntegrableSystems.CubeType.O2DirectPhase3.DiagRootClosure
