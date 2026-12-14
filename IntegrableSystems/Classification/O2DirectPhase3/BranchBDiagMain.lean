/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagRho4
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagRho5
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagRho6

/-!
# O2 Direct-Proof Phase 3 — `BranchBDiagMain`: Theorems 9.1 and 9.2 for affine Möbius maps

Lane P12 (`docs/conjectures/o2-direct-phase3.md` §9.2–9.3). Kernel-checked, over an infinite field,
for an irreducible, multi-affine, full-support, generically agreeing `P`:

* `diagTriple_of_diagFactorAff` (module `BranchBDiagPi`): **Theorem 9.1 for affine `g`**;
* `diagRootSurfaces_of_diagTripleAff`: **Theorem 9.2 for affine `g`**: the diagonal triple of an
  affine map gives three root surfaces (`rho4_root`, `rho5_root`, `rho6_root`);
* `diagTripleOfDiagFactor_of_nonAff`, `branchBDiagRoots_of_nonAff`: the Props
  `DiagTripleOfDiagFactorProp K` and `BranchBDiagRootsProp K` follow from the same statements for
  **non-affine** maps (`g.2.2.1 ≠ 0`), the exact named Props `DiagTripleNonAffProp K` and
  `DiagRootsNonAffProp K`, which remain open in Lean. (Mathematically they reduce to the affine case by
  conjugating with a common Möbius map that sends a fixed point of `g` to `∞`; that transport of
  `splitDet`, `mobGraph` divisibility and the root surfaces is not formalized.)

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- On an affine graph `s X_v = p X_u + q` the coordinate `X_v` is `(p/s) X_u + q/s`. -/
theorem affine_graph_val {g : K × K × K × K} (hg : gdet g ≠ 0) (hr : g.2.2.1 = 0) {a b : K}
    (h : (g.2.2.1 * a + g.2.2.2) * b = g.1 * a + g.2.1) :
    b = g.1 / g.2.2.2 * a + g.2.1 / g.2.2.2 := by
  have hs := affine_s_ne_zero hg hr
  rw [hr, zero_mul, zero_add] at h
  field_simp
  linear_combination h

/-- A diagonal triple with an affine map. -/
def DiagTripleAff (P : MvPolynomial (Fin 8) K) : Prop :=
  ∃ g : K × K × K × K, gdet g ≠ 0 ∧ g.2.2.1 = 0 ∧ mobGraph g 1 2 ∣ splitDet P 4 ∧
    mobGraph g 1 3 ∣ splitDet P 5 ∧ mobGraph g 2 3 ∣ splitDet P 6

/-- **Theorem 9.2 (root rigidity) for affine Möbius maps**, kernel-checked. -/
theorem diagRootSurfaces_of_diagTripleAff [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (h : DiagTripleAff P) : DiagRootSurfaces P := by
  obtain ⟨g, hg, hr, h4, h5, h6⟩ := h
  have hl : g.1 / g.2.2.2 ≠ 0 := div_ne_zero (affine_p_ne_zero hg hr) (affine_s_ne_zero hg hr)
  rw [mobGraph_dvd_iff_bdSl hg hr (by decide)] at h4 h5 h6
  obtain ⟨n₄, d₄, hnd4, hn4, hd4, e4⟩ := rho4_root hirr hvars hMA hGA hl h4
  obtain ⟨n₅, d₅, hnd5, hn5, hd5, e5⟩ := rho5_root hirr hvars hMA hGA hl h5
  obtain ⟨n₆, d₆, hnd6, hn6, hd6, e6⟩ := rho6_root hirr hvars hMA hGA hl h6
  refine ⟨g, n₄, d₄, n₅, d₅, n₆, d₆, hg, hnd4, hnd5, hnd6, hn4, hd4, hn5, hd5, hn6, hd6,
    ?_, ?_, ?_⟩
  · intro x a hu hv
    subst hu; exact e4 x (affine_graph_val hg hr hv)
  · intro x a hu hv
    subst hu; exact e5 x (affine_graph_val hg hr hv)
  · intro x a hu hv
    subst hu; exact e6 x (affine_graph_val hg hr hv)

/-- **Theorems 9.1 and 9.2 for affine maps**: a diagonal factor of an affine Möbius map gives three
root surfaces. -/
theorem diagRootSurfaces_of_diagFactorAff [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (h : DiagFactorAff P) : DiagRootSurfaces P := by
  obtain ⟨g, hg, hr, hd⟩ := h
  obtain ⟨h4, h5, h6⟩ := diag_transfer_affine hirr hvars hMA hGA hg hr hd
  exact diagRootSurfaces_of_diagTripleAff hirr hMA hvars hGA ⟨g, hg, hr, h4, h5, h6⟩

/-! ## The non-affine remainder -/

/-- **Exact open obligation (Theorem 9.1, non-affine maps).** A diagonal factor of a Möbius map
with `g.2.2.1 ≠ 0` gives a diagonal triple. -/
def DiagTripleNonAffProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ∀ g : K × K × K × K, gdet g ≠ 0 → g.2.2.1 ≠ 0 →
      (mobGraph g 1 2 ∣ splitDet P 4 ∨ mobGraph g 1 3 ∣ splitDet P 5 ∨
        mobGraph g 2 3 ∣ splitDet P 6 ∨ mobGraph g 5 6 ∣ splitDet P 4 ∨
        mobGraph g 4 6 ∣ splitDet P 5 ∨ mobGraph g 4 5 ∣ splitDet P 6) → DiagTriple P

/-- **Exact open obligation (Theorem 9.2, non-affine maps).** A diagonal triple of a Möbius map
with `g.2.2.1 ≠ 0` gives three root surfaces. -/
def DiagRootsNonAffProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ∀ g : K × K × K × K, gdet g ≠ 0 → g.2.2.1 ≠ 0 →
      mobGraph g 1 2 ∣ splitDet P 4 → mobGraph g 1 3 ∣ splitDet P 5 →
      mobGraph g 2 3 ∣ splitDet P 6 → DiagRootSurfaces P

/-- `DiagTripleOfDiagFactorProp K` from its non-affine part. -/
theorem diagTripleOfDiagFactor_of_nonAff [Infinite K] (h : DiagTripleNonAffProp K) :
    DiagTripleOfDiagFactorProp K := by
  intro P hirr hMA hvars hGA ⟨g, hg, hd⟩
  by_cases hr : g.2.2.1 = 0
  · exact diagTriple_of_diagFactorAff hirr hMA hvars hGA ⟨g, hg, hr, hd⟩
  · exact h P hirr hMA hvars hGA g hg hr hd

/-- `BranchBDiagRootsProp K` from its non-affine part. -/
theorem branchBDiagRoots_of_nonAff [Infinite K] (h : DiagRootsNonAffProp K) :
    BranchBDiagRootsProp K := by
  intro P hirr hMA hvars hGA ⟨g, hg, h4, h5, h6⟩
  by_cases hr : g.2.2.1 = 0
  · exact diagRootSurfaces_of_diagTripleAff hirr hMA hvars hGA ⟨g, hg, hr, h4, h5, h6⟩
  · exact h P hirr hMA hvars hGA g hg hr h4 h5 h6

end

end IntegrableSystems.CubeType.O2DirectPhase3
