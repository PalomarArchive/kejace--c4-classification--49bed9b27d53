/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.Phase3Final
public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaMain
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBSplit

/-!
# O2 Direct-Proof Phase 3 — the goal modulo the five Branch B Props only

With `e2Orbit2Sep` (lane P7) and `faceLemma : FaceLemmaProp K` (lane P10, `FaceLemmaMain`), the only
open Prop of the chart-free direct proof is `BranchBProp K`. Lane P11 split it into five exact named
Props (`BranchBSplit`, dossier `o2-direct-phase3.md` §9). This module states the Phase 3 goal modulo
exactly those five:

* `o2TriRankLE2_of_genericAgree_of_branchBParts`,
* `irrClass_of_genericAgree_direct_of_branchBParts`.

**These are not the unconditional theorems**: `BranchBProp K` is not proved. Two of the five Props
are open mathematics (`BranchBOneSlotProp`, `BranchBDiagFactorProp`), two have paper proofs only
(`DiagTripleOfDiagFactorProp`, `BranchBDiagRootsProp`), and `BranchBDiagClosedProp` reduces to
algebra that is kernel-checked for invertible Möbius roots only.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- `BranchBProp K` from the five Props, over an algebraically closed field of characteristic 0. -/
theorem branchBProp_of_parts' (h1 : BranchBOneSlotProp K) (hF : BranchBDiagFactorProp K)
    (hT : DiagTripleOfDiagFactorProp K) (hR : BranchBDiagRootsProp K)
    (hC : BranchBDiagClosedProp K) : BranchBProp K :=
  have _ : Infinite K := IsAlgClosed.instInfinite
  branchBProp_of_parts two_ne_zero h1 hF hT hR hC

/-- **Phase 3 goal modulo the five Branch B Props** (face lemma and E2 step filled in). -/
theorem o2TriRankLE2_of_genericAgree_of_branchBParts (h1 : BranchBOneSlotProp K)
    (hF : BranchBDiagFactorProp K) (hT : DiagTripleOfDiagFactorProp K)
    (hR : BranchBDiagRootsProp K) (hC : BranchBDiagClosedProp K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) : O2TriRankLE2 P :=
  o2TriRankLE2_of_genericAgree_of_faceLemma_branchB' faceLemma
    (branchBProp_of_parts' h1 hF hT hR hC) hirr hMA hvars hGA

/-- **`IrrClass` from generic agreement, chart-free, modulo the five Branch B Props.** -/
theorem irrClass_of_genericAgree_direct_of_branchBParts (h1 : BranchBOneSlotProp K)
    (hF : BranchBDiagFactorProp K) (hT : DiagTripleOfDiagFactorProp K)
    (hR : BranchBDiagRootsProp K) (hC : BranchBDiagClosedProp K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) : IrrClass P :=
  irrClass_of_genericAgree_direct_of_faceLemma_branchB' faceLemma
    (branchBProp_of_parts' h1 hF hT hR hC) hirr hMA hvars hGA

end

end IntegrableSystems.CubeType.O2DirectPhase3
