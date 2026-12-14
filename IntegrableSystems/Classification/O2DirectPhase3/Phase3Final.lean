/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchB
public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2Orbit2Sep

/-!
# O2 Direct-Proof Phase 3 — final assembly with `e2Orbit2Sep` filled in

Lane P7 proved `e2Orbit2Sep : E2Orbit2Sep K`. With it, the Phase 3 goal is kernel-checked modulo
the no-escape branch only, in three equivalent-strength forms:

* `o2TriRankLE2_of_genericAgree_of_noEscapeAll (hB : O2NoEscapeCasesAll K)` (the weakest open Prop);
* `o2TriRankLE2_of_genericAgree_of_noEscape (hB : O2NoEscapeCases K)` (the Prop of `Phase3Main`);
* `o2TriRankLE2_of_genericAgree_of_faceLemma_branchB' (hF : FaceLemmaProp K) (hB : BranchBProp K)`,

and the `IrrClass` corollaries. The unconditional `o2TriRankLE2_of_genericAgree` is **not** stated:
`FaceLemmaProp K` (paper proof only) and `BranchBProp K` (open) are not proved.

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

theorem o2TriRankLE2_of_genericAgree_of_noEscapeAll (hB : O2NoEscapeCasesAll K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) : O2TriRankLE2 P :=
  o2TriRankLE2_of_genericAgree_of_all e2Orbit2Sep hB hirr hMA hvars hGA

theorem irrClass_of_genericAgree_direct_of_noEscapeAll (hB : O2NoEscapeCasesAll K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) : IrrClass P :=
  irrClass_of_genericAgree_direct_of_all e2Orbit2Sep hB hirr hMA hvars hGA

theorem o2TriRankLE2_of_genericAgree_of_noEscape (hB : O2NoEscapeCases K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) : O2TriRankLE2 P :=
  o2TriRankLE2_of_genericAgree_of_open e2Orbit2Sep hB hirr hMA hvars hGA

theorem irrClass_of_genericAgree_direct_of_noEscape (hB : O2NoEscapeCases K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) : IrrClass P :=
  irrClass_of_genericAgree_direct_of_open e2Orbit2Sep hB hirr hMA hvars hGA

theorem o2TriRankLE2_of_genericAgree_of_faceLemma_branchB' (hF : FaceLemmaProp K)
    (hB : BranchBProp K) {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) : O2TriRankLE2 P :=
  o2TriRankLE2_of_genericAgree_of_faceLemma_branchB e2Orbit2Sep hF hB hirr hMA hvars hGA

theorem irrClass_of_genericAgree_direct_of_faceLemma_branchB' (hF : FaceLemmaProp K)
    (hB : BranchBProp K) {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = Finset.univ) (hGA : GenericAgree (evalP P)) : IrrClass P :=
  irrClass_of_genericAgree_direct_of_faceLemma_branchB e2Orbit2Sep hF hB hirr hMA hvars hGA

end

end IntegrableSystems.CubeType.O2DirectPhase3
