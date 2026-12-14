/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemma

/-!
# O2 Direct-Proof Phase 3 — `BranchB`: the no-escape branch after the face lemma

`Phase3Main` proves the Phase 3 goal modulo `E2Orbit2Sep K` and `O2NoEscapeCases K`, whose hypothesis
`NoE3Factor` does not exclude the escape E3 that the face lemma needs (dossier §7). This module
replaces `O2NoEscapeCases K` by the **weaker** Prop `O2NoEscapeCasesAll K` (it also assumes
`NoE3All`), which the strong normalisation `exists_commonMob_noE3All` makes available, and splits it
into the face lemma and Branch B:

* `O2NoEscapeCasesAll K`: no escape (`¬ EscapeE2`, `NoE3Factor`, `NoE3All`) ⟹ `Phase3ClosedCase`;
* `BranchBProp K`: the same with the extra hypothesis `FaceSupportedSplitDets P` (the conclusion of
  the face lemma) — the classification of the face-supported factor types, **open mathematics**;
* `o2NoEscapeCasesAll_of_faceLemma_branchB : FaceLemmaProp K → BranchBProp K → O2NoEscapeCasesAll K`;
* `o2NoEscapeCasesAll_of_o2NoEscapeCases : O2NoEscapeCases K → O2NoEscapeCasesAll K` (weaker);
* `o2TriRankLE2_of_genericAgree_of_all (h2 : E2Orbit2Sep K) (hB : O2NoEscapeCasesAll K)` and
  `o2TriRankLE2_of_genericAgree_of_faceLemma_branchB (h2) (hF : FaceLemmaProp K) (hB : BranchBProp K)`,
  with their `IrrClass` corollaries.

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

variable {K : Type*} [Field K]

/-- **The no-escape branch with the strong E3 normalisation** (weaker than `O2NoEscapeCases K`). -/
def O2NoEscapeCasesAll (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ¬ EscapeE2 P → NoE3Factor P → NoE3All P → Phase3ClosedCase P

/-- **Exact open obligation: Branch B.** A rule with no escapes whose split determinants
`D₄, D₅, D₆` are face-supported lies in a closed case. Open mathematics (dossier §3, §8). -/
def BranchBProp (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Fin 8) K, Irreducible P → PolyMA P → P.vars = Finset.univ →
    GenericAgree (evalP P) → ¬ EscapeE2 P → NoE3Factor P → NoE3All P →
    FaceSupportedSplitDets P → Phase3ClosedCase P

theorem o2NoEscapeCasesAll_of_o2NoEscapeCases (h : O2NoEscapeCases K) : O2NoEscapeCasesAll K :=
  fun P hirr hMA hvars hGA hE2 hE3 _ ↦ h P hirr hMA hvars hGA hE2 hE3

theorem o2NoEscapeCasesAll_of_faceLemma_branchB (hF : FaceLemmaProp K) (hB : BranchBProp K) :
    O2NoEscapeCasesAll K := fun P hirr hMA hvars hGA hE2 hE3 hE3' ↦
  hB P hirr hMA hvars hGA hE2 hE3 hE3' (faceSupported_of_faceLemma hF hirr hMA hvars hGA hE2 hE3')

/-- **Phase 3 main theorem, modulo `E2Orbit2Sep K` and the weaker `O2NoEscapeCasesAll K`.** -/
theorem o2TriRankLE2_of_genericAgree_of_all [IsAlgClosed K] [CharZero K]
    (h2 : E2Orbit2Sep K) (hB : O2NoEscapeCasesAll K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) : O2TriRankLE2 P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨t, _hg, hirr', hMA', hvars', hGA', hiff, hE3, hE3'⟩ :=
    exists_commonMob_noE3All hirr hMA hvars hGA
  refine hiff.mp ?_
  by_cases hE2 : EscapeE2 (cubePull P fun _ ↦ gT t)
  · exact o2TriRankLE2_of_escapeE2_of_orbit2Sep h2 hirr' hMA' hvars' hGA' hE2
  · exact phase3ClosedCase_o2TriRankLE2 hirr' hMA' hvars' hGA'
      (hB _ hirr' hMA' hvars' hGA' hE2 hE3 hE3')

/-- **Phase 3 main theorem, modulo `E2Orbit2Sep K`, the face lemma and Branch B.** -/
theorem o2TriRankLE2_of_genericAgree_of_faceLemma_branchB [IsAlgClosed K] [CharZero K]
    (h2 : E2Orbit2Sep K) (hF : FaceLemmaProp K) (hB : BranchBProp K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) : O2TriRankLE2 P :=
  o2TriRankLE2_of_genericAgree_of_all h2 (o2NoEscapeCasesAll_of_faceLemma_branchB hF hB)
    hirr hMA hvars hGA

/-- **`IrrClass` from generic agreement, modulo `E2Orbit2Sep K` and `O2NoEscapeCasesAll K`.** -/
theorem irrClass_of_genericAgree_direct_of_all [IsAlgClosed K] [CharZero K]
    (h2 : E2Orbit2Sep K) (hB : O2NoEscapeCasesAll K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) : IrrClass P :=
  irrClass_of_o2TriRankLE2 hirr hMA hvars hGA
    (o2TriRankLE2_of_genericAgree_of_all h2 hB hirr hMA hvars hGA)

/-- **`IrrClass` from generic agreement, modulo `E2Orbit2Sep K`, the face lemma and Branch B.** -/
theorem irrClass_of_genericAgree_direct_of_faceLemma_branchB [IsAlgClosed K] [CharZero K]
    (h2 : E2Orbit2Sep K) (hF : FaceLemmaProp K) (hB : BranchBProp K)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) : IrrClass P :=
  irrClass_of_genericAgree_direct_of_all h2 (o2NoEscapeCasesAll_of_faceLemma_branchB hF hB)
    hirr hMA hvars hGA

end

end IntegrableSystems.CubeType.O2DirectPhase3
