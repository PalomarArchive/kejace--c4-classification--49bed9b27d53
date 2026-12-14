/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotComplete
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagNonAff
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBDiagType
public import IntegrableSystems.Classification.O2DirectPhase3.Phase3BranchBParts

/-!
# Independent O2 Path A modulo its two remaining obligations

The one-slot case is now discharged by `OneSlotComplete.branchBOneSlot`.
Diagonal transfer, root production and the diagonal-template degree count
are also checked. The remaining inputs are the face-type factor step and
full diagonal-root closure. The theorems here retain those inputs explicitly;
they do not prove the unconditional independent classification.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial O2Direct O2Thm5Statement O2MainConditional O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Branch B with only the face-type and diagonal-root closure hypotheses remaining. -/
theorem branchBProp_of_two (hF : BranchBFaceTypeProp K) (hC : BranchBDiagClosedProp K) :
    BranchBProp K :=
  branchBProp_of_three two_ne_zero OneSlotComplete.branchBOneSlot
    (branchBDiagFactor_of_parts diagTypeTriple hF) hC

/-- The independent rank/classification alternative, conditional on exactly the two remaining inputs. -/
theorem o2TriRankLE2_of_genericAgree_of_two (hF : BranchBFaceTypeProp K)
    (hC : BranchBDiagClosedProp K) {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) : O2TriRankLE2 P :=
  o2TriRankLE2_of_genericAgree_of_faceLemma_branchB' faceLemma
    (branchBProp_of_two hF hC) hirr hMA hvars hGA

/-- The independent classification, conditional on face-type reduction and diagonal-root closure. -/
theorem irrClass_of_genericAgree_direct_of_two (hF : BranchBFaceTypeProp K)
    (hC : BranchBDiagClosedProp K) {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) : IrrClass P :=
  irrClass_of_genericAgree_direct_of_faceLemma_branchB' faceLemma
    (branchBProp_of_two hF hC) hirr hMA hvars hGA

end

end IntegrableSystems.CubeType.O2DirectPhase3
