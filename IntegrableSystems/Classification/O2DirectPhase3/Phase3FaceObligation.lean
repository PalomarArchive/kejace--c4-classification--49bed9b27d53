/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.DiagRootsClosed
public import IntegrableSystems.Classification.O2DirectPhase3.Phase3TwoObligations

/-!
# Independent O2 Path A modulo face-type reduction

Diagonal-root closure is now supplied by the pure-algebra theorem
`DiagRootClosure.diagRootsClosed`. The only remaining input of this assembly
is `BranchBFaceTypeProp`. These conditional theorems do not prove that input.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Finset MvPolynomial O2Direct O2Thm5Statement O2MainConditional O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Branch B now requires only the face-type input. -/
theorem branchBProp_of_faceType (hF : BranchBFaceTypeProp K) : BranchBProp K :=
  branchBProp_of_two hF DiagRootClosure.branchBDiagClosed

/-- The independent rank alternative with only face-type reduction remaining. -/
theorem o2TriRankLE2_of_genericAgree_of_faceType (hF : BranchBFaceTypeProp K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) : O2TriRankLE2 P :=
  o2TriRankLE2_of_genericAgree_of_two hF DiagRootClosure.branchBDiagClosed hirr hMA hvars hGA

/-- The independent classification with exactly the face-type hypothesis retained. -/
theorem irrClass_of_genericAgree_direct_of_faceType (hF : BranchBFaceTypeProp K)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) : IrrClass P :=
  irrClass_of_genericAgree_direct_of_two hF DiagRootClosure.branchBDiagClosed hirr hMA hvars hGA

end

end IntegrableSystems.CubeType.O2DirectPhase3
