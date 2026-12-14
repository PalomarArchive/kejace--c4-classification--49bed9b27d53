/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleDichotomy
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleFixedReflection
public import IntegrableSystems.Classification.O2DirectPhase3.MiddleTwoTermEscape

/-!
# The original nonedge, non-D2 middle-face branch closes

The actual graph dichotomy supplies every normal-form premise internally.
A fixed graph yields a diagonal factor by its literal twisted reflection;
a two-cycle gives one of the two literal E2 exits. The exceptional edge15
and the D2-divisible branches are outside this theorem.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
open Function Finset MvPolynomial O2Direct FaceLemmaAux DiagTypeAux
open O2ListLevelTwist ParityPencil MobiusGraphFactor
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- The original nonedge non-D2 middle branch gives a diagonal-type factor outside E2. -/
theorem middle_nonedge_diagTypeFactor (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) (hNE : ¬ EscapeE2 P)
    (hFS : FaceSupportedSplitDets P) : DiagTypeFactor P := by
  rcases middle_graph_dichotomy P h hP hMA hvars hGA hs h5 hirr hNo hAll hd hD2
    hnot15 hNE with ⟨m, hm, hd6, hAnn⟩ | ⟨φ, ψ, q, r, _, hψ, he, hq, hr, hqs, hrs, _, _⟩
  · exact MiddleFixedGraphReflection.diagTypeFactor_of_factor hm hP hMA hvars hGA
      hAnn hNo hAll hd6 hFS
  · rcases MiddleTwoTermEscape.two_term_escape hP hMA hvars hGA hψ hq hr hqs hrs he with
      hE | hE
    · exact (hNE (Or.inr (Or.inl hE))).elim
    · exact (hNE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hE)))))).elim

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
