/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MiddleGraphRelabel
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleSuccessor

/-!
# Actual middle graph normal form

The reduced pair on the original middle divisor supplies an invertible
output graph on27. Its exact annihilator produces supported polynomial
coefficients, and the same graph on05 remains a nonedge non-D2 divisor.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
open Function Finset MvPolynomial O2Direct FaceLemmaAux DiagTypeAux
open O2ListLevelTwist ParityPencil MobiusGraphFactor TwoTermDeterminants
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Actual nonedge middle hypotheses give a supported normal form and an iterable graph. -/
theorem middle_annihilator_normal_form (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) (hNE : ¬ EscapeE2 P) :
    ∃ (m : K × K × K × K) (a G : MvPolynomial (Fin 8) K),
      gdet m ≠ 0 ∧
      h ∣ graphDen m 2 * evalVarZero 7 P + graphNum m 2 * pderiv 7 P ∧
      P = a * mobGraph m 2 7 + h * G ∧
      a.vars ⊆ {0, 1, 3, 4, 5, 6} ∧ G.vars ⊆ {1, 2, 3, 4, 6, 7} ∧
      PolyMA a ∧ PolyMA G ∧
      mobGraph m 0 5 ∣ splitDet P 6 ∧ ¬ mobGraph m 0 5 ∣ splitDet P 2 ∧
      ¬ mobGraph m 0 5 ∣ pderiv 7 P := by
  let H := rename (faceMap 1) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  have hA0 := middle_upperOne_slope_ne_residue H hP hMA hvars hGA rfl
    hs h5 hirr hNo hAll hd hD2
  obtain ⟨_, _, u, v, hv, hcop, hu', hv', _, ⟨hv2, hr2⟩, hdiv⟩ :=
    middle_paired_roots_of_upperOne_slope_residue H hP hMA hvars hGA rfl
      hs h5 hirr hNo hd hA0
  obtain ⟨m, hm, hme⟩ := middle_private_graph_mobius_residue H hP hMA hvars hGA rfl
    hs h5 hirr hNo hAll hd hD2 hnot15 hNE hv hcop hu' hv' hr2
  have hdiv' : h ∣ graphDen m 2 * evalVarZero 7 P + graphNum m 2 * pderiv 7 P := by
    rwa [middle_annihilator_eq_of_graph hme] at hdiv
  have hs' := middle_face_support_eq_zero_five P h hP hMA hvars hGA hs h5 hirr
    hNo hAll hd hD2 hnot15 hNE
  obtain ⟨a, G, he, has, hGs, ham, hGm⟩ := MiddleGraphRelabel.supported_normal_form
    hMA hm hirr.ne_zero hs'.le (by rw [hs']; decide) h5 hdiv'
  have haL := C.middle_lower_slopes_ne_of_factor hMA hvars rfl hs h5 hirr hNo
    (by decide) hd
  have hz := C.middle_splitDet6_upperThree_zero_of_upperOne_slope
    hP hMA hvars hGA rfl hs h5 hirr hNo hd hA0
  have hdg : mobGraph m 0 5 ∣ splitDet P 6 := by
    rw [← hme]
    exact C.middle_lowerTwo_graph_dvd hP hMA hvars rfl hs h5 (haL 2) hd hz hv hcop hr2
  have hng : ¬ mobGraph m 0 5 ∣ splitDet P 2 := by
    rw [← hme]
    exact C.middle_lowerTwo_graph_not_dvd hv2 hr2
      (middle_upperThree_splitDet2_ne_residue P h hP hMA hvars hGA hs h5 hirr
        hNo hAll hd hD2 hnot15)
  exact ⟨m, a, G, hm, hdiv', he, has, hGs, ham, hGm, hdg, hng,
    hNo 6 (by decide) _ (irreducible_mobGraph hm (by decide : (0 : Fin 8) ≠ 5)) hdg⟩

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
