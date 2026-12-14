/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorAffineDescent
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorAnnihilator

/-!
# Complete main-branch private-pair and face-degree package

The same reduced separately affine pair represents the actual lower root
and gives a nonzero annihilator divisible by the original face factor.
The factor is multi-affine and linear in its active upper-face slot.
This is not the face-type classification or either excluded branch.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- All private-pair and divisor-degree conclusions, with actual O2 hypotheses
and no NoE3All, hypothetical residue maps, or extension-of-coprimality premise. -/
theorem private_pair_and_face_degree (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    ∃ a b : MvPolynomial (Fin 2) K,
      b ≠ 0 ∧ aeval C.lowerOnePair b ≠ 0 ∧ IsRelPrime a b ∧
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b ∧
      h ∣ faceAnnihilator P a b ∧ faceAnnihilator P a b ≠ 0 ∧
      PolyMA h ∧ h.degreeOf 4 = 1 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  intro C
  obtain ⟨a, b, hb, hbL, hcop, ha', hb', he⟩ := lowerOne_reduced_quotient_residue
    P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  have ha1 := C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd 1
  have hdiv := C.dvd_faceAnnihilator_of_root_eq hMA rfl hs ha1 hbL he
  have hQ := faceAnnihilator_ne_zero (a := a) hP hMA hvars hb
  have hMAh := polyMA_of_dvd_faceAnnihilator hMA hs hdiv hQ
  exact ⟨a, b, hb, hbL, hcop, ha', hb', he, hdiv, hQ, hMAh,
    degreeOf_four_eq_one_of_polyMA hMAh h4⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
