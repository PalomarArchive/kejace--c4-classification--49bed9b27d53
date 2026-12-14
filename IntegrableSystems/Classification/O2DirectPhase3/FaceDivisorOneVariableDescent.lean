/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorAnnihilatorSupport

/-!
# Actual one-variable descent at both stages

The lower private pair and the common upper pair are retained together
with their root identities and ambient annihilator divisibilities. Under
no E2 both pairs omit their second variable. This applies the same main
support theorem to the actual transferred graph, not an arbitrary factor.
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

/-- The same two pairs from the actual two-stage descent are reduced,
affine and one-variable, and retain both ambient annihilator relations. -/
theorem two_stage_one_variable_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    ∃ a b u v : MvPolynomial (Fin 2) K,
      b ≠ 0 ∧ IsRelPrime a b ∧ (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      a.vars ⊆ {0} ∧ b.vars ⊆ {0} ∧ aeval C.lowerOnePair b ≠ 0 ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b ∧
      v ≠ 0 ∧ IsRelPrime u v ∧ (∀ i, u.degreeOf i ≤ 1) ∧ (∀ i, v.degreeOf i ≤ 1) ∧
      u.vars ⊆ {0} ∧ v.vars ⊆ {0} ∧ aeval (C.upperCommonPair P) v ≠ 0 ∧
      C.upRoot P 3 = aeval (C.upperCommonPair P) u / aeval (C.upperCommonPair P) v ∧
      Irreducible (rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)) ∧
      (rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)).vars = {0, 4} ∧
      rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ splitDet P 5 ∧
      ¬ rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ splitDet P 3 ∧
      ¬ rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ pderiv 7 P ∧
      h ∣ faceAnnihilator P a b ∧
      rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ faceAnnihilator P u v ∧
      faceAnnihilator P u v ≠ 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  obtain ⟨a, b, u, v, hb, hcop, ha', hb', hbL, hr, hv, hcop', hu', hv', hvL, huv,
    hig, hdg, hAn, hQ, hQne⟩ :=
    two_stage_private_graph_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll
      hd hD3 hnot24
  have hgvars := main_private_graph_support_eq_zero_four P h hP hMA hvars hGA
    hs h4 hirr hNo hAll hd hD3 hnot24 hE2 a b hb hcop hr
  obtain ⟨has, hbs⟩ := main_private_pair_support P h hP hMA hvars hGA
    hs h4 hirr hNo hAll hd hD3 hnot24 hE2 a b hb hcop hr
  let g := rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)
  have hng : ¬ g ∣ splitDet P 3 :=
    C.lowerOne_graph_not_dvd (firstFace_vars hs) hb hcop hr
      (upperFour_splitDet3_ne_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll
        hd hD3 hnot24)
  have hgs : g.vars ⊆ {0, 1, 2, 4} := by
    rw [hgvars]
    decide
  have hg4 : (4 : Fin 8) ∈ g.vars := by rw [hgvars]; decide
  have hn24 : ¬ g.vars ⊆ {2, 4} := by rw [hgvars]; decide
  obtain ⟨hus, hvs⟩ := main_annihilator_pair_support P g hP hMA hvars hGA
    hgs hg4 hig hNo hAll hdg hng hn24 hE2 hv hcop' hQ
  have haL := C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd 1
  have hhQ := C.dvd_faceAnnihilator_of_root_eq hMA rfl hs haL hbL hr
  exact ⟨a, b, u, v, hb, hcop, ha', hb', has, hbs, hbL, hr, hv, hcop', hu', hv',
    hus, hvs, hvL, huv, hig, hgvars, hdg, hng, hAn, hhQ, hQ, hQne⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
