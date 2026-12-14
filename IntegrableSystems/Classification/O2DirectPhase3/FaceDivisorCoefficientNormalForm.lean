/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MobiusAnnihilatorNormalForm
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorOneVariableDescent

/-!
# Coefficient normal forms on the actual main face

The Möbius graph of a chosen private pair determines its numerator and
denominator on the opposite slots. Its existing ambient annihilator
identity therefore gives a polynomial normal form with explicit support.
The pair is kept throughout the argument.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open O2Direct FaceLemmaAux DiagTypeAux
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- Relocating the same graph recovers both actual private coefficients. -/
theorem private_coefficients_of_graph_eq {a b : MvPolynomial (Fin 2) K}
    {m : K × K × K × K}
    (hm : rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) =
      mobGraph m 0 4) :
    rename privatePairEmbed a = MobiusNormalForm.numerator m 3 ∧
      rename privatePairEmbed b = MobiusNormalForm.denominator m 3 := by
  let t : Fin 3 → Fin 8 := ![0, 2, 4]
  let e : Fin 8 → Fin 8 := ![3, 1, 6, 0, 7, 5, 2, 4]
  have hc (q : MvPolynomial (Fin 2) K) :
      rename e (rename t (rename Fin.castSucc q)) = rename privatePairEmbed q := by
    simp only [rename_rename]
    have he : e ∘ t ∘ (Fin.castSucc : Fin 2 → Fin 3) = privatePairEmbed := by
      funext i
      fin_cases i <;> rfl
    rw [he]
  have hg := congrArg (rename e) hm
  change rename e (rename t (RationalGraphThree.graph a b)) =
    rename e (mobGraph m 0 4) at hg
  simp only [RationalGraphThree.graph, map_sub, map_mul, rename_X, hc,
    mobGraph, map_add, rename_C] at hg
  change rename privatePairEmbed b * X 7 - rename privatePairEmbed a =
    MobiusNormalForm.denominator m 3 * X 7 - MobiusNormalForm.numerator m 3 at hg
  have hz (q : MvPolynomial (Fin 2) K) : pderiv 7 (rename privatePairEmbed q) = 0 :=
    pderiv_eq_zero_of_notMem_vars
      (notMem_vars_rename_privatePairEmbed q (by decide) (by decide))
  have hb : rename privatePairEmbed b = MobiusNormalForm.denominator m 3 := by
    have he := congrArg (pderiv 7) hg
    simpa [pderiv_mul, hz, MobiusNormalForm.denominator, MobiusNormalForm.numerator] using he
  refine ⟨?_, hb⟩
  rw [hb] at hg
  linear_combination -hg

/-- The previously retained annihilator is exactly the Möbius annihilator. -/
theorem faceAnnihilator_eq_mobius_of_graph_eq {a b : MvPolynomial (Fin 2) K}
    {m : K × K × K × K}
    (hm : rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) =
      mobGraph m 0 4) (P : MvPolynomial (Fin 8) K) :
    faceAnnihilator P a b = MobiusNormalForm.annihilator P m := by
  obtain ⟨ha, hb⟩ := private_coefficients_of_graph_eq hm
  simp only [faceAnnihilator, MobiusNormalForm.annihilator, ha, hb]

variable [IsAlgClosed K] [CharZero K]

/-- The chosen annihilator pair produces the actual supported polynomial
normal form, together with its unchanged transferred graph. -/
theorem main_annihilator_normal_form (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hcop : IsRelPrime a b)
    (ha' : ∀ i, a.degreeOf i ≤ 1) (hb' : ∀ i, b.degreeOf i ≤ 1)
    (hQ : h ∣ faceAnnihilator P a b) :
    ∃ (m : K × K × K × K) (α G : MvPolynomial (Fin 8) K),
      gdet m ≠ 0 ∧
      rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) =
        mobGraph m 0 4 ∧
      P = α * mobGraph m 3 7 + h * G ∧
      α.vars ⊆ {0, 1, 2, 4, 5, 6} ∧ G.vars ⊆ {1, 2, 3, 5, 6, 7} ∧
      PolyMA α ∧ PolyMA G := by
  obtain ⟨m, hm, he⟩ := main_annihilator_graph_mobius P h hP hMA hvars hGA hs h4
    hirr hNo hAll hd hD3 hnot24 hE2 hb hcop ha' hb' hQ
  have hhs := main_face_support_eq_zero_four P h hP hMA hvars hGA hs h4 hirr
    hNo hAll hd hD3 hnot24 hE2
  have hQ' : h ∣ MobiusNormalForm.annihilator P m := by
    rwa [faceAnnihilator_eq_mobius_of_graph_eq he] at hQ
  obtain ⟨α, G, heq, has, hgs, ham, hgm⟩ :=
    MobiusNormalForm.supported_normal_form hMA hm hirr.ne_zero hhs.le
      (by rw [hhs]; decide) h4 hQ'
  exact ⟨m, α, G, hm, he, heq, has, hgs, ham, hgm⟩

/-- Every retained reduced annihilator pair transfers to the same main
regime, so the chosen Möbius graph can be iterated without replacement. -/
theorem main_annihilator_graph_data (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hcop : IsRelPrime a b)
    (hQ : h ∣ faceAnnihilator P a b) :
    let g := rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)
    Irreducible g ∧ g.vars = {0, 4} ∧ g ∣ splitDet P 5 ∧
      ¬ g ∣ splitDet P 3 ∧ ¬ g ∣ pderiv 7 P := by
  let H := rename (faceMap 0) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  intro g
  have hr := annihilator_root_residue P h hMA hvars hs h4 hirr hNo hd hb hQ
  have hig : Irreducible g :=
    (prime_rename_of_injective (by decide)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (RationalGraphThree.irreducible_graph hb hcop))).irreducible
  have ha := C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd 1
  have hz := splitDet5_upperFour_zero_residue P h hP hMA hvars hGA hs h4 hirr hNo
    hd hD3 hnot24
  have hdg : g ∣ splitDet P 5 :=
    C.lowerOne_graph_dvd hP hMA hvars rfl hs h4 ha hd hz hb hcop hr.2
  have hng : ¬ g ∣ splitDet P 3 :=
    C.lowerOne_graph_not_dvd (firstFace_vars hs) hb hcop hr.2
      (upperFour_splitDet3_ne_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll
        hd hD3 hnot24)
  have hgvars := main_private_graph_support_eq_zero_four P h hP hMA hvars hGA
    hs h4 hirr hNo hAll hd hD3 hnot24 hE2 a b hb hcop hr.2
  exact ⟨hig, hgvars, hdg, hng, hNo 5 (by decide) g hig hdg⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
