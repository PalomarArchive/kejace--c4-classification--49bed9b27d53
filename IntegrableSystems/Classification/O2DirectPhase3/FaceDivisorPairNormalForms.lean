/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorCoefficientNormalForm

/-!
# Two actual polynomial normal forms and their iterated graphs

The same two-stage descent supplies both normal forms. The original,
first transferred and second transferred graphs are invertible Möbius
graphs. Both successors keep all hypotheses needed to iterate the main
reduction. No equality between their maps is asserted.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open O2Direct FaceLemmaAux DiagTypeAux
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Both supported normal forms use the actual consecutive graph maps,
and both transferred graphs retain their exact determinant incidence. -/
theorem main_two_stage_normal_forms (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P) :
    ∃ (ψ φ χ : K × K × K × K) (α Γ β Δ : MvPolynomial (Fin 8) K),
      gdet ψ ≠ 0 ∧ gdet φ ≠ 0 ∧ gdet χ ≠ 0 ∧ h = mobGraph ψ 0 4 ∧
      P = α * mobGraph φ 3 7 + h * Γ ∧
      P = β * mobGraph χ 3 7 + mobGraph φ 0 4 * Δ ∧
      α.vars ⊆ {0, 1, 2, 4, 5, 6} ∧ β.vars ⊆ {0, 1, 2, 4, 5, 6} ∧
      Γ.vars ⊆ {1, 2, 3, 5, 6, 7} ∧ Δ.vars ⊆ {1, 2, 3, 5, 6, 7} ∧
      PolyMA α ∧ PolyMA Γ ∧ PolyMA β ∧ PolyMA Δ ∧
      (Irreducible (mobGraph φ 0 4) ∧ (mobGraph φ 0 4).vars = {0, 4} ∧
        mobGraph φ 0 4 ∣ splitDet P 5 ∧ ¬ mobGraph φ 0 4 ∣ splitDet P 3 ∧
        ¬ mobGraph φ 0 4 ∣ pderiv 7 P) ∧
      (Irreducible (mobGraph χ 0 4) ∧ (mobGraph χ 0 4).vars = {0, 4} ∧
        mobGraph χ 0 4 ∣ splitDet P 5 ∧ ¬ mobGraph χ 0 4 ∣ splitDet P 3 ∧
        ¬ mobGraph χ 0 4 ∣ pderiv 7 P) := by
  obtain ⟨a, b, u, v, hb, hcop, ha', hb', _, _, _, _, hv, hcop', hu', hv', _, _, _, _,
    hig, hgvars, hdg, hng, hAn, hhQ, hQ, _⟩ :=
    two_stage_one_variable_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll
      hd hD3 hnot24 hE2
  let g := rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)
  have hgs : g.vars ⊆ {0, 1, 2, 4} := by rw [hgvars]; decide
  have hg4 : (4 : Fin 8) ∈ g.vars := by rw [hgvars]; decide
  have hn24 : ¬ g.vars ⊆ {2, 4} := by rw [hgvars]; decide
  obtain ⟨ψ, hψ, heψ⟩ := main_face_mobius P h hP hMA hvars hGA hs h4 hirr hNo hAll
    hd hD3 hnot24 hE2
  obtain ⟨φ, α, Γ, hφ, heφ, hPφ, hαs, hΓs, hαm, hΓm⟩ :=
    main_annihilator_normal_form P h hP hMA hvars hGA hs h4 hirr hNo hAll
      hd hD3 hnot24 hE2 hb hcop ha' hb' hhQ
  obtain ⟨χ, β, Δ, hχ, heχ, hPχ, hβs, hΔs, hβm, hΔm⟩ :=
    main_annihilator_normal_form P g hP hMA hvars hGA hgs hg4 hig hNo hAll
      hdg hng hn24 hE2 hv hcop' hu' hv' hQ
  have hχdata := main_annihilator_graph_data P g hP hMA hvars hGA hgs hg4 hig hNo hAll
    hdg hng hn24 hE2 hv hcop' hQ
  refine ⟨ψ, φ, χ, α, Γ, β, Δ, hψ, hφ, hχ, heψ, hPφ, ?_,
    hαs, hβs, hΓs, hΔs, hαm, hΓm, hβm, hΔm, ?_, ?_⟩
  · simpa only [g, heφ] using hPχ
  · simpa only [← heφ] using
      (show Irreducible g ∧ g.vars = {0, 4} ∧ g ∣ splitDet P 5 ∧
        ¬ g ∣ splitDet P 3 ∧ ¬ g ∣ pderiv 7 P from ⟨hig, hgvars, hdg, hng, hAn⟩)
  · simpa only [heχ] using hχdata

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
