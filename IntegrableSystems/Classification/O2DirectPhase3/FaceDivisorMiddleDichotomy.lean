/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleNormalForm
public import IntegrableSystems.Classification.O2DirectPhase3.MiddleGraphOrbit

/-!
# Actual fixed or two-cycle middle graph alternative

The same-branch successor is applied twice. Polynomial normal forms and
the D6 degree budget close the nonfixed orbit after two steps. The fixed
alternative retains the exact annihilator required by literal reflection.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
open Function Finset MvPolynomial O2Direct FaceLemmaAux DiagTypeAux
open O2ListLevelTwist ParityPencil MobiusGraphFactor TwoTermDeterminants
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

set_option maxHeartbeats 600000 in
/-- Original nonedge non-D2 middle data force a fixed graph or a matched two-cycle. -/
theorem middle_graph_dichotomy (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) (hNE : ¬ EscapeE2 P) :
    (∃ m : K × K × K × K, gdet m ≠ 0 ∧ mobGraph m 0 5 ∣ splitDet P 6 ∧
      mobGraph m 0 5 ∣ graphDen m 2 * evalVarZero 7 P + graphNum m 2 * pderiv 7 P) ∨
    ∃ (φ ψ : K × K × K × K) (q r : MvPolynomial (Fin 8) K),
      gdet φ ≠ 0 ∧ gdet ψ ≠ 0 ∧
      P = mobGraph φ 0 5 * q * mobGraph φ 2 7 + mobGraph ψ 0 5 * r * mobGraph ψ 2 7 ∧
      q ≠ 0 ∧ r ≠ 0 ∧ q.vars ⊆ {1, 3, 4, 6} ∧ r.vars ⊆ {1, 3, 4, 6} ∧
      PolyMA q ∧ PolyMA r := by
  obtain ⟨φ, a, G, hφ, hAnn, he, has, _, _, _, hdφ, hnφ, _⟩ :=
    middle_annihilator_normal_form P h hP hMA hvars hGA hs h5 hirr hNo hAll
      hd hD2 hnot15 hNE
  by_cases hf : Associated h (mobGraph φ 0 5)
  · exact Or.inl ⟨φ, hφ, hdφ, hf.symm.dvd.trans hAnn⟩
  right
  obtain ⟨ψ, hψ, heψ⟩ := middle_face_mobius P h hP hMA hvars hGA hs h5 hirr hNo hAll
    hd hD2 hnot15 hNE
  have hg : Irreducible (mobGraph φ 0 5) := irreducible_mobGraph hφ (by decide)
  have hgv : (mobGraph φ 0 5).vars = {0, 5} := vars_mobGraph hφ (by decide)
  obtain ⟨χ, b, H, hχ, _, he', hbs, _, _, _, hdχ, _, _⟩ :=
    middle_annihilator_normal_form P (mobGraph φ 0 5) hP hMA hvars hGA
      (by rw [hgv]; decide) (by rw [hgv]; decide) hg hNo hAll hdφ hnφ
      (by rw [hgv]; decide) hNE
  have he0 : P = a * mobGraph φ 2 7 + mobGraph ψ 0 5 * G := by rwa [← heψ]
  have hneq : ¬ Associated (mobGraph ψ 0 5) (mobGraph φ 0 5) := by rwa [← heψ]
  have hdψ : mobGraph ψ 0 5 ∣ splitDet P 6 := by rwa [← heψ]
  have hc := MiddleGraphOrbit.two_cycle hP hMA hvars hψ hφ hχ hdψ hdφ hdχ
    has hbs he0 he' hneq
  obtain ⟨q, r, hqr⟩ := MiddleGraphOrbit.two_term hP hMA hvars hψ hφ has hbs he0 he' hneq hc
  exact ⟨φ, ψ, q, r, hφ, hψ, hqr⟩

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
