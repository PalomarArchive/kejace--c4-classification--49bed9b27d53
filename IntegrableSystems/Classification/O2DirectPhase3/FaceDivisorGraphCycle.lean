/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorPairNormalForms
public import IntegrableSystems.Classification.O2DirectPhase3.GraphOrbitAlgebra

/-!
# The nonfixed actual graph returns after two steps

The supported normal forms exclude coincident successive output graphs.
Their common determinant has degree at most two, so the second successor
must be the original graph up to a nonzero scalar. This is the map
comparison of the reviewed private-graph Lemma 8(d), without a third
rational-field descent.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct FaceLemmaAux
open MobiusGraphFactor MobiusNormalForm GraphOrbitAlgebra
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- Three graph divisors with the two supported normal forms have a two-cycle
whenever the first graph changes. This algebraic implication needs no GA. -/
theorem graph_two_cycle_of_normal_forms {P α Γ β Δ : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {ψ φ χ : K × K × K × K} (hψ : gdet ψ ≠ 0) (hφ : gdet φ ≠ 0) (hχ : gdet χ ≠ 0)
    (hdψ : mobGraph ψ 0 4 ∣ splitDet P 5) (hdφ : mobGraph φ 0 4 ∣ splitDet P 5)
    (hdχ : mobGraph χ 0 4 ∣ splitDet P 5)
    (hα : (7 : Fin 8) ∉ α.vars) (hβ : (7 : Fin 8) ∉ β.vars)
    (he : P = α * mobGraph φ 3 7 + mobGraph ψ 0 4 * Γ)
    (he' : P = β * mobGraph χ 3 7 + mobGraph φ 0 4 * Δ)
    (hneq : ¬ Associated (mobGraph ψ 0 4) (mobGraph φ 0 4)) :
    Associated (mobGraph χ 0 4) (mobGraph ψ 0 4) := by
  have hv (m : K × K × K × K) (hm : gdet m ≠ 0) :
      (4 : Fin 8) ∈ (mobGraph m 0 4).vars ∧ (7 : Fin 8) ∉ (mobGraph m 0 4).vars := by
    rw [vars_mobGraph hm (by decide : (0 : Fin 8) ≠ 4)]
    decide
  have hno := output_graphs_not_associated hP hMA hvars
    (irreducible_mobGraph hψ (by decide : (0 : Fin 8) ≠ 4))
    (irreducible_mobGraph hφ (by decide : (0 : Fin 8) ≠ 4))
    (hv ψ hψ).1 (hv φ hφ).1 (hv ψ hψ).2 (hv φ hφ).2 hneq hφ hα hβ he he'
  exact (associated_of_three_active_divisors
    (irreducible_mobGraph hψ (by decide : (0 : Fin 8) ≠ 4))
    (irreducible_mobGraph hφ (by decide : (0 : Fin 8) ≠ 4))
    (irreducible_mobGraph hχ (by decide : (0 : Fin 8) ≠ 4)) hneq
    (hv ψ hψ).1 (hv φ hφ).1 (hv χ hχ).1
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide : (5 : Fin 8) ≠ 7))
    (degreeOf_splitDet_le_two hMA 5 4) hdψ hdφ hdχ).resolve_right
      (fun hc ↦ hno hc.symm)

variable [IsAlgClosed K] [CharZero K]

/-- The actual two-stage data retain their supports and determinants, and a
nonfixed successor returns to the original divisor up to a scalar. -/
theorem main_two_stage_graph_cycle (P h : MvPolynomial (Fin 8) K)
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
        ¬ mobGraph χ 0 4 ∣ pderiv 7 P) ∧
      (¬ Associated h (mobGraph φ 0 4) → Associated (mobGraph χ 0 4) h) := by
  obtain ⟨ψ, φ, χ, α, Γ, β, Δ, hψ, hφ, hχ, heψ, he, he',
    hαs, hβs, hΓs, hΔs, hαm, hΓm, hβm, hΔm, hφdata, hχdata⟩ :=
    main_two_stage_normal_forms P h hP hMA hvars hGA hs h4 hirr hNo hAll
      hd hD3 hnot24 hE2
  refine ⟨ψ, φ, χ, α, Γ, β, Δ, hψ, hφ, hχ, heψ, he, he',
    hαs, hβs, hΓs, hΔs, hαm, hΓm, hβm, hΔm, hφdata, hχdata, ?_⟩
  intro hneq
  simpa only [heψ] using
    graph_two_cycle_of_normal_forms hP hMA hvars hψ hφ hχ
      (heψ ▸ hd) hφdata.2.2.1 hχdata.2.2.1
      (fun hv ↦ by simpa using hαs hv) (fun hv ↦ by simpa using hβs hv)
      (by simpa only [heψ] using he) he' (by simpa only [heψ] using hneq)

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
