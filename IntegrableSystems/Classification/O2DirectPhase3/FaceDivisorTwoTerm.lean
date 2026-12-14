/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorGraphCycle
public import IntegrableSystems.Classification.O2DirectPhase3.TwoGraphDecomposition

/-!
# The actual fixed-graph or two-term polynomial normal form

The graph two-cycle identifies the second successor with the original
face graph. Polynomial coefficient extraction then gives the nonfixed
two-term form of private-graph Lemma 8(c,d), with nonzero coefficients
supported on the four middle slots. The fixed case retains the single
graph normal form needed by the reflection argument.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct FaceLemmaAux
open MobiusGraphFactor MobiusNormalForm GraphOrbitAlgebra TwoGraphDecomposition
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K] [Infinite K]

/-- The nonfixed graph cycle gives the two-term form with matched graph pairs
and nonzero, separately affine four-variable polynomial coefficients. -/
theorem two_term_of_graph_cycle {P α Γ β Δ : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {ψ φ χ : K × K × K × K} (hψ : gdet ψ ≠ 0) (hφ : gdet φ ≠ 0)
    (hαs : α.vars ⊆ {0, 1, 2, 4, 5, 6}) (hβs : β.vars ⊆ {0, 1, 2, 4, 5, 6})
    (he : P = α * mobGraph φ 3 7 + mobGraph ψ 0 4 * Γ)
    (he' : P = β * mobGraph χ 3 7 + mobGraph φ 0 4 * Δ)
    (hneq : ¬ Associated (mobGraph ψ 0 4) (mobGraph φ 0 4))
    (hcycle : Associated (mobGraph χ 0 4) (mobGraph ψ 0 4)) :
    ∃ q r : MvPolynomial (Fin 8) K,
      P = mobGraph φ 0 4 * q * mobGraph φ 3 7 +
        mobGraph ψ 0 4 * r * mobGraph ψ 3 7 ∧
      q ≠ 0 ∧ r ≠ 0 ∧ q.vars ⊆ {1, 2, 5, 6} ∧ r.vars ⊆ {1, 2, 5, 6} ∧
      PolyMA q ∧ PolyMA r := by
  obtain ⟨c, hc⟩ := associated_graph_scalar hcycle.symm
  have he'' : P = (C c * β) * mobGraph ψ 3 7 + mobGraph φ 0 4 * Δ := by
    simpa only [hc, mul_assoc, mul_left_comm] using he'
  have hβs' : (C c * β).vars ⊆ {0, 1, 2, 4, 5, 6} :=
    (show (C c * β).vars ⊆ β.vars by
      simpa only [vars_C, empty_union] using vars_mul (C c) β).trans hβs
  exact two_term_of_normal_forms hP hMA hvars
    (irreducible_mobGraph hψ (by decide : (0 : Fin 8) ≠ 4))
    (irreducible_mobGraph hφ (by decide : (0 : Fin 8) ≠ 4)) hneq
    (by simp [vars_mobGraph hψ (by decide : (0 : Fin 8) ≠ 4)])
    (by simp [vars_mobGraph hψ (by decide : (0 : Fin 8) ≠ 4)])
    (by simp [vars_mobGraph hφ (by decide : (0 : Fin 8) ≠ 4)])
    (by simp [vars_mobGraph hφ (by decide : (0 : Fin 8) ≠ 4)])
    (vars_mobGraphGen_subset ψ 0 4) (vars_mobGraphGen_subset φ 0 4) hαs hβs' hφ hψ
    (not_associated_graph_opposite (fun hh ↦ hneq hh.symm)) he he''

variable [IsAlgClosed K] [CharZero K]

omit [Infinite K] in
/-- On the actual first-face main branch, the rule has either the fixed-graph
normal form or a two-term form with distinct matched graph pairs. All
multipliers are polynomials with the stated supports and separate affinity. -/
theorem main_graph_dichotomy (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P) :
    ∃ ψ : K × K × K × K, gdet ψ ≠ 0 ∧ h = mobGraph ψ 0 4 ∧
      ((∃ a G : MvPolynomial (Fin 8) K,
          P = a * mobGraph ψ 3 7 + h * G ∧
          a.vars ⊆ {0, 1, 2, 4, 5, 6} ∧ G.vars ⊆ {1, 2, 3, 5, 6, 7} ∧
          PolyMA a ∧ PolyMA G) ∨
        ∃ (φ : K × K × K × K) (q r : MvPolynomial (Fin 8) K),
          gdet φ ≠ 0 ∧ ¬ Associated h (mobGraph φ 0 4) ∧
          P = mobGraph φ 0 4 * q * mobGraph φ 3 7 + h * r * mobGraph ψ 3 7 ∧
          q ≠ 0 ∧ r ≠ 0 ∧ q.vars ⊆ {1, 2, 5, 6} ∧ r.vars ⊆ {1, 2, 5, 6} ∧
          PolyMA q ∧ PolyMA r) := by
  obtain ⟨ψ, φ, χ, α, Γ, β, Δ, hψ, hφ, hχ, heψ, he, he',
    hαs, hβs, hΓs, hΔs, hαm, hΓm, hβm, hΔm, hφdata, hχdata, hcycle⟩ :=
    main_two_stage_graph_cycle P h hP hMA hvars hGA hs h4 hirr hNo hAll
      hd hD3 hnot24 hE2
  refine ⟨ψ, hψ, heψ, ?_⟩
  by_cases hf : Associated h (mobGraph φ 0 4)
  · obtain ⟨c, hc⟩ := associated_graph_scalar (by simpa only [heψ] using hf)
    exact Or.inl ⟨C c * α, Γ,
      by simpa only [hc, mul_assoc, mul_left_comm] using he,
      (show (C c * α).vars ⊆ α.vars by
        simpa only [vars_C, empty_union] using vars_mul (C c) α).trans hαs,
      hΓs, fun i ↦ (degreeOf_C_mul_le α i c).trans (hαm i), hΓm⟩
  · obtain ⟨q, r, hqr⟩ := two_term_of_graph_cycle hP hMA hvars hψ hφ hαs hβs
      (by simpa only [heψ] using he) he'
      (by simpa only [heψ] using hf) (by simpa only [heψ] using hcycle hf)
    exact Or.inr ⟨φ, q, r, hφ, hf, by simpa only [← heψ] using hqr⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
