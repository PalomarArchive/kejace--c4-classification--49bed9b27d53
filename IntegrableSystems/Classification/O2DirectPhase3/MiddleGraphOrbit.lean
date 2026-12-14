/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.MiddleGraphRelabel
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorTwoTerm

/-!
# Algebraic cycles of the middle graphs

The existing polynomial graph arguments are transported from04/37 to05/27.
The actual determinant is D6, with degree at most two in slot5. No
cube-agreement transport is used or required by these implications.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MiddleGraphOrbit
open Function Finset MvPolynomial O2Direct FaceLemmaAux
open O2ListLevelTwist ParityPencil MobiusGraphFactor GraphOrbitAlgebra MiddleGraphRelabel
noncomputable section
variable {K : Type*} [Field K]

/-- A third middle graph divisor closes a nonfixed two-cycle by the degree budget. -/
theorem two_cycle {P a G b H : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {ψ φ χ : K × K × K × K} (hψ : gdet ψ ≠ 0) (hφ : gdet φ ≠ 0) (hχ : gdet χ ≠ 0)
    (hdψ : mobGraph ψ 0 5 ∣ splitDet P 6) (hdφ : mobGraph φ 0 5 ∣ splitDet P 6)
    (hdχ : mobGraph χ 0 5 ∣ splitDet P 6)
    (has : a.vars ⊆ {0, 1, 3, 4, 5, 6}) (hbs : b.vars ⊆ {0, 1, 3, 4, 5, 6})
    (he : P = a * mobGraph φ 2 7 + mobGraph ψ 0 5 * G)
    (he' : P = b * mobGraph χ 2 7 + mobGraph φ 0 5 * H)
    (hneq : ¬ Associated (mobGraph ψ 0 5) (mobGraph φ 0 5)) :
    Associated (mobGraph χ 0 5) (mobGraph ψ 0 5) := by
  have hneq' : ¬ Associated (mobGraph ψ 0 4) (mobGraph φ 0 4) := by
    intro ha
    apply hneq
    simpa only [rename_graph, slots_apply, Matrix.cons_val] using ha.map (rename slots)
  have hαs : (rename slots a).vars ⊆ {0, 1, 2, 4, 5, 6} := vars_subset has (by decide)
  have hβs : (rename slots b).vars ⊆ {0, 1, 2, 4, 5, 6} := vars_subset hbs (by decide)
  have heR : rename slots P = rename slots a * mobGraph φ 3 7 +
      mobGraph ψ 0 4 * rename slots G := by
    simpa only [map_add, map_mul, rename_graph, slots_apply, Matrix.cons_val] using
      congrArg (rename slots) he
  have heR' : rename slots P = rename slots b * mobGraph χ 3 7 +
      mobGraph φ 0 4 * rename slots H := by
    simpa only [map_add, map_mul, rename_graph, slots_apply, Matrix.cons_val] using
      congrArg (rename slots) he'
  have hv (m : K × K × K × K) (hm : gdet m ≠ 0) :
      (4 : Fin 8) ∈ (mobGraph m 0 4).vars ∧ (7 : Fin 8) ∉ (mobGraph m 0 4).vars := by
    rw [vars_mobGraph hm (by decide : (0 : Fin 8) ≠ 4)]
    decide
  have hno := output_graphs_not_associated
    (DiagRootPermute.irreducible_rename slots hP)
    (DiagRootPermute.polyMA_rename slots hMA) (DiagRootPermute.vars_full_rename slots hvars)
    (irreducible_mobGraph hψ (by decide : (0 : Fin 8) ≠ 4))
    (irreducible_mobGraph hφ (by decide : (0 : Fin 8) ≠ 4))
    (hv ψ hψ).1 (hv φ hφ).1 (hv ψ hψ).2 (hv φ hφ).2 hneq' hφ
    (fun hx ↦ (by decide : (7 : Fin 8) ∉ ({0, 1, 2, 4, 5, 6} : Finset _)) (hαs hx))
    (fun hx ↦ (by decide : (7 : Fin 8) ∉ ({0, 1, 2, 4, 5, 6} : Finset _)) (hβs hx)) heR heR'
  have hnot : ¬ Associated (mobGraph χ 0 5) (mobGraph φ 0 5) := by
    intro hc
    apply hno
    simpa only [rename_graph, slots_apply, Matrix.cons_val] using hc.symm.map (rename slots)
  have h5 (m : K × K × K × K) (hm : gdet m ≠ 0) :
      (5 : Fin 8) ∈ (mobGraph m 0 5).vars := by
    rw [vars_mobGraph hm (by decide : (0 : Fin 8) ≠ 5)]
    decide
  exact (associated_of_three_active_divisors
    (irreducible_mobGraph hψ (by decide : (0 : Fin 8) ≠ 5))
    (irreducible_mobGraph hφ (by decide : (0 : Fin 8) ≠ 5))
    (irreducible_mobGraph hχ (by decide : (0 : Fin 8) ≠ 5)) hneq
    (h5 ψ hψ) (h5 φ hφ) (h5 χ hχ)
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide : (6 : Fin 8) ≠ 7))
    (degreeOf_splitDet_le_two hMA 6 5) hdψ hdφ hdχ).resolve_right hnot

/-- A middle two-cycle gives matched graph pairs with nonzero four-variable coefficients. -/
theorem two_term [Infinite K] {P a G b H : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    {ψ φ χ : K × K × K × K} (hψ : gdet ψ ≠ 0) (hφ : gdet φ ≠ 0)
    (has : a.vars ⊆ {0, 1, 3, 4, 5, 6}) (hbs : b.vars ⊆ {0, 1, 3, 4, 5, 6})
    (he : P = a * mobGraph φ 2 7 + mobGraph ψ 0 5 * G)
    (he' : P = b * mobGraph χ 2 7 + mobGraph φ 0 5 * H)
    (hneq : ¬ Associated (mobGraph ψ 0 5) (mobGraph φ 0 5))
    (hcycle : Associated (mobGraph χ 0 5) (mobGraph ψ 0 5)) :
    ∃ q r : MvPolynomial (Fin 8) K,
      P = mobGraph φ 0 5 * q * mobGraph φ 2 7 + mobGraph ψ 0 5 * r * mobGraph ψ 2 7 ∧
      q ≠ 0 ∧ r ≠ 0 ∧ q.vars ⊆ {1, 3, 4, 6} ∧ r.vars ⊆ {1, 3, 4, 6} ∧
      PolyMA q ∧ PolyMA r := by
  have hneq' : ¬ Associated (mobGraph ψ 0 4) (mobGraph φ 0 4) := by
    intro ha
    apply hneq
    simpa only [rename_graph, slots_apply, Matrix.cons_val] using ha.map (rename slots)
  have hcycle' : Associated (mobGraph χ 0 4) (mobGraph ψ 0 4) := by
    simpa only [rename_graph, slots_apply, Matrix.cons_val] using hcycle.map (rename slots)
  have hαs : (rename slots a).vars ⊆ {0, 1, 2, 4, 5, 6} := vars_subset has (by decide)
  have hβs : (rename slots b).vars ⊆ {0, 1, 2, 4, 5, 6} := vars_subset hbs (by decide)
  have heR : rename slots P = rename slots a * mobGraph φ 3 7 +
      mobGraph ψ 0 4 * rename slots G := by
    simpa only [map_add, map_mul, rename_graph, slots_apply, Matrix.cons_val] using
      congrArg (rename slots) he
  have heR' : rename slots P = rename slots b * mobGraph χ 3 7 +
      mobGraph φ 0 4 * rename slots H := by
    simpa only [map_add, map_mul, rename_graph, slots_apply, Matrix.cons_val] using
      congrArg (rename slots) he'
  obtain ⟨q, r, heq, hq, hr, hqs, hrs, hqm, hrm⟩ := FaceDivisor.two_term_of_graph_cycle
    (DiagRootPermute.irreducible_rename slots hP)
    (DiagRootPermute.polyMA_rename slots hMA) (DiagRootPermute.vars_full_rename slots hvars)
    hψ hφ hαs hβs heR heR' hneq' hcycle'
  refine ⟨rename slots q, rename slots r, ?_, ?_, ?_, vars_subset hqs (by decide),
    vars_subset hrs (by decide), DiagRootPermute.polyMA_rename slots hqm,
    DiagRootPermute.polyMA_rename slots hrm⟩
  · simpa only [map_add, map_mul, rename_graph, slots_apply, Matrix.cons_val, rename_twice] using
      congrArg (rename slots) heq
  · exact fun hz ↦ hq (rename_injective slots slots.injective (by simpa only [map_zero] using hz))
  · exact fun hz ↦ hr (rename_injective slots slots.injective (by simpa only [map_zero] using hz))

end
end IntegrableSystems.CubeType.O2DirectPhase3.MiddleGraphOrbit
