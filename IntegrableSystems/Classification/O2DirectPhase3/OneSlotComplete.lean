/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAdditiveAlignment
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAllMultiplicative

/-!
# The complete independent one-slot branch of O2

Reviewed dossier Theorem 10.1, §§10.2–10.8. The factors are extracted from
the actual polynomial; GA yields S and Y; mixed types are excluded; both
root configurations are aligned and both endgames are kernel checked.
No hypothesis of a supplied common frame or proportional factors remains.
The other branches of independent Path A are separate obligations.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotComplete

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairTypes
open OneSlotAdditiveAlignment OneSlotAllMultiplicative OneSlotCommonFrame

noncomputable section

variable {K : Type*} [Field K] [Infinite K] [CharZero K] [IsAlgClosed K]

/-- The exact formerly-open normal-form interface is now inhabited. -/
theorem oneSlotNormalForm : OneSlotNormalFormProp K := by
  intro P hirr hMA hvars hGA hNE2 hslot
  obtain ⟨c, q, hF⟩ := exists_factored hirr hMA hvars hslot
  rcases pair_type_dichotomy hirr hMA hvars hGA hF with hA | hM
  · obtain ⟨g, hg, hfree⟩ := exists_additive_common_frame hirr hMA hvars hGA hF hA
    refine ⟨g, hg, ?_⟩
    apply OneSlotAdditiveEnd.affine4567_of_additive_frame
      (irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hg))
      (polyMA_cubePull P _)
      (vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hg))
      (genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hg)
    simpa only [high_eq] using hfree
  · exact (hNE2 (Or.inl (escapeE2_of_all_multiplicative hirr hMA hvars hGA hF hM))).elim

/-- The exact one-slot branch interface closes without any new assumptions. -/
theorem branchBOneSlot : BranchBOneSlotProp K :=
  branchBOneSlot_of_parts oneSlotNormalForm OneSlotAffineEnd.affine4567End

/-- Direct classification of every actual one-slot rule outside E2. -/
theorem irrClass_of_oneSlot {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hNE2 : ¬ EscapeE2 P) (hslot : OneSlotSplitDets P) :
    O2Thm5Statement.IrrClass P := by
  obtain ⟨c, q, hF⟩ := exists_factored hirr hMA hvars hslot
  rcases pair_type_dichotomy hirr hMA hvars hGA hF with hA | hM
  · exact irrClass_of_all_additive hirr hMA hvars hGA hNE2 hF hA
  · exact (hNE2 (Or.inl (escapeE2_of_all_multiplicative hirr hMA hvars hGA hF hM))).elim

/-- The complete one-slot conclusion, retaining the explicit E2 alternative. -/
theorem oneSlot_classification {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hslot : OneSlotSplitDets P) :
    EscapeE2 P ∨ O2Thm5Statement.IrrClass P := by
  by_cases hE2 : EscapeE2 P
  · exact Or.inl hE2
  · exact Or.inr (irrClass_of_oneSlot hirr hMA hvars hGA hE2 hslot)

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotComplete
