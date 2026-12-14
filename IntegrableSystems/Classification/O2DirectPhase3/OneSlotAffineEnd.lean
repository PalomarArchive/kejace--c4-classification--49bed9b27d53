/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotTranslation
public import IntegrableSystems.Classification.O2DirectPhase3.SplitDetMobius

/-!
# The exact affine one-slot endgame

Closes `Affine4567EndProp` over an infinite characteristic-zero field, including
transport through its arbitrary initial common Möbius frame. This is reviewed
§10.8 together with the determinant covariance in §10.1. The separate
`OneSlotNormalFormProp` is not assumed to be proved here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAffineEnd

open Function Finset MvPolynomial O2Direct
open OneSlotCocycle OneSlotRational OneSlotReciprocal OneSlotTranslation

noncomputable section

variable {K : Type*} [Field K]

/-- The constant reciprocal gives a constant split-determinant ratio, before invoking E2. -/
theorem splitDet_two_eq_of_inverse_const [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K} (hform : P = OneSlotPolynomial.rule A B G4 G5 G6)
    {a : RatF (Fin 1) K} (ha : a ≠ 0) {k4 k5 k6 f : K}
    (h4 : ratio A G4 = algebraMap K (RatF (Fin 4) K) k4 * single (0 : Fin 4) a / single (3 : Fin 4) a)
    (h5 : ratio A G5 = algebraMap K (RatF (Fin 4) K) k5 * single (0 : Fin 4) a / single (2 : Fin 4) a)
    (h6 : ratio A G6 = algebraMap K (RatF (Fin 4) K) k6 * single (0 : Fin 4) a / single (1 : Fin 4) a)
    (hf : a⁻¹ = algebraMap K (RatF (Fin 1) K) f) :
    splitDet P 2 = C (-k6) * splitDet P 4 := by
  have hA := OneSlotPolynomial.slope_ne_zero_of_fullSupport hMA hvars hform
  rw [mul_div_assoc, single_div_single_of_inverse_const ha hf, mul_one] at h4 h5 h6
  have hG4 := coefficient_eq_of_constant_ratio hA h4
  have hG5 := coefficient_eq_of_constant_ratio hA h5
  have hG6 := coefficient_eq_of_constant_ratio hA h6
  have hconst : P = OneSlotConstant.rule A B k4 k5 k6 := by
    rw [hform, hG4, hG5, hG6]
    simp only [OneSlotPolynomial.rule, OneSlotConstant.rule, map_mul, map_neg, rename_C]
    ring
  exact OneSlotConstant.splitDet_two_eq hMA hGA hconst hA

/-- **The exact affine endgame.** No-E2 is needed only in the original frame. -/
theorem affine4567End [Infinite K] [CharZero K] : Affine4567EndProp K := by
  intro P hirr hMA hvars hGA hNE2 g hg hAff
  let Q := cubePull P (fun _ ↦ g)
  have hQirr : Irreducible Q := irreducible_cubePull_const hirr hMA hvars hg
  have hQMA : PolyMA Q := polyMA_cubePull P _
  have hQvars : Q.vars = univ := vars_cubePull_const hirr hMA hvars hg
  have hQGA : GenericAgree (evalP Q) := genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hg
  obtain ⟨A, B, G4, G5, G6, hform⟩ := OneSlotPolynomial.exists_rule_of_affine4567 hQMA hAff
  obtain ⟨a, k4, k5, k6, e, f, ha, hk4, hk5, hk6, h4, h5, h6, hrec⟩ :=
    exists_affine_reciprocal hQMA hQvars hQGA hform
  have he : e ≠ 0 := by
    intro he0
    have hf : a⁻¹ = algebraMap K (RatF (Fin 1) K) f := by simpa [he0] using hrec
    have hc := splitDet_two_eq_of_inverse_const hQMA hQvars hQGA hform ha h4 h5 h6 hf
    exact hNE2 (Or.inl (SplitDetMobius.escapeE2_of_const_ratio_pull hMA hg hc))
  obtain ⟨t, ht⟩ := exists_translation_of_affine_reciprocal hQirr hQMA hQvars hQGA hform
    ha hk4 hk5 hk6 he h4 h5 h6 hrec
  refine ⟨gmul g (1, t, 0, 1), ?_, ?_⟩
  · rw [gdet_gmul]
    simpa [gdet] using hg
  · simpa only [Q, cubePull_cubePull hMA] using ht

/-- The remaining one-slot obligation is the normal-form reduction alone. -/
theorem branchBOneSlot_of_normalForm [Infinite K] [CharZero K]
    (hN : OneSlotNormalFormProp K) : BranchBOneSlotProp K :=
  branchBOneSlot_of_parts hN affine4567End

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAffineEnd
