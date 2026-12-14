/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMultiplicativeInversion
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotComplementaryFactors
public import IntegrableSystems.Classification.O2DirectPhase3.SplitDetCoordinateMobius

/-!
# The actual multiplicative frame is a complementary binomial

This closes reviewed dossier §10.6, including transport of E2 to the
original frame. Root alignment and the common-frame construction are not
assumed to have been proved by this result.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeEnd

open Function Finset MvPolynomial O2Direct
open OneSlotNormalized OneSlotAdditiveForm OneSlotMultiplicativeSupport
open OneSlotMultiplicativeFrame OneSlotMultiplicativeInversion

noncomputable section

variable {K : Type*} [Field K]

/-- The fourth determinant reads off the Wronskian of the two output forms. -/
theorem splitDet_four {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {U1 U0 V1 V0 : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (hform : P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6) :
    splitDet P 4 = rename baseSlots (U1 * V0 - U0 * V1) * X 5 * X 6 := by
  rw [splitDet_eq_pderiv_mul hMA (by decide : (4 : Fin 8) ≠ 7), hform]
  cases b5 <;> cases b6 <;>
    simp [oppositeRule, bitFactor, coefficient, pderiv_base 4 (by decide),
      pderiv_base 7 (by decide), pderiv_X, map_sub, map_mul] <;> ring

/-- Complementary high-coordinate factors multiply to X4 X5 X6. -/
theorem opposite_term_product (U V : MvPolynomial (Fin 8) K) (b5 b6 : Bool) :
    (U * bitFactor 5 b5 * bitFactor 6 b6) *
      (V * X 4 * bitFactor 5 (!b5) * bitFactor 6 (!b6)) = U * V * X 4 * X 5 * X 6 := by
  cases b5 <;> cases b6 <;> simp only [bitFactor, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false] <;> ring

/-- In the actual multiplicative frame, the two output forms have the prescribed base Wronskian. -/
theorem base_wronskian {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ) (hframe : Frame P)
    {U1 U0 V1 V0 : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (hform : P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6) :
    ∃ c : K, c ≠ 0 ∧ rename baseSlots (U1 * V0 - U0 * V1) = C c * baseProduct := by
  obtain ⟨c, hc⟩ := hframe
  have h4 := hc 0
  change splitDet P 4 = C (c 0) * baseProduct * (X 5 * X 6) at h4
  have hn : c 0 ≠ 0 := by
    intro hz
    apply splitDet_ne_zero_of_irrFull hirr hMA hvars (by decide : (4 : Fin 8) ≠ 7)
    simpa [hz] using h4
  refine ⟨c 0, hn, ?_⟩
  rw [splitDet_four hMA hform] at h4
  apply mul_right_cancel₀ (X_ne_zero 5)
  apply mul_right_cancel₀ (X_ne_zero 6)
  linear_combination h4

/-- Generic agreement in the actual multiplicative frame forces a complementary binomial. -/
theorem exists_binomial [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P) :
    ∃ a b : K, ∃ S : Finset (Fin 8), a ≠ 0 ∧ b ≠ 0 ∧ P = OneSlotBinomial.rule a b S := by
  obtain ⟨b5, b6, U1, U0, V1, V0, hform⟩ := opposite_base_rule hirr hMA hvars hframe
  obtain ⟨c, hc, hw⟩ := base_wronskian hirr hMA hvars hframe hform
  obtain ⟨hu, hv⟩ := both_pure hirr hMA hvars hGA hframe hform
  have hwne : (C c * baseProduct : MvPolynomial (Fin 8) K) ≠ 0 := by
    simp [hc, baseProduct]
  have hpure : (U1 = 0 ∧ V0 = 0) ∨ (U0 = 0 ∧ V1 = 0) := by
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hwne (by simpa [hu, hv] using hw.symm)).elim
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact (hwne (by simpa [hu, hv] using hw.symm)).elim
  let A := coefficient U1 U0 * bitFactor 5 b5 * bitFactor 6 b6
  let B := coefficient V1 V0 * X 4 * bitFactor 5 (!b5) * bitFactor 6 (!b6)
  have hP : P = A + B := hform
  have hAB : ∃ d : K, d ≠ 0 ∧ A * B = C d * ∏ i : Fin 8, X i := by
    rcases hpure with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine ⟨-c, neg_ne_zero.mpr hc, ?_⟩
      dsimp only [A, B]
      rw [opposite_term_product]
      simp only [hu, hv, coefficient, map_zero, zero_mul, zero_add, add_zero] at hw ⊢
      simp only [map_sub, map_mul, map_zero, zero_sub, baseProduct, map_neg,
        Fin.prod_univ_eight] at hw ⊢
      linear_combination -(X 7 * X 4 * X 5 * X 6) * hw
    · refine ⟨c, hc, ?_⟩
      dsimp only [A, B]
      rw [opposite_term_product]
      simp only [hu, hv, coefficient, map_zero, zero_mul, zero_add, add_zero] at hw ⊢
      simp only [map_sub, map_mul, map_zero, sub_zero, baseProduct,
        Fin.prod_univ_eight] at hw ⊢
      linear_combination (X 7 * X 4 * X 5 * X 6) * hw
  obtain ⟨d, hd, hprod⟩ := hAB
  obtain ⟨a, b, S, ha, hb, hA, hB⟩ := OneSlotComplementaryFactors.complementary_factors hd hprod
  exact ⟨a, b, S, ha, hb, by rw [hP, hA, hB]; rfl⟩

/-- The actual multiplicative frame has the E2 escape. -/
theorem escapeE2 [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P) : EscapeE2_12_24 P := by
  obtain ⟨a, b, S, _, _, rfl⟩ := exists_binomial hirr hMA hvars hGA hframe
  exact OneSlotBinomial.escapeE2 a b S

/-- A supplied common multiplicative frame gives E2 in the original frame. -/
theorem escapeE2_of_common_frame [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hframe : Frame (cubePull P (fun _ ↦ g))) : EscapeE2_12_24 P := by
  have hQirr := irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hg)
  have hQMA := polyMA_cubePull P (fun _ ↦ g)
  have hQvars := vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hg)
  have hQGA := genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hg
  obtain ⟨a, b, S, _, _, hform⟩ := exists_binomial hQirr hQMA hQvars hQGA hframe
  exact SplitDetCoordinateMobius.escapeE2_of_binomial_frame hMA hg hform

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeEnd
