/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMultiplicativePure
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotReciprocalBlocks

/-!
# Common inversion in the multiplicative frame

The normalized determinant equations are preserved by common inversion.
Reciprocity transfers the already proved finite-slice purity to infinity.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeInversion

open Function Finset MvPolynomial O2Direct
open OneSlotNormalized OneSlotAdditiveForm OneSlotMultiplicativeSupport
open OneSlotMultiplicativeLower OneSlotMultiplicativeFrame OneSlotReciprocalBlocks

noncomputable section

variable {K : Type*} [Field K]

/-- The common inversion matrix. -/
def inversion : K × K × K × K := (0, 1, 1, 0)

/-- Common inversion is invertible. -/
theorem inversion_det : gdet (inversion (K := K)) ≠ 0 := by simp [inversion, gdet]

/-- The displayed determinant monomial is the product over the six other slots. -/
theorem determinant_product (i : Fin 3) :
    (baseProduct * otherProduct i : MvPolynomial (Fin 8) K) =
      ∏ k ∈ (univ.erase (high i)).erase 7, X k := by
  have hs : ∀ i : Fin 3, (univ.erase (high i)).erase 7 =
      ![({0, 1, 2, 3, 5, 6} : Finset (Fin 8)), {0, 1, 2, 3, 4, 6}, {0, 1, 2, 3, 4, 5}] i := by decide
  rw [hs]
  fin_cases i <;> simp [baseProduct, otherProduct] <;> ring

/-- A monomial split determinant is fixed by common inversion. -/
theorem splitDet_inversion [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {j : Fin 8} (hj : j ≠ 7) {c : K}
    (hD : splitDet P j = C c * ∏ k ∈ (univ.erase j).erase 7, X k) :
    splitDet (cubePull P (fun _ ↦ inversion)) j = splitDet P j := by
  let : Infinite (RatF (Fin 8) K) := Infinite.of_injective
    (algebraMap K (RatF (Fin 8) K)) (algebraMap K (RatF (Fin 8) K)).injective
  let z : Fin 8 → RatF (Fin 8) K := fun k ↦ toRat (X k)
  have hd : ∀ k, SplitDetMobius.den (inversion (K := K)) (z k) ≠ 0 := by
    intro k
    simp [SplitDetMobius.den, inversion, z]
  have h := SplitDetMobius.aeval_splitDet_cubePull hMA inversion hj z hd
  have hz (Q : MvPolynomial (Fin 8) K) : aeval z Q = toRat Q := by
    simpa [z] using (toRat_rename (id : Fin 8 → Fin 8) Q).symm
  rw [hz, hD] at h
  simp only [map_mul, aeval_C, map_prod, aeval_X] at h
  simp only [inversion, gdet, SplitDetMobius.den, SplitDetMobius.val, map_zero, map_one,
    zero_mul, one_mul, add_zero, zero_add, mul_one, zero_sub, map_neg, neg_one_sq, one_div] at h
  rw [Finset.prod_inv_distrib] at h
  have hp : (∏ k ∈ (univ.erase j).erase 7, z k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ toRat_ne_zero_iff.mpr (X_ne_zero k)
  apply toRat_injective
  change toRat (splitDet (cubePull P (fun _ ↦ (0, 1, 1, 0))) j) = _
  rw [h, hD]
  simp only [map_mul, map_prod]
  change (∏ k ∈ (univ.erase j).erase 7, z k) ^ 2 *
      (toRat (C c) * (∏ k ∈ (univ.erase j).erase 7, z k)⁻¹) =
    toRat (C c) * (∏ k ∈ (univ.erase j).erase 7, z k)
  field_simp

/-- Common inversion preserves the entire multiplicative determinant frame. -/
theorem frame_inversion [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hf : Frame P) : Frame (cubePull P (fun _ ↦ inversion)) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨c, fun i ↦ ?_⟩
  have hD : splitDet P (high i) = C (c i) * ∏ k ∈ (univ.erase (high i)).erase 7, X k := by
    rw [hc, ← determinant_product]
    ring
  rw [splitDet_inversion hMA (by fin_cases i <;> decide) hD]
  exact hc i

/-- An output bit of the opposite-corner form is the corresponding pair of base coefficients. -/
theorem output_bit [CharZero K] (U1 U0 V1 V0 : MvPolynomial (Fin 4) K) (b5 b6 b7 : Bool) :
    bitCoeff 7 b7 (oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6) =
      oppositeRule (rename baseSlots (if b7 then U1 else U0))
        (rename baseSlots (if b7 then V1 else V0)) b5 b6 := by
  have hb (F : MvPolynomial (Fin 4) K) :
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 7 0) (rename baseSlots F) =
        rename baseSlots F :=
    OneSlotPairCoefficients.evalVarZero_eq_self (pderiv_base 7 (by decide) F)
  cases b7
  · cases b5 <;> cases b6 <;>
      simp only [bitCoeff, oppositeRule, coefficient, bitFactor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false, evalVarZero, map_add, map_mul, map_one,
        aeval_X, update_self, mul_zero, zero_add, mul_one, hb]
    all_goals simp [update_of_ne]
  · cases b5 <;> cases b6 <;>
      simp [bitCoeff, oppositeRule, bitFactor, pderiv_coefficient_seven, pderiv_X] <;> ring

/-- The finite and infinite coefficient blocks select the two opposite forms. -/
theorem block_opposite [CharZero K] (U1 U0 V1 V0 : MvPolynomial (Fin 4) K)
    (b5 b6 b7 a : Bool) :
    block (oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6) a b7 =
      rename baseSlots
        (if a = b5 then (if b7 then U1 else U0) else (if b7 then V1 else V0)) *
        bitFactor 4 (a != b5) * bitFactor 6 (if a = b5 then b6 else !b6) := by
  rw [block, output_bit]
  have hb (F : MvPolynomial (Fin 4) K) :
      aeval (update (X : Fin 8 → MvPolynomial (Fin 8) K) 5 0) (rename baseSlots F) =
        rename baseSlots F :=
    OneSlotPairCoefficients.evalVarZero_eq_self (pderiv_base 5 (by decide) F)
  simp only [aeval_eq_bind₁] at hb
  cases a <;> cases b5 <;> cases b6 <;> cases b7 <;>
    simp [bitCoeff, oppositeRule, bitFactor, evalVarZero, hb, pderiv_base 5 (by decide), pderiv_X] <;> ring

/-- A zero coefficient block is precisely a zero base coefficient. -/
theorem block_opposite_eq_zero [CharZero K] (U1 U0 V1 V0 : MvPolynomial (Fin 4) K)
    (b5 b6 b7 a : Bool) :
    block (oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6) a b7 = 0 ↔
      (if a = b5 then (if b7 then U1 else U0) else (if b7 then V1 else V0)) = 0 := by
  rw [block_opposite, mul_eq_zero, mul_eq_zero]
  simp only [bitFactor_ne_zero, or_false]
  exact map_eq_zero_iff _ (rename_injective _ (by decide : Injective baseSlots))

/-- The finite-slice purity theorem in representation-independent coefficient form. -/
theorem finite_block_zero [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P) :
    ∃ b7 : Bool, BlockZero P false b7 := by
  obtain ⟨b5, b6, U1, U0, V1, V0, hform⟩ := opposite_base_rule hirr hMA hvars hframe
  have hp := OneSlotMultiplicativePure.selected_pure hirr hMA hvars hGA hframe hform
  rcases hp with hs | hs
  · refine ⟨true, (block_eq_zero_iff hMA false true).mp ?_⟩
    rw [hform, block_opposite_eq_zero]
    cases b5 <;> simpa [selected] using hs
  · refine ⟨false, (block_eq_zero_iff hMA false false).mp ?_⟩
    rw [hform, block_opposite_eq_zero]
    cases b5 <;> simpa [selected] using hs

/-- Common inversion gives the matching purity statement at X5 = infinity. -/
theorem infinite_block_zero [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P) :
    ∃ b7 : Bool, BlockZero P true b7 := by
  have hQMA := polyMA_cubePull P (fun _ ↦ inversion)
  have hQirr := irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ inversion_det)
  have hQvars := vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ inversion_det)
  have hQGA := genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA inversion_det
  obtain ⟨b, hb⟩ := finite_block_zero hQirr hQMA hQvars hQGA (frame_inversion hMA hframe)
  exact ⟨!b, blockZero_inversion hb⟩

/-- Both coefficient forms of the actual opposite-corner representation are pure in X7. -/
theorem both_pure [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hframe : Frame P)
    {U1 U0 V1 V0 : MvPolynomial (Fin 4) K} {b5 b6 : Bool}
    (hform : P = oppositeRule (coefficient U1 U0) (coefficient V1 V0) b5 b6) :
    (U1 = 0 ∨ U0 = 0) ∧ (V1 = 0 ∨ V0 = 0) := by
  obtain ⟨a, ha⟩ := finite_block_zero hirr hMA hvars hGA hframe
  obtain ⟨b, hb⟩ := infinite_block_zero hirr hMA hvars hGA hframe
  have ha' := (block_eq_zero_iff hMA false a).mpr ha
  have hb' := (block_eq_zero_iff hMA true b).mpr hb
  rw [hform, block_opposite_eq_zero] at ha' hb'
  cases b5 <;> cases a <;> cases b <;> simp_all

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotMultiplicativeInversion
