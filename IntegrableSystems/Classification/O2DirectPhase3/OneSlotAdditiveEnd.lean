/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotRootConstant
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAffineEnd

/-!
# Completion of the additive infinity-frame reduction

The second pole comparison excludes a constant common output root. Together
with its constancy theorem, this removes every mixed term involving slot 7
and one of 4,5,6. This proves the additive case of dossier §10.7, after the
common root has already been placed at infinity.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditiveEnd

open Function Finset MvPolynomial O2Direct OneSlotNormalized OneSlotAdditiveForm
open OneSlotAdditiveCube OneSlotPoleTools OneSlotAdditivePole OneSlotPoleTransfer

noncomputable section

variable {K : Type*} [Field K]

/-- Coefficients sharing a constant root are parallel. -/
theorem parallel_of_constant_root {A B : Fin 3 → MvPolynomial (Fin 4) K} {r : K}
    (hr : ∀ i, B i = -C r * A i) : ∀ i j, A i * B j = A j * B i := by
  intro i j
  rw [hr i, hr j]
  ring

/-- The upper equation at the constant root has only its base remainder. -/
theorem upper_at_constant (F1 F0 : MvPolynomial (Fin 4) K)
    {A B : Fin 3 → MvPolynomial (Fin 4) K} {r : K} (hr : ∀ i, B i = -C r * A i)
    (d b : Fin 4 → MvPolynomial (Fin 11) K) (c : Fin 4) :
    upper F1 A d b c * C r + upper F0 B d b c =
      atBase (upperCube c) (F1 * C r + F0) *
        d (upperLower c 0) * d (upperLower c 1) * d (upperLower c 2) := by
  simp only [upper, cleared, Function.comp_apply, hr, atBase, map_add, map_mul,
    map_neg, rename_C]
  ring

/-- Irreducibility prevents the base remainder at the constant root from vanishing. -/
theorem remainder_ne_zero {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ) {F1 F0 : MvPolynomial (Fin 4) K}
    {A B : Fin 3 → MvPolynomial (Fin 4) K} (hform : P = OneSlotAdditiveForm.rule F1 F0 A B)
    {r : K} (hr : ∀ i, B i = -C r * A i) : F1 * C r + F0 ≠ 0 := by
  intro hz
  apply splitDet_ne_zero_of_irrFull hirr hMA hvars (show high 0 ≠ 7 by decide)
  rw [splitDet_high_of_parallel hMA hform (parallel_of_constant_root hr)]
  have he : F1 * B 0 - F0 * A 0 = 0 := by
    rw [hr 0]
    linear_combination -A 0 * hz
  rw [he, map_zero]

private theorem ev_upper_zero [CharZero K] (F1 F0 F : MvPolynomial (Fin 4) K)
    {A : Fin 3 → MvPolynomial (Fin 4) K} (B G : Fin 3 → MvPolynomial (Fin 4) K)
    (hA : A 2 ≠ 0) :
    ev F1 A 0 (upper F G (lower F1 A) (lower F0 B) 0) =
      -ev F1 A 0 (lower F0 B 0) * ev F1 A 0 (lower F1 A 1) *
        ev F1 A 0 (lower F1 A 2) * toRat (atBase 4 (G 0)) := by
  have hb (H : MvPolynomial (Fin 4) K) : ev F1 A 0 (atBase 4 H) = toRat (atBase 4 H) :=
    substitute_eq_toRat (pderiv_atBase_omitted H (by decide))
  simp only [upper, cleared, Function.comp_apply, upperLower, upperCube,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, map_sub, map_mul, ev_lower F1 hA 0, hb]
  ring

private theorem transferred_constant_root {F : Type*} [Field F] {a b c d r : F}
    (ha : a ≠ 0) (h : a * d = c * b) (hr : a * r + b = 0) : c * r + d = 0 := by
  apply mul_left_cancel₀ ha
  rw [mul_zero]
  linear_combination h + c * hr

/-- Actual generic agreement excludes a nonzero parallel coefficient triple with a constant root. -/
theorem no_constant_root [CharZero K] [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {F1 F0 : MvPolynomial (Fin 4) K}
    {A B : Fin 3 → MvPolynomial (Fin 4) K} (hform : P = OneSlotAdditiveForm.rule F1 F0 A B)
    (hA : ∀ i, A i ≠ 0) {r : K} (hr : ∀ i, B i = -C r * A i) : False := by
  let E := ev F1 A 0
  let d := lower F1 A
  let b := lower F0 B
  let U := upper F1 A d b
  let V := upper F0 B d b
  have hd0 : E (d 0) = 0 := ev_lower F1 (hA 2) 0
  have hd1 : E (d 1) ≠ 0 := by
    have he : E (d 1) = toRat (d 1) :=
      substitute_eq_toRat (pderiv_lower_omitted F1 A (by decide) (by decide))
    rw [he]
    exact toRat_ne_zero_iff.mpr (lower_ne_zero F1 (hA 2) 1)
  have hd2 : E (d 2) ≠ 0 := by
    have he : E (d 2) = toRat (d 2) :=
      substitute_eq_toRat (pderiv_lower_omitted F1 A (by decide) (by decide))
    rw [he]
    exact toRat_ne_zero_iff.mpr (lower_ne_zero F1 (hA 2) 2)
  have hd3 : E (d 3) ≠ 0 :=
    substitute_ne_zero_of_derivative (u := 9) (by decide)
      (pderivFrac_pole_omitted F1 A (by decide) (by decide) (by decide))
      (pderiv_lower_edge F1 A 3 1) (pderiv_atBase_omitted _ (by decide))
      (atBase_ne_zero (hA 1) _)
  have hb0 : E (b 0) ≠ 0 :=
    ev_lower_const_ne_zero hirr hMA hvars hform (parallel_of_constant_root hr) (hA 2) 0
  have hU0 : E (U 0) ≠ 0 := by
    rw [show U 0 = upper F1 A (lower F1 A) (lower F0 B) 0 from rfl,
      ev_upper_zero F1 F0 F1 B A (hA 2)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb0) hd1) hd2)
      (toRat_ne_zero_iff.mpr (atBase_ne_zero (hA 0) 4))
  have hroot0 : E (U 0) * E (C r) + E (V 0) = 0 := by
    have he := congrArg E (upper_at_constant F1 F0 hr d b 0)
    simp only [map_add, map_mul] at he
    change E (U 0) * E (C r) + E (V 0) =
      E (atBase 4 (F1 * C r + F0)) * E (d 0) * E (d 1) * E (d 2) at he
    simpa only [hd0, mul_zero, zero_mul] using he
  have hc : E (U 0) * E (V 3) = E (U 3) * E (V 0) := by
    have he := congrArg E (upper_cross hMA hGA hform 0 3)
    simpa only [map_mul] using he
  have hroot3 := transferred_constant_root hU0 hc hroot0
  have he := congrArg E (upper_at_constant F1 F0 hr d b 3)
  simp only [map_add, map_mul] at he
  change E (U 3) * E (C r) + E (V 3) =
    E (atBase 7 (F1 * C r + F0)) * E (d 1) * E (d 2) * E (d 3) at he
  rw [hroot3] at he
  have hF : E (atBase 7 (F1 * C r + F0)) ≠ 0 := by
    have hf : E (atBase 7 (F1 * C r + F0)) = toRat (atBase 7 (F1 * C r + F0)) :=
      substitute_eq_toRat (pderiv_atBase_omitted _ (by decide))
    rw [hf]
    exact toRat_ne_zero_iff.mpr (atBase_ne_zero (remainder_ne_zero hirr hMA hvars hform hr) 7)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hF hd1) hd2) hd3) he.symm

/-- Generic agreement removes all output slopes in the parallel high-coordinate forms. -/
theorem slopes_eq_zero [CharZero K] [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {F1 F0 : MvPolynomial (Fin 4) K}
    {A B : Fin 3 → MvPolynomial (Fin 4) K} (hform : P = OneSlotAdditiveForm.rule F1 F0 A B)
    (hne : ∀ i, ¬(A i = 0 ∧ B i = 0)) (hpar : ∀ i j, A i * B j = A j * B i) :
    ∀ i, A i = 0 := by
  intro i
  by_contra hi
  have hA := slopes_ne_zero_of_one hpar hne hi
  obtain ⟨r, hr⟩ := OneSlotRootConstant.common_root_constant hirr hMA hvars hGA hform hpar hA
  exact no_constant_root hirr hMA hvars hGA hform hA hr

/-- The actual additive infinity-frame hypothesis implies the full affine normal form. -/
theorem affine4567_of_additive_frame [CharZero K] [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    (hfree : ∀ i j : Fin 3, (splitDet P (high i)).degreeOf (high j) = 0) : Affine4567 P := by
  obtain ⟨F1, F0, A, B, hform, hne, hpar⟩ := exists_parallel_rule hirr hMA hvars hfree
  have hA := slopes_eq_zero hirr hMA hvars hGA hform hne hpar
  have hcoef : ∀ k : Fin 8, 4 ≤ k →
      ∃ F : MvPolynomial (Fin 4) K, pderiv k P = rename baseSlots F := by
    intro k hk
    have hcases : ∀ k : Fin 8, 4 ≤ k → k = 7 ∨ ∃ i, high i = k := by decide
    rcases hcases k hk with rfl | ⟨i, rfl⟩
    · refine ⟨F1, ?_⟩
      rw [hform, pderiv_rule_seven]
      simp only [hA, map_zero, zero_mul, sum_const_zero, add_zero]
    · refine ⟨B i, ?_⟩
      rw [hform, pderiv_rule_high, coefficient, hA, map_zero, zero_mul, zero_add]
  intro j k hj hk _
  obtain ⟨F, hF⟩ := hcoef k hk
  rw [hF]
  exact pderiv_base j hj F

/-- A supplied common additive frame closes the direct classification when E2 is excluded. -/
theorem irrClass_of_additive_frame [CharZero K] [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) (hNE2 : ¬ EscapeE2 P)
    {g : K × K × K × K} (hg : gdet g ≠ 0)
    (hfree : ∀ i j : Fin 3,
      (splitDet (cubePull P fun _ ↦ g) (high i)).degreeOf (high j) = 0) :
    O2Thm5Statement.IrrClass P := by
  have hAff := affine4567_of_additive_frame (irreducible_cubePull_const hirr hMA hvars hg)
    (polyMA_cubePull P _) (vars_cubePull_const hirr hMA hvars hg)
    (genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hg) hfree
  obtain ⟨g', hg', hd⟩ := OneSlotAffineEnd.affine4567End P hirr hMA hvars hGA hNE2 g hg hAff
  exact O2DirectPhase2.irrClass_of_mobius_totalDegree_le_two (by norm_num) hirr hMA hvars hGA hg' hd

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditiveEnd
