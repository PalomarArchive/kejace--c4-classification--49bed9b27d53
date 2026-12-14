/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAdditivePole
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotRational

/-!
# Transfer of the common output root across a lower pole

The first pole comparison of dossier §10.7, with the base substitution proved
injective by its triangular Jacobian. No fraction-field specialization at a
vanishing denominator is used.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPoleTransfer

open Function Finset MvPolynomial O2Direct OneSlotNormalized OneSlotAdditiveForm
open OneSlotAdditiveCube OneSlotPoleTools OneSlotAdditivePole

noncomputable section

variable {K : Type*} [Field K]

/-- The fourth upper base after the `x₂₄` pole substitution. -/
def rightBase (F : MvPolynomial (Fin 4) K) (A : Fin 3 → MvPolynomial (Fin 4) K) :
    Fin 4 → RatF (Fin 11) K := ![toRat (X 4), toRat (X 7), pole F A 1, toRat (X 10)]

/-- The actual specialization on the fourth upper base is this explicit rational evaluation. -/
theorem ev_atBase_seven (F G : MvPolynomial (Fin 4) K)
    (A : Fin 3 → MvPolynomial (Fin 4) K) :
    ev F A 1 (atBase 7 G) = aeval (rightBase F A) G := by
  rw [ev, substitute, atBase, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp [rightBase, baseOnCube, lowerEdges]

/-- The first upper base is untouched by the `x₂₄` pole substitution. -/
theorem ev_atBase_four [CharZero K] (F G : MvPolynomial (Fin 4) K)
    (A : Fin 3 → MvPolynomial (Fin 4) K) :
    ev F A 1 (atBase 4 G) = toRat (atBase 4 G) :=
  substitute_eq_toRat (pderiv_atBase_omitted G (by decide))

/-- A nonzero edge coefficient makes a lower slope nonzero. -/
theorem lower_ne_zero (F : MvPolynomial (Fin 4) K)
    {A : Fin 3 → MvPolynomial (Fin 4) K} {i : Fin 3} (hA : A i ≠ 0) (c : Fin 4) :
    lower F A c ≠ 0 := by
  intro hz
  have h := congrArg (pderiv (lowerEdges c i)) hz
  rw [pderiv_lower_edge, map_zero] at h
  exact atBase_ne_zero hA _ h

/-- The first and third lower slopes remain nonzero at the second lower pole. -/
theorem ev_lower_zero_two_ne_zero [CharZero K] (F : MvPolynomial (Fin 4) K)
    {A : Fin 3 → MvPolynomial (Fin 4) K} (hA : A 2 ≠ 0) :
    ev F A 1 (lower F A 0) ≠ 0 ∧ ev F A 1 (lower F A 2) ≠ 0 := by
  have h0 : ev F A 1 (lower F A 0) = toRat (lower F A 0) :=
    substitute_eq_toRat (pderiv_lower_omitted F A (by decide) (by decide))
  have h2 : ev F A 1 (lower F A 2) = toRat (lower F A 2) :=
    substitute_eq_toRat (pderiv_lower_omitted F A (by decide) (by decide))
  rw [h0, h2]
  exact ⟨toRat_ne_zero_iff.mpr (lower_ne_zero F hA 0),
    toRat_ne_zero_iff.mpr (lower_ne_zero F hA 2)⟩

/-- The fourth lower slope stays nonzero because `x₂₃` is still a fresh variable. -/
theorem ev_lower_three_ne_zero [CharZero K] (F : MvPolynomial (Fin 4) K)
    {A : Fin 3 → MvPolynomial (Fin 4) K} (hA : A 0 ≠ 0) :
    ev F A 1 (lower F A 3) ≠ 0 := by
  apply substitute_ne_zero_of_derivative (u := 8) (by decide)
    (pderivFrac_pole_omitted F A (by decide) (by decide) (by decide))
    (pderiv_lower_edge F A 3 0)
    (pderiv_atBase_omitted _ (by decide)) (atBase_ne_zero hA _)

/-- The substituted fourth upper base is algebraically independent. -/
theorem rightBase_injective [CharZero K] (F : MvPolynomial (Fin 4) K)
    {A : Fin 3 → MvPolynomial (Fin 4) K} (hA0 : A 0 ≠ 0) (hA2 : A 2 ≠ 0) :
    Function.Injective (aeval (rightBase F A) : MvPolynomial (Fin 4) K →ₐ[K] RatF (Fin 11) K) := by
  have hp : pderivFrac 5 (pole F A 1) ≠ 0 := by
    rw [show (5 : Fin 11) = lowerEdges 1 0 from rfl, pderivFrac_pole_first F hA2]
    exact div_ne_zero (neg_ne_zero.mpr (toRat_ne_zero_iff.mpr (atBase_ne_zero hA0 _)))
      (toRat_ne_zero_iff.mpr (atBase_ne_zero hA2 _))
  apply aeval_injective_of_derivative_rank
  intro v hv
  have h5 := hv 5
  simp [rightBase, Fin.sum_univ_four, pderivFrac_X] at h5
  have h2 : v 2 = 0 := h5.resolve_right hp
  have h4 := hv 4
  have h7 := hv 7
  have h10 := hv 10
  simp [rightBase, Fin.sum_univ_four, pderivFrac_X, h2] at h4 h7 h10
  intro i
  fin_cases i
  · exact h4
  · exact h7
  · exact h2
  · exact h10

private theorem ev_upper_zero [CharZero K] (F1 F0 F : MvPolynomial (Fin 4) K)
    {A : Fin 3 → MvPolynomial (Fin 4) K} (B G : Fin 3 → MvPolynomial (Fin 4) K)
    (hA : A 2 ≠ 0) :
    ev F1 A 1 (upper F G (lower F1 A) (lower F0 B) 0) =
      -ev F1 A 1 (lower F0 B 1) * ev F1 A 1 (lower F1 A 0) *
        ev F1 A 1 (lower F1 A 2) * toRat (atBase 4 (G 1)) := by
  simp only [upper, cleared, Function.comp_apply, upperLower, upperCube,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, map_sub, map_mul, ev_lower F1 hA 1, ev_atBase_four]
  ring

private theorem ev_upper_three [CharZero K] (F1 F0 F : MvPolynomial (Fin 4) K)
    {A : Fin 3 → MvPolynomial (Fin 4) K} (B G : Fin 3 → MvPolynomial (Fin 4) K)
    (hA : A 2 ≠ 0) :
    ev F1 A 1 (upper F G (lower F1 A) (lower F0 B) 3) =
      -ev F1 A 1 (lower F0 B 1) * ev F1 A 1 (lower F1 A 2) *
        ev F1 A 1 (lower F1 A 3) * aeval (rightBase F1 A) (G 0) := by
  simp only [upper, cleared, Function.comp_apply, upperLower, upperCube,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, map_sub, map_mul, ev_lower F1 hA 1, ev_atBase_seven]
  ring

private theorem cancel_cross {F : Type*} [Field F] {u v a b c d : F}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : u * a * (v * d) = v * c * (u * b)) : a * d = c * b := by
  apply mul_left_cancel₀ (mul_ne_zero hu hv)
  linear_combination h

/-- The common output root transfers from the first upper base to the substituted fourth base. -/
theorem root_transfer [CharZero K] [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {F1 F0 : MvPolynomial (Fin 4) K}
    {A B : Fin 3 → MvPolynomial (Fin 4) K} (hform : P = OneSlotAdditiveForm.rule F1 F0 A B)
    (hpar : ∀ i j, A i * B j = A j * B i) (hA : ∀ i, A i ≠ 0) :
    OneSlotRational.atCube 4 (-toRat (B 1) / toRat (A 1)) =
      ratEval (rightBase F1 A) (rightBase_injective F1 (hA 0) (hA 2))
        (-toRat (B 0) / toRat (A 0)) := by
  have hb := ev_lower_const_ne_zero hirr hMA hvars hform hpar (hA 2) 1
  obtain ⟨hd0, hd2⟩ := ev_lower_zero_two_ne_zero F1 (hA 2)
  have hd3 := ev_lower_three_ne_zero F1 (hA 0)
  have h := congrArg (ev F1 A 1) (upper_cross hMA hGA hform 0 3)
  simp only [map_mul, ev_upper_zero F1 F0 _ B _ (hA 2),
    ev_upper_three F1 F0 _ B _ (hA 2)] at h
  have hc := cancel_cross (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hd0) hd2)
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hd2) hd3) h
  have hn1 := toRat_ne_zero_iff.mpr (atBase_ne_zero (hA 1) 4)
  have hn0 : aeval (rightBase F1 A) (A 0) ≠ 0 := by
    intro hz
    exact hA 0 (rightBase_injective F1 (hA 0) (hA 2) (by simpa using hz))
  simp only [OneSlotRational.atCube, map_div₀, map_neg, RationalSupport.ratRename_toRat,
    ratEval_toRat]
  apply (div_eq_div_iff hn1 hn0).mpr
  change -toRat (atBase 4 (B 1)) * aeval (rightBase F1 A) (A 0) =
    -aeval (rightBase F1 A) (B 0) * toRat (atBase 4 (A 1))
  linear_combination hc

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPoleTransfer
