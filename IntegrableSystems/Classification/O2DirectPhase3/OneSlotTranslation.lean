/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotReciprocal

/-!
# Common translation in the one-slot endgame

Polynomial transport of the affine reciprocal `e*t+f` to the normalized
coefficient ratios. This is the final coordinate change in dossier §10.8.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotTranslation

open Function Finset MvPolynomial O2Direct RationalSupport OneSlotCocycle OneSlotRational
open OneSlotReciprocal OneSlotNormalized

noncomputable section

variable {K : Type*} [Field K] {σ τ : Type*}

/-- Translate every polynomial coordinate by the same field element. -/
def shift (t : K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun i ↦ X i + C t)

@[simp] theorem shift_C (t c : K) : shift (σ := σ) t (C c) = C c := by simp [shift]

@[simp] theorem shift_X (t : K) (i : σ) : shift t (X i) = X i + C t := by simp [shift]

/-- Common translation commutes with coordinate renaming. -/
theorem shift_rename (t : K) (f : σ → τ) (P : MvPolynomial σ K) :
    shift t (rename f P) = rename f (shift t P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, rename_X, shift_X, ih, map_add, rename_C]

/-- A common affine Möbius pullback is exactly the common polynomial translation. -/
theorem cubePull_translation {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (t : K) :
    cubePull P (fun _ ↦ (1, t, 0, 1)) = shift t P := by
  conv_rhs => rw [← Multiaffine.polynomial_recover P hMA]
  simp [shift, cubePull, Multiaffine.polynomial, Multiaffine.recover, map_sum, map_prod]

/-- Translating the five-coefficient form preserves it and absorbs the four constant
slot shifts into its base term. -/
theorem shift_rule (t : K) (A B G4 G5 G6 : MvPolynomial (Fin 4) K) :
    shift t (OneSlotPolynomial.rule A B G4 G5 G6) =
      OneSlotPolynomial.rule (shift t A)
        (shift t B + C t * (shift t A + shift t G4 + shift t G5 + shift t G6))
        (shift t G4) (shift t G5) (shift t G6) := by
  simp only [OneSlotPolynomial.rule, map_add, map_mul, shift_rename, shift_X, rename_C]
  ring

/-- An affine polynomial in one selected variable. -/
def lin (e f : K) (i : σ) : MvPolynomial σ K := C e * X i + C f

/-- Evaluation of the one-variable rational coordinate. -/
theorem single_X (i : σ) : single i (toRat (X (0 : Fin 1) : MvPolynomial (Fin 1) K)) =
    toRat (X i) := by
  rw [single, ratRename_toRat, rename_X]
  rfl

/-- The affine reciprocal identity holds in every selected coordinate. -/
theorem single_inv_eq_lin {a : RatF (Fin 1) K} {e f : K}
    (h : a⁻¹ = algebraMap K (RatF (Fin 1) K) e * toRat (X 0) +
      algebraMap K (RatF (Fin 1) K) f) (i : σ) :
    (single i a)⁻¹ = toRat (lin e f i) := by
  classical
  have hi := congrArg (single i) h
  simp only [map_inv₀, map_add, map_mul, AlgHom.commutes, single_X] at hi
  rw [lin, toRat_add, toRat_mul]
  exact hi

/-- Clearing a separated ratio with affine reciprocal gives its polynomial coefficient identity. -/
theorem lin_coefficient_relation {A G : MvPolynomial (Fin 4) K} (hA : A ≠ 0)
    {a : RatF (Fin 1) K} (ha : a ≠ 0) {k e f : K} (j : Fin 4)
    (hG : ratio A G = algebraMap K (RatF (Fin 4) K) k * single (0 : Fin 4) a / single j a)
    (hrec : a⁻¹ = algebraMap K (RatF (Fin 1) K) e * toRat (X 0) +
      algebraMap K (RatF (Fin 1) K) f) :
    lin e f 0 * G = C (-k) * lin e f j * A := by
  have ha0 := single_ne_zero (0 : Fin 4) ha
  have haj := single_ne_zero j ha
  have h0 := single_inv_eq_lin (σ := Fin 4) hrec 0
  have hj := single_inv_eq_lin (σ := Fin 4) hrec j
  have hL0 : toRat (lin e f (0 : Fin 4)) ≠ 0 := h0 ▸ inv_ne_zero ha0
  have hn := toRat_ne_zero_iff.mpr hA
  have hr : ratio A G = algebraMap K (RatF (Fin 4) K) k *
      toRat (lin e f j) / toRat (lin e f 0) := by
    rw [hG, ← hj, ← h0]
    field_simp
  unfold ratio at hr
  field_simp at hr
  apply toRat_injective
  simp only [toRat_mul]
  change toRat (lin e f 0) * toRat G =
    algebraMap K (RatF (Fin 4) K) (-k) * toRat (lin e f j) * toRat A
  rw [map_neg]
  linear_combination -hr

/-- Translating by `-f/e` removes the constant term from a nonconstant affine polynomial. -/
theorem shift_lin {e : K} (he : e ≠ 0) (f : K) (i : σ) :
    shift (-f / e) (lin e f i) = C e * X i := by
  have h : e * (-f / e) + f = 0 := by field_simp; ring
  simp only [lin, map_add, map_mul, shift_C, shift_X]
  rw [mul_add, add_assoc, ← map_mul, ← map_add, h, map_zero, add_zero]

/-- Translation turns the affine-denominator coefficient identity into its normalized form. -/
theorem shift_coefficient_relation {A G : MvPolynomial (Fin 4) K} {e f k : K}
    (he : e ≠ 0) (j : Fin 4) (h : lin e f 0 * G = C (-k) * lin e f j * A) :
    X 0 * shift (-f / e) G = C (-k) * X j * shift (-f / e) A := by
  have ht := congrArg (shift (-f / e)) h
  simp only [map_mul, shift_C, shift_lin he] at ht
  have heC : (C e : MvPolynomial (Fin 4) K) ≠ 0 := by simpa
  apply mul_left_cancel₀ heC
  linear_combination ht


/-- A nonconstant affine reciprocal gives the common translation to the normalized form. -/
theorem exists_translation_of_affine_reciprocal [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K} (hform : P = OneSlotPolynomial.rule A B G4 G5 G6)
    {a : RatF (Fin 1) K} {k4 k5 k6 e f : K}
    (ha : a ≠ 0) (hk4 : k4 ≠ 0) (hk5 : k5 ≠ 0) (hk6 : k6 ≠ 0) (he : e ≠ 0)
    (h4 : ratio A G4 = algebraMap K (RatF (Fin 4) K) k4 * single (0 : Fin 4) a / single (3 : Fin 4) a)
    (h5 : ratio A G5 = algebraMap K (RatF (Fin 4) K) k5 * single (0 : Fin 4) a / single (2 : Fin 4) a)
    (h6 : ratio A G6 = algebraMap K (RatF (Fin 4) K) k6 * single (0 : Fin 4) a / single (1 : Fin 4) a)
    (hrec : a⁻¹ = algebraMap K (RatF (Fin 1) K) e * toRat (X 0) +
      algebraMap K (RatF (Fin 1) K) f) :
    ∃ t : K, (cubePull P (fun _ ↦ (1, t, 0, 1))).totalDegree ≤ 2 := by
  have hA := OneSlotPolynomial.slope_ne_zero_of_fullSupport hMA hvars hform
  have h4' := shift_coefficient_relation he 3 (lin_coefficient_relation hA ha 3 h4 hrec)
  have h5' := shift_coefficient_relation he 2 (lin_coefficient_relation hA ha 2 h5 hrec)
  have h6' := shift_coefficient_relation he 1 (lin_coefficient_relation hA ha 1 h6 hrec)
  let t := -f / e
  let Q := cubePull P (fun _ ↦ (1, t, 0, 1))
  have hg : gdet ((1, t, 0, 1) : K × K × K × K) ≠ 0 := by simp [gdet]
  have hQMA : PolyMA Q := polyMA_cubePull P _
  have hQvars : Q.vars = univ := vars_cubePull_const hirr hMA hvars hg
  have hQGA : GenericAgree (evalP Q) := genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hg
  have hQform : Q = OneSlotPolynomial.rule (shift t A)
      (shift t B + C t * (shift t A + shift t G4 + shift t G5 + shift t G6))
      (shift t G4) (shift t G5) (shift t G6) := by
    dsimp only [Q]
    rw [cubePull_translation hMA, hform, shift_rule]
  exact ⟨t, OneSlotPolynomial.totalDegree_le_two_of_normalizedRatios hQMA hQvars hQGA hQform
    hk4 hk5 hk6 h4' h5' h6'⟩

/-- In an affine frame with no E2 escape, a common translation reaches total degree at most two.
This proves the endgame in the current frame; transport of the no-E2 condition from an arbitrary
preceding Möbius frame is a separate issue. -/
theorem exists_translation_low_degree [Infinite K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) (hNE2 : ¬ EscapeE2 P)
    (hAff : Affine4567 P) :
    ∃ t : K, (cubePull P (fun _ ↦ (1, t, 0, 1))).totalDegree ≤ 2 := by
  obtain ⟨A, B, G4, G5, G6, hform⟩ := OneSlotPolynomial.exists_rule_of_affine4567 hMA hAff
  obtain ⟨a, k4, k5, k6, e, f, ha, hk4, hk5, hk6, he, h4, h5, h6, hrec⟩ :=
    exists_nonconstant_affine_reciprocal hMA hvars hGA hNE2 hform
  exact exists_translation_of_affine_reciprocal hirr hMA hvars hGA hform
    ha hk4 hk5 hk6 he h4 h5 h6 hrec

/-- The current-frame affine endgame reaches the direct classification. -/
theorem irrClass_of_affine4567_noEscape [Infinite K] [CharZero K] (h2 : (2 : K) ≠ 0)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P)) (hNE2 : ¬ EscapeE2 P)
    (hAff : Affine4567 P) : O2Thm5Statement.IrrClass P := by
  obtain ⟨t, ht⟩ := exists_translation_low_degree hirr hMA hvars hGA hNE2 hAff
  exact O2DirectPhase2.irrClass_of_mobius_totalDegree_le_two h2 hirr hMA hvars hGA
    (by simp [gdet]) ht

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotTranslation
