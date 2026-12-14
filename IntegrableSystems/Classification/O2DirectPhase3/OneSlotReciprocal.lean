/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotSeparation

/-!
# The affine reciprocal in the one-slot endgame

The common rational coefficient factor comes from the first-order separation
module. Mixed top derivatives force its reciprocal to have zero second
derivative; characteristic zero then makes that reciprocal affine.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotReciprocal

open Function Finset MvPolynomial O2Direct RationalSupport OneSlotCocycle OneSlotRational
open OneSlotSeparation OneSlotNormalized

noncomputable section

variable {K : Type*} [Field K]

/-- A one-variable factor evaluates at the corresponding initial base coordinate. -/
theorem atCube_single (c : Fin 8) (i : Fin 4) (a : RatF (Fin 1) K) :
    atCube c (single i a) = single (baseOnCube c i) a :=
  ratRename_single (baseEmb c) i a

/-- The first top derivative telescopes to the reciprocal factor at `x34`. -/
theorem top_derivative_five_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0)
    {a : RatF (Fin 1) K} (ha : a ≠ 0) {k4 : K}
    (h4 : ratio A G4 = algebraMap K (RatF (Fin 4) K) k4 * single (0 : Fin 4) a / single (3 : Fin 4) a) :
    pderivFrac 5 (solCoord P 15) = algebraMap K (RatF (Fin 11) K) (k4 ^ 2) *
      single (0 : Fin 11) a * single (10 : Fin 11) a⁻¹ := by
  have h := top_derivative_five hMA hGA hform hA
  rw [h4] at h
  simp only [map_div₀, map_mul, AlgHom.commutes, atCube_single] at h
  change pderivFrac 5 (solCoord P 15) =
    (algebraMap K (RatF (Fin 11) K) k4 * single (3 : Fin 11) a / single (10 : Fin 11) a) *
    (algebraMap K (RatF (Fin 11) K) k4 * single (0 : Fin 11) a / single (3 : Fin 11) a) at h
  have h3 := single_ne_zero (3 : Fin 11) ha
  have h10 := single_ne_zero (10 : Fin 11) ha
  rw [h]
  simp only [map_pow, map_inv₀]
  field_simp

/-- The complementary top derivative telescopes to the reciprocal factor at `x12`. -/
theorem top_derivative_ten_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0)
    {a : RatF (Fin 1) K} (ha : a ≠ 0) {k6 : K}
    (h6 : ratio A G6 = algebraMap K (RatF (Fin 4) K) k6 * single (0 : Fin 4) a / single (1 : Fin 4) a) :
    pderivFrac 10 (solCoord P 15) = algebraMap K (RatF (Fin 11) K) (k6 ^ 2) *
      single (0 : Fin 11) a * single (5 : Fin 11) a⁻¹ := by
  have h := top_derivative_ten hMA hGA hform hA
  rw [h6] at h
  simp only [map_div₀, map_mul, AlgHom.commutes, atCube_single] at h
  change pderivFrac 10 (solCoord P 15) =
    (algebraMap K (RatF (Fin 11) K) k6 * single (1 : Fin 11) a / single (5 : Fin 11) a) *
    (algebraMap K (RatF (Fin 11) K) k6 * single (0 : Fin 11) a / single (1 : Fin 11) a) at h
  have h1 := single_ne_zero (1 : Fin 11) ha
  have h5 := single_ne_zero (5 : Fin 11) ha
  rw [h]
  simp only [map_pow, map_inv₀]
  field_simp


/-- Commuting the two mixed top derivatives isolates the derivative of the reciprocal factor. -/
theorem inverse_first_derivative_balance [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0)
    {a : RatF (Fin 1) K} (ha : a ≠ 0) {k4 k6 : K}
    (h4 : ratio A G4 = algebraMap K (RatF (Fin 4) K) k4 * single (0 : Fin 4) a / single (3 : Fin 4) a)
    (h6 : ratio A G6 = algebraMap K (RatF (Fin 4) K) k6 * single (0 : Fin 4) a / single (1 : Fin 4) a) :
    algebraMap K (RatF (Fin 11) K) (k4 ^ 2) * single (10 : Fin 11) (pderivFrac 0 a⁻¹) =
      algebraMap K (RatF (Fin 11) K) (k6 ^ 2) * single (5 : Fin 11) (pderivFrac 0 a⁻¹) := by
  have h5 := congrArg (pderivFrac 10) (top_derivative_five_eq hMA hGA hform hA ha h4)
  have h10 := congrArg (pderivFrac 5) (top_derivative_ten_eq hMA hGA hform hA ha h6)
  rw [pderivFrac_comm 10 5] at h5
  have hh := h5.symm.trans h10
  have hd0 := pderivFrac_single_omitted (i := (0 : Fin 11)) (j := 10) (by decide) a
  have hd0' := pderivFrac_single_omitted (i := (0 : Fin 11)) (j := 5) (by decide) a
  simp only [pderivFrac_mul, pderivFrac_C, pderivFrac_single, hd0, hd0',
    zero_mul, mul_zero, zero_add, add_zero] at hh
  apply mul_left_cancel₀ (single_ne_zero (0 : Fin 11) ha)
  linear_combination hh

/-- The reciprocal common factor has zero second derivative, forced by generic cube agreement. -/
theorem inverse_second_derivative_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0)
    {a : RatF (Fin 1) K} (ha : a ≠ 0) {k4 k6 : K} (hk4 : k4 ≠ 0)
    (h4 : ratio A G4 = algebraMap K (RatF (Fin 4) K) k4 * single (0 : Fin 4) a / single (3 : Fin 4) a)
    (h6 : ratio A G6 = algebraMap K (RatF (Fin 4) K) k6 * single (0 : Fin 4) a / single (1 : Fin 4) a) :
    pderivFrac 0 (pderivFrac 0 a⁻¹) = 0 := by
  have h := congrArg (pderivFrac 10) (inverse_first_derivative_balance hMA hGA hform hA ha h4 h6)
  have h5 := pderivFrac_single_omitted (i := (5 : Fin 11)) (j := 10) (by decide) (pderivFrac 0 a⁻¹)
  simp only [pderivFrac_mul, pderivFrac_C, pderivFrac_single, h5,
    zero_mul, mul_zero, zero_add, add_zero] at h
  have hk : algebraMap K (RatF (Fin 11) K) (k4 ^ 2) ≠ 0 := by
    intro h0
    exact pow_ne_zero 2 hk4 ((algebraMap K (RatF (Fin 11) K)).injective (by simpa using h0))
  have hz := (mul_eq_zero.mp h).resolve_left hk
  exact single_injective (10 : Fin 11) (by simpa using hz)

/-- The separated coefficients of an actual agreeing affine rule have an affine reciprocal factor. -/
theorem exists_affine_reciprocal [Infinite K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K} (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) :
    ∃ a : RatF (Fin 1) K, ∃ k4 k5 k6 e f : K,
      a ≠ 0 ∧ k4 ≠ 0 ∧ k5 ≠ 0 ∧ k6 ≠ 0 ∧
      ratio A G4 = algebraMap K (RatF (Fin 4) K) k4 * single (0 : Fin 4) a / single (3 : Fin 4) a ∧
      ratio A G5 = algebraMap K (RatF (Fin 4) K) k5 * single (0 : Fin 4) a / single (2 : Fin 4) a ∧
      ratio A G6 = algebraMap K (RatF (Fin 4) K) k6 * single (0 : Fin 4) a / single (1 : Fin 4) a ∧
      a⁻¹ = algebraMap K (RatF (Fin 1) K) e * toRat (X 0) + algebraMap K (RatF (Fin 1) K) f := by
  obtain ⟨a, k4, k5, k6, ha, hk4, hk5, hk6, h4, h5, h6⟩ := exists_common_factor hMA hvars hGA hform
  have hA := OneSlotPolynomial.slope_ne_zero_of_fullSupport hMA hvars hform
  have h2 := inverse_second_derivative_eq_zero hMA hGA hform hA ha hk4 h4 h6
  obtain ⟨e, f, hef⟩ := exists_affine_of_second_derivative_eq_zero (0 : Fin 1)
    (by intro j hj; exact (hj (Subsingleton.elim _ _)).elim) h2
  exact ⟨a, k4, k5, k6, e, f, ha, hk4, hk5, hk6, h4, h5, h6, hef⟩


/-- A constant reciprocal makes the factor ratio at any two coordinates equal to one. -/
theorem single_div_single_of_inverse_const {a : RatF (Fin 1) K} (ha : a ≠ 0) {f : K}
    (hf : a⁻¹ = algebraMap K (RatF (Fin 1) K) f) (i j : Fin 4) :
    single i a / single j a = 1 := by
  have haC : a = algebraMap K (RatF (Fin 1) K) f⁻¹ := by
    have h := congrArg Inv.inv hf
    simpa only [inv_inv, ← map_inv₀] using h
  have hj := single_ne_zero j ha
  rw [haC] at hj ⊢
  simp only [AlgHom.commutes] at hj ⊢
  exact div_self hj

/-- A constant rational coefficient is the corresponding polynomial proportionality. -/
theorem coefficient_eq_of_constant_ratio {A G : MvPolynomial (Fin 4) K} (hA : A ≠ 0)
    {c : K} (h : ratio A G = algebraMap K (RatF (Fin 4) K) c) : G = C (-c) * A := by
  have hn := toRat_ne_zero_iff.mpr hA
  unfold ratio at h
  field_simp at h
  apply toRat_injective
  rw [toRat_mul]
  change toRat G = algebraMap K (RatF (Fin 4) K) (-c) * toRat A
  rw [map_neg]
  linear_combination -h

/-- The constant-reciprocal branch of the common-factor theorem has the E2 escape. -/
theorem escapeE2_of_inverse_const [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K} (hform : P = OneSlotPolynomial.rule A B G4 G5 G6)
    {a : RatF (Fin 1) K} (ha : a ≠ 0) {k4 k5 k6 f : K}
    (h4 : ratio A G4 = algebraMap K (RatF (Fin 4) K) k4 * single (0 : Fin 4) a / single (3 : Fin 4) a)
    (h5 : ratio A G5 = algebraMap K (RatF (Fin 4) K) k5 * single (0 : Fin 4) a / single (2 : Fin 4) a)
    (h6 : ratio A G6 = algebraMap K (RatF (Fin 4) K) k6 * single (0 : Fin 4) a / single (1 : Fin 4) a)
    (hf : a⁻¹ = algebraMap K (RatF (Fin 1) K) f) : EscapeE2 P := by
  have hA := OneSlotPolynomial.slope_ne_zero_of_fullSupport hMA hvars hform
  rw [mul_div_assoc, single_div_single_of_inverse_const ha hf, mul_one] at h4 h5 h6
  exact OneSlotPolynomial.escapeE2_of_constantRatios hMA hvars hGA hform
    (coefficient_eq_of_constant_ratio hA h4) (coefficient_eq_of_constant_ratio hA h5)
    (coefficient_eq_of_constant_ratio hA h6)

/-- Without an E2 escape the affine reciprocal has nonzero slope. -/
theorem exists_nonconstant_affine_reciprocal [Infinite K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hNE2 : ¬ EscapeE2 P)
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K} (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) :
    ∃ a : RatF (Fin 1) K, ∃ k4 k5 k6 e f : K,
      a ≠ 0 ∧ k4 ≠ 0 ∧ k5 ≠ 0 ∧ k6 ≠ 0 ∧ e ≠ 0 ∧
      ratio A G4 = algebraMap K (RatF (Fin 4) K) k4 * single (0 : Fin 4) a / single (3 : Fin 4) a ∧
      ratio A G5 = algebraMap K (RatF (Fin 4) K) k5 * single (0 : Fin 4) a / single (2 : Fin 4) a ∧
      ratio A G6 = algebraMap K (RatF (Fin 4) K) k6 * single (0 : Fin 4) a / single (1 : Fin 4) a ∧
      a⁻¹ = algebraMap K (RatF (Fin 1) K) e * toRat (X 0) + algebraMap K (RatF (Fin 1) K) f := by
  obtain ⟨a, k4, k5, k6, e, f, ha, hk4, hk5, hk6, h4, h5, h6, hef⟩ :=
    exists_affine_reciprocal hMA hvars hGA hform
  have he : e ≠ 0 := by
    intro he0
    have hf : a⁻¹ = algebraMap K (RatF (Fin 1) K) f := by simpa [he0] using hef
    exact hNE2 (escapeE2_of_inverse_const hMA hvars hGA hform ha h4 h5 h6 hf)
  exact ⟨a, k4, k5, k6, e, f, ha, hk4, hk5, hk6, he, h4, h5, h6, hef⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotReciprocal
