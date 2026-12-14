/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPairDiscriminants
public import Mathlib.Algebra.Squarefree.Basic

/-!
# Proportional scalar quadratic factors

The univariate UFD step in reviewed dossier §10.5(c): a square product
with a nonsquare binary quadratic forces proportionality. We work with
explicit coefficients and retain the degree-two bound.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotQuadraticProportional

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairDiscriminants

noncomputable section

variable {K : Type*} [Field K]

/-- Nonzero scalar proportionality of the three binary-quadratic coefficients. -/
def Proportional (q r : Quad K) : Prop := ∃ a : K, a ≠ 0 ∧ q = fun i ↦ a * r i

theorem proportional_refl (q : Quad K) : Proportional q q := ⟨1, one_ne_zero, by simp⟩

theorem proportional_trans {q r s : Quad K} (hqr : Proportional q r) (hrs : Proportional r s) :
    Proportional q s := by
  obtain ⟨a, ha, hq⟩ := hqr
  obtain ⟨b, hb, hr⟩ := hrs
  exact ⟨a * b, mul_ne_zero ha hb, by rw [hq, hr]; funext i; simp only [mul_assoc]⟩

theorem proportional_symm {q r : Quad K} (h : Proportional q r) : Proportional r q := by
  obtain ⟨a, ha, hq⟩ := h
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [hq]
  funext i
  simp [ha]

/-- The affine polynomial retains all three coefficients, including infinity multiplicity. -/
theorem poly_injective : Injective (poly (K := K)) := by
  intro q r h
  funext i
  fin_cases i
  · have hc := congrArg (fun P : MvPolynomial (Fin 1) K ↦ P.coeff (Finsupp.single 0 2)) h
    simpa [poly, form, coeff_X_pow, coeff_X, eq_comm] using hc
  · have hc := congrArg (fun P : MvPolynomial (Fin 1) K ↦ P.coeff (Finsupp.single 0 1)) h
    simpa [poly, form, coeff_X_pow, coeff_X, eq_comm] using hc
  · have hc := congrArg (fun P : MvPolynomial (Fin 1) K ↦ P.coeff 0) h
    simpa [poly, form, coeff_X_pow, coeff_X, eq_comm] using hc

theorem poly_scale (a : K) (q : Quad K) : poly (fun i ↦ a * q i) = C a * poly q := by
  simp only [poly, form, MvPolynomial.algebraMap_eq, map_mul]
  ring

theorem proportional_of_poly {q r : Quad K} {a : K} (ha : a ≠ 0) (h : poly q = C a * poly r) :
    Proportional q r := ⟨a, ha, poly_injective (h.trans (poly_scale a r).symm)⟩

theorem poly_of_proportional {q r : Quad K} (h : Proportional q r) :
    ∃ a : K, a ≠ 0 ∧ poly q = C a * poly r := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, poly_scale a r⟩

/-- Discriminant status is invariant under nonzero scalar proportionality. -/
theorem discr_zero_iff {q r : Quad K} (h : Proportional q r) : discr q = 0 ↔ discr r = 0 := by
  obtain ⟨a, ha, rfl⟩ := h
  have he : discr (fun i ↦ a * r i) = a ^ 2 * discr r := by simp only [discr]; ring
  rw [he]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ ha))

/-- Quadratic discriminant as a differential polynomial identity in one variable. -/
theorem poly_discr_identity (q : Quad K) :
    pderiv (0 : Fin 1) (poly q) ^ 2 -
      2 * poly q * pderiv 0 (pderiv 0 (poly q)) = C (discr q) := by
  simp [poly, form, discr, pow_two, pderiv_mul, pderiv_C]
  simp only [map_ofNat]
  ring

/-- Nonzero discriminant makes the affine quadratic squarefree, including the linear chart case. -/
theorem poly_squarefree {q : Quad K} (hq : poly q ≠ 0) (hd : discr q ≠ 0) : Squarefree (poly q) := by
  apply (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hq).mpr
  intro p hp hpp
  have hpq : p ∣ poly q := (dvd_mul_right p p).trans hpp
  have hpder : p ∣ pderiv (0 : Fin 1) (poly q) := by
    obtain ⟨R, he⟩ := hpp
    refine ⟨2 * pderiv 0 p * R + p * pderiv 0 R, ?_⟩
    rw [he]
    simp only [pow_two, pderiv_mul]
    ring
  have hdvd : p ∣ C (discr q) := by
    rw [← poly_discr_identity q]
    exact dvd_sub (dvd_pow hpder (by decide : 2 ≠ 0))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpq 2) _)
  exact hp.not_isUnit (isUnit_of_dvd_unit hdvd ((isUnit_iff_ne_zero.mpr hd).map C))

/-- A nonzero-discriminant affine quadratic has positive degree. -/
theorem poly_degree_pos {q : Quad K} (hd : discr q ≠ 0) : 1 ≤ (poly q).degreeOf 0 := by
  by_contra h
  have hdeg : (poly q).degreeOf 0 = 0 := by omega
  have hv : (0 : Fin 1) ∉ (poly q).vars := by
    simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hdeg
  have hp := pderiv_eq_zero_of_notMem_vars hv
  have he := poly_discr_identity q
  rw [hp, map_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at he
  exact C_ne_zero.mpr hd he.symm

/-- Every affine chart of a scalar binary quadratic has degree at most two. -/
theorem poly_degree_le (q : Quad K) : (poly q).degreeOf 0 ≤ 2 := by
  unfold poly form
  change (C (q 0) * X 0 ^ 2 + C (q 1) * X 0 + C (q 2) : MvPolynomial (Fin 1) K).degreeOf 0 ≤ 2
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · apply (degreeOf_add_le _ _ _).trans
    apply max_le
    · exact (degreeOf_C_mul_le _ _ _).trans (by simp)
    · exact (degreeOf_C_mul_le _ _ _).trans (by simp)
  · simp

/-- A square product with a nonsquare quadratic forces nonzero scalar proportionality. -/
theorem proportional_of_square_product {q r : Quad K} (hq : poly q ≠ 0) (hr : poly r ≠ 0)
    (hd : discr q ≠ 0) (hs : IsSquare (poly q * poly r)) : Proportional r q := by
  obtain ⟨S, hS⟩ := hs
  have hdiv : poly q ∣ S ^ 2 := by rw [pow_two, ← hS]; exact dvd_mul_right _ _
  have hqS := (poly_squarefree hq hd).dvd_pow_iff_dvd (by decide : 2 ≠ 0) |>.mp hdiv
  obtain ⟨T, hT⟩ := hqS
  have he : poly r = poly q * T ^ 2 := by
    apply mul_left_cancel₀ hq
    rw [hS, hT]
    ring
  have hT0 : T ≠ 0 := by intro hz; exact hr (by simp [he, hz])
  have hdeg : (poly r).degreeOf 0 = (poly q).degreeOf 0 + 2 * T.degreeOf 0 := by
    rw [he, MvPolynomial.degreeOf_mul_eq hq (pow_ne_zero _ hT0), MvPolynomial.degreeOf_pow_eq _ _ _ hT0]
  have hdegT : T.degreeOf 0 = 0 := by
    have := poly_degree_le r
    have := poly_degree_pos hd
    omega
  have hvT : T.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    exact mem_vars_iff_degreeOf_ne_zero.mp hi hdegT
  have hTC : T = C (T.coeff 0) := MvPolynomial.vars_eq_empty_iff_eq_C.mp hvT
  have htC : T.coeff 0 ≠ 0 := by intro hz; exact hT0 (by rw [hTC, hz, C_0])
  apply proportional_of_poly (pow_ne_zero 2 htC)
  conv_lhs => rw [he, hTC]
  rw [map_pow]
  ring

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotQuadraticProportional
