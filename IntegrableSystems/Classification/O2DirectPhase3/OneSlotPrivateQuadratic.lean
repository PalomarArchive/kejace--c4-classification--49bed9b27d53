/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPrivateRoots

/-!
# Uncancelled quadratic roots in a private coordinate

The finite-root portion of reviewed Lemma 10.3, with the denominator
condition stated explicitly. Common scalar roots must first be cancelled.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPrivateQuadratic

open Function Finset MvPolynomial O2Direct
open OneSlotQuadratics OneSlotPrivateRoots

noncomputable section

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- The quadratic pulled back along the affine output solve `y = -B/A`. -/
def numerator (q : Quad K) (A B : MvPolynomial σ K) : MvPolynomial σ K :=
  C (q 0) * B ^ 2 - C (q 1) * B * A + C (q 2) * A ^ 2

/-- The root fibre and its scalar remainder in a pulled-back quadratic. -/
theorem remainder_identity (q : Quad K) (A B : MvPolynomial σ K) (r : K) :
    numerator q A B = (B + C r * A) * (C (q 0) * (B - C r * A) - C (q 1) * A) +
      C (form q r) * A ^ 2 := by
  simp only [numerator, form, Algebra.algebraMap_self, RingHom.id_apply, map_add, map_mul, map_pow]
  ring

/-- A scalar zero gives a polynomial fibre divisor. -/
theorem fibre_dvd_of_root (q : Quad K) (A B : MvPolynomial σ K) {r : K} (hr : form q r = 0) :
    B + C r * A ∣ numerator q A B := by
  rw [remainder_identity q A B r, hr, C_0, zero_mul, add_zero]
  exact dvd_mul_right _ _

/-- The cleared numerator is the expected squared-denominator pullback. -/
theorem numerator_toRat (q : Quad K) {A B : MvPolynomial σ K} (hA : A ≠ 0) :
    toRat (numerator q A B) = toRat A ^ 2 * form q (-toRat B / toRat A) := by
  have hAr := toRat_ne_zero_iff.mpr hA
  have hC (a : K) : toRat (C a : MvPolynomial σ K) = algebraMap K (RatF σ K) a := rfl
  simp only [numerator, form, map_add, map_sub, map_mul, map_pow, hC]
  field_simp
  ring

/-- Nonzero quadratic evaluation gives a nonzero cleared numerator. -/
theorem numerator_ne_zero (q : Quad K) {A B : MvPolynomial σ K} (hA : A ≠ 0)
    (hq : form q (-toRat B / toRat A) ≠ 0) : numerator q A B ≠ 0 := by
  apply toRat_ne_zero_iff.mp
  rw [numerator_toRat q hA]
  exact mul_ne_zero (pow_ne_zero _ (toRat_ne_zero_iff.mpr hA)) hq

/-- Equal homogenizing powers cancel from a quadratic ratio. -/
theorem numerator_ratio (q q' : Quad K) {A B : MvPolynomial σ K} (hA : A ≠ 0) :
    toRat (numerator q A B) / toRat (numerator q' A B) =
      form q (-toRat B / toRat A) / form q' (-toRat B / toRat A) := by
  rw [numerator_toRat q hA, numerator_toRat q' hA]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (toRat_ne_zero_iff.mpr hA))

/-- An irreducible output pencil prevents a finite fibre prime from cancelling
against a quadratic whose value at that output point is nonzero. -/
theorem fibre_prime_not_dvd {P p : MvPolynomial σ K} (hirr : Irreducible P)
    {o : σ} (hdeg : P.degreeOf o ≤ 1) (hA : pderiv o P ≠ 0)
    {q : Quad K} {r : K} (hqr : form q r ≠ 0) (hp : Irreducible p)
    (hpf : p ∣ evalVarZero o P + C r * pderiv o P) :
    ¬ p ∣ numerator q (pderiv o P) (evalVarZero o P) := by
  intro hpn
  have hd : p ∣ C (form q r) * (pderiv o P) ^ 2 := by
    have h := dvd_sub hpn (dvd_mul_of_dvd_left hpf
      (C (q 0) * (evalVarZero o P - C r * pderiv o P) - C (q 1) * pderiv o P))
    rw [remainder_identity q (pderiv o P) (evalVarZero o P) r] at h
    simpa only [add_sub_cancel_left] using h
  have hpa : p ∣ pderiv o P := by
    rcases hp.prime.dvd_mul.mp hd with hc | ha
    · exact (hp.not_isUnit (isUnit_of_dvd_unit hc ((isUnit_iff_ne_zero.mpr hqr).map C))).elim
    · exact hp.prime.dvd_of_dvd_pow ha
  have hpb : p ∣ evalVarZero o P := by
    simpa only [add_sub_cancel_right] using dvd_sub hpf (dvd_mul_of_dvd_right hpa (C r))
  exact pencil_no_common_prime hirr hdeg hA hp hpa hpb

/-- Private-coordinate preimages of a supplied uncancelled finite quadratic zero
are constant projective points. The first alternative is the point at infinity. -/
theorem private_finite_zero [Fintype σ] [CharZero K] {P : MvPolynomial σ K}
    (hirr : Irreducible P) {o t : σ} (ho : P.degreeOf o ≤ 1) (hA : pderiv o P ≠ 0)
    (q q' : Quad K) {r : K} (hr : form q r = 0) (hr' : form q' r ≠ 0)
    (hF : form q (-toRat (evalVarZero o P) / toRat (pderiv o P)) ≠ 0)
    (hG : form q' (-toRat (evalVarZero o P) / toRat (pderiv o P)) ≠ 0)
    {H : RatF σ K} (hH : H ≠ 0) (hHt : pderivFrac t H = 0)
    (hs : OneSlotSeparatedProducts.Separated
      (form q (-toRat (evalVarZero o P) / toRat (pderiv o P)) /
       form q' (-toRat (evalVarZero o P) / toRat (pderiv o P)) * H))
    (hR : evalVarZero o P + C r * pderiv o P ≠ 0)
    (hd : (evalVarZero o P + C r * pderiv o P).degreeOf t ≤ 1) :
    pderiv t (evalVarZero o P + C r * pderiv o P) = 0 ∨
      ∃ e : K, aeval (Function.update X t (C e))
        (evalVarZero o P + C r * pderiv o P) = 0 := by
  apply projective_root_of_private_divisor (numerator_ne_zero q hA hF)
    (numerator_ne_zero q' hA hG) hR hH hHt
      (by simpa only [numerator_ratio q q' hA] using hs)
      (fibre_dvd_of_root q _ _ hr) _ hd
  exact fun p hp hpf ↦ fibre_prime_not_dvd hirr ho hA hr' hp hpf

/-- A quadratic vanishing at output infinity has the slope as a fibre divisor. -/
theorem slope_dvd_of_infinity {q : Quad K} (A B : MvPolynomial σ K) (hq : q 0 = 0) :
    A ∣ numerator q A B := by
  refine ⟨-C (q 1) * B + C (q 2) * A, ?_⟩
  simp only [numerator, hq, C_0, zero_mul, zero_sub]
  ring

/-- The output-infinity fibre cannot cancel against a quadratic nonzero there. -/
theorem slope_prime_not_dvd {P p : MvPolynomial σ K} (hirr : Irreducible P)
    {o : σ} (hdeg : P.degreeOf o ≤ 1) (hA : pderiv o P ≠ 0)
    {q : Quad K} (hq : q 0 ≠ 0) (hp : Irreducible p) (hpa : p ∣ pderiv o P) :
    ¬ p ∣ numerator q (pderiv o P) (evalVarZero o P) := by
  intro hpn
  have hd : p ∣ C (q 0) * (evalVarZero o P) ^ 2 := by
    have he : C (q 0) * (evalVarZero o P) ^ 2 =
        numerator q (pderiv o P) (evalVarZero o P) +
          (pderiv o P) * (C (q 1) * evalVarZero o P - C (q 2) * pderiv o P) := by
      simp only [numerator]; ring
    rw [he]
    exact dvd_add hpn (dvd_mul_of_dvd_left hpa _)
  have hpb : p ∣ evalVarZero o P := by
    rcases hp.prime.dvd_mul.mp hd with hc | hb
    · exact (hp.not_isUnit (isUnit_of_dvd_unit hc ((isUnit_iff_ne_zero.mpr hq).map C))).elim
    · exact hp.prime.dvd_of_dvd_pow hb
  exact pencil_no_common_prime hirr hdeg hA hp hpa hpb

/-- The infinity-zero case of the same private-coordinate root argument. -/
theorem private_infinity_zero [Fintype σ] [CharZero K] {P : MvPolynomial σ K}
    (hirr : Irreducible P) {o t : σ} (ho : P.degreeOf o ≤ 1) (hA : pderiv o P ≠ 0)
    (q q' : Quad K) (hq : q 0 = 0) (hq' : q' 0 ≠ 0)
    (hF : form q (-toRat (evalVarZero o P) / toRat (pderiv o P)) ≠ 0)
    (hG : form q' (-toRat (evalVarZero o P) / toRat (pderiv o P)) ≠ 0)
    {H : RatF σ K} (hH : H ≠ 0) (hHt : pderivFrac t H = 0)
    (hs : OneSlotSeparatedProducts.Separated
      (form q (-toRat (evalVarZero o P) / toRat (pderiv o P)) /
       form q' (-toRat (evalVarZero o P) / toRat (pderiv o P)) * H))
    (hd : (pderiv o P).degreeOf t ≤ 1) :
    pderiv t (pderiv o P) = 0 ∨
      ∃ e : K, aeval (Function.update X t (C e)) (pderiv o P) = 0 := by
  apply projective_root_of_private_divisor (numerator_ne_zero q hA hF)
    (numerator_ne_zero q' hA hG) hA hH hHt
      (by simpa only [numerator_ratio q q' hA] using hs)
      (slope_dvd_of_infinity _ _ hq) _ hd
  exact fun p hp hpa ↦ slope_prime_not_dvd hirr ho hA hq' hp hpa

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPrivateQuadratic
