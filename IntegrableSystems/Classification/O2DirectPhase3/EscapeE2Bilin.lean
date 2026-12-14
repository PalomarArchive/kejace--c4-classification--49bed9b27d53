/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.EscapeE2RREF

/-!
# O2 Direct-Proof Phase 3 — `EscapeE2Bilin`: Universal Bilinear Representation for All `EscapeE2` Orbits

Proves:
1. **`isRelPrime_of_wronsk2_ne_zero`**: any two multiaffine polynomials `f₀, f₁ ∈ MvPolynomial (Fin 2) L`
   with `wronsk2 0 f₀ f₁ ≠ 0` and `wronsk2 1 f₀ f₁ ≠ 0` are coprime (`IsRelPrime f₀ f₁`).
2. **`mobius_eq_of_slope_eq`**: over `[Field L] [CharZero L]`, any two pairs of multiaffine
   polynomials `(f₀, f₁)` and `(g₀, g₁)` in `MvPolynomial (Fin 2) L` with the same nonzero slope
   `W_0(f₀, f₁) / W_1(f₀, f₁) = W_0(g₀, g₁) / W_1(g₀, g₁)` satisfy
   `g₀ = C a * f₀ + C b * f₁` and `g₁ = C c * f₀ + C d * f₁` with `a * d - b * c ≠ 0`!
3. **`exists_bilinear_rep_of_opp_dvd`**: for ANY complementary 4+4 partition `(loMap, hiMap)` of
   `Fin 8` and any irreducible full-support multi-affine `P : MvPolynomial (Fin 8) K` satisfying
   both `hLo` (`P ∣ pderiv (loMap 2) P * rename loMap dΦ - pderiv (loMap 3) P * rename loMap nΦ`)
   and `hHi` (`P ∣ pderiv (hiMap 2) P * rename hiMap dΦ - pderiv (hiMap 3) P * rename hiMap nΦ`),
   there exist a SINGLE multiaffine pair `(N0, D0)` on `Fin 4` (with `W_{2,3}(N0, D0)` matching
   `nΦ / dΦ`) and polynomials `K0, aM, bM, cM, dM : MvPolynomial (Fin 4) K` on
   `midMap := ![loMap 0, loMap 1, hiMap 0, hiMap 1]` with `K0 ≠ 0`, `aM * dM - bM * cM ≠ 0`, and
   `rename midMap K0 * P = rename midMap aM * rename loMap N0 * rename hiMap N0 + ...`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

section Helpers

private lemma pderiv_eq_zero_of_degreeOf_zero {σ : Type*} [DecidableEq σ] {R : Type*} [CommSemiring R]
    {v : σ} {f : MvPolynomial σ R} (h : f.degreeOf v = 0) : pderiv v f = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hm ↦ by
    obtain ⟨m, hms, hmv⟩ := (mem_vars_iff_mem_support v).mp hm
    have hle := MvPolynomial.le_degreeOf_of_mem_support v hms
    have hpos : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
    omega

private lemma degreeOf_eq_zero_of_support {σ : Type*} [DecidableEq σ] {R : Type*} [CommSemiring R]
    {v : σ} {f : MvPolynomial σ R} (h : ∀ m ∈ f.support, m v = 0) : f.degreeOf v = 0 :=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm ↦ by rw [h m hm])

private lemma degreeOf_pderiv_le' {σ : Type*} [DecidableEq σ] {R : Type*} [CommSemiring R]
    (v : σ) (f : MvPolynomial σ R) (w : σ) : (pderiv v f).degreeOf w ≤ f.degreeOf w := by
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  have hcoeff : (pderiv v f).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hfc : f.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hcoeff (by rw [h0, zero_mul])
  have hle := MvPolynomial.le_degreeOf_of_mem_support w (mem_support_iff.mpr hfc)
  have hmw : m w ≤ (m + Finsupp.single v 1 : σ →₀ ℕ) w := by simp
  omega

private lemma exists_rat_rep' {σ : Type*} [DecidableEq σ] {F : Type*} [Field F] (x : RatF σ F) :
    ∃ n d : MvPolynomial σ F, d ≠ 0 ∧ x = toRat n / toRat d := by
  obtain ⟨⟨n, d, hd⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial σ F)) x
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  refine ⟨n, d, hd0, (eq_div_iff (toRat_ne_zero_iff.mpr hd0)).mpr ?_⟩
  rw [mul_comm]; exact IsLocalization.mk'_spec' (RatF σ F) n ⟨d, hd⟩

private lemma isUnit_C_mv {σ : Type*} {F : Type*} [Field F] {c : F} (hc : c ≠ 0) :
    IsUnit (C c : MvPolynomial σ F) :=
  isUnit_iff_exists_inv.mpr ⟨C c⁻¹, by rw [← C_mul, mul_inv_cancel₀ hc, map_one]⟩

end Helpers

section TwoVarMobius

variable {L : Type*} [Field L]

private lemma wronsk2_mul_common (j : Fin 2) (u f g : MvPolynomial (Fin 2) L) :
    wronsk2 j (u * f) (u * g) = u ^ 2 * wronsk2 j f g := by
  unfold wronsk2
  rw [Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul]; ring

/-- Any two multiaffine polynomials `f0, f1 ∈ MvPolynomial (Fin 2) L` whose both Wronskians
`wronsk2 0 f0 f1` and `wronsk2 1 f0 f1` are nonzero are coprime (`IsRelPrime f0 f1`). -/
theorem isRelPrime_of_wronsk2_ne_zero {f0 f1 : MvPolynomial (Fin 2) L}
    (hf0 : f0.degreeOf 0 ≤ 1 ∧ f0.degreeOf 1 ≤ 1)
    (hf1 : f1.degreeOf 0 ≤ 1 ∧ f1.degreeOf 1 ≤ 1)
    (hw0 : wronsk2 0 f0 f1 ≠ 0) (hw1 : wronsk2 1 f0 f1 ≠ 0) :
    IsRelPrime f0 f1 := by
  have hf0_ne : f0 ≠ 0 := fun h0 ↦ hw0 (by rw [h0]; unfold wronsk2; simp)
  have hf1_ne : f1 ≠ 0 := fun h0 ↦ hw0 (by rw [h0]; unfold wronsk2; simp)
  intro r ⟨a, ha⟩ ⟨b, hb⟩
  have hr_ne : r ≠ 0 := fun h0 ↦ hf0_ne (by rw [ha, h0, zero_mul])
  have ha_ne : a ≠ 0 := fun h0 ↦ hf0_ne (by rw [ha, h0, mul_zero])
  have hb_ne : b ≠ 0 := fun h0 ↦ hf1_ne (by rw [hb, h0, mul_zero])
  have hr0 : r.degreeOf 0 = 0 := by
    by_contra hne
    have hr0_ge : 1 ≤ r.degreeOf 0 := Nat.pos_of_ne_zero hne
    have ha0 : a.degreeOf 0 = 0 := by have h := hf0.1; rw [ha, degreeOf_mul_eq hr_ne ha_ne] at h; omega
    have hb0 : b.degreeOf 0 = 0 := by have h := hf1.1; rw [hb, degreeOf_mul_eq hr_ne hb_ne] at h; omega
    have hpa : pderiv 0 a = 0 := pderiv_eq_zero_of_degreeOf_zero ha0
    have hpb : pderiv 0 b = 0 := pderiv_eq_zero_of_degreeOf_zero hb0
    apply hw0; rw [ha, hb, wronsk2_mul_common]; unfold wronsk2; rw [hpa, hpb]; ring
  have hr1 : r.degreeOf 1 = 0 := by
    by_contra hne
    have hr1_ge : 1 ≤ r.degreeOf 1 := Nat.pos_of_ne_zero hne
    have ha1 : a.degreeOf 1 = 0 := by have h := hf0.2; rw [ha, degreeOf_mul_eq hr_ne ha_ne] at h; omega
    have hb1 : b.degreeOf 1 = 0 := by have h := hf1.2; rw [hb, degreeOf_mul_eq hr_ne hb_ne] at h; omega
    have hpa : pderiv 1 a = 0 := pderiv_eq_zero_of_degreeOf_zero ha1
    have hpb : pderiv 1 b = 0 := pderiv_eq_zero_of_degreeOf_zero hb1
    apply hw1; rw [ha, hb, wronsk2_mul_common]; unfold wronsk2; rw [hpa, hpb]; ring
  have hr_C : r = C (r.coeff 0) := by
    ext m; rw [coeff_C]; by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (Ne.symm hm)]; by_contra hnz
      have h0 : m 0 = 0 := Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support 0 (MvPolynomial.mem_support_iff.mpr hnz)).trans (le_of_eq hr0))
      have h1 : m 1 = 0 := Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hnz)).trans (le_of_eq hr1))
      apply hm; ext j; match j with | 0 => exact h0 | 1 => exact h1
  have hc_ne : r.coeff 0 ≠ 0 := fun h0 ↦ hr_ne (by rw [hr_C, h0, map_zero])
  rw [hr_C]; exact isUnit_C_mv hc_ne

private lemma exists_const_rat2 [CharZero L] {f : RatF (Fin 2) L}
    (hf0 : pderivFrac 0 f = 0) (hf1 : pderivFrac 1 f = 0) :
    ∃ c : L, f = algebraMap L (RatF (Fin 2) L) c := by
  obtain ⟨num, den, -, -, hnv, hdv, heq⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := ∅) (f := f) (fun t _ ↦ by
      match t with | 0 => exact hf0 | 1 => exact hf1)
  have hnum_c : num = C (num.coeff 0) := by
    ext m; rw [coeff_C]; by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (Ne.symm hm)]; by_contra hnz
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm
      exact Finset.notMem_empty v (hnv ((mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hnz, hv⟩))
  have hden_c : den = C (den.coeff 0) := by
    ext m; rw [coeff_C]; by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (Ne.symm hm)]; by_contra hnz
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm
      exact Finset.notMem_empty v (hdv ((mem_vars_iff_mem_support v).mpr ⟨m, mem_support_iff.mpr hnz, hv⟩))
  refine ⟨num.coeff 0 / den.coeff 0, ?_⟩
  rw [heq]; nth_rw 1 [hnum_c]; nth_rw 1 [hden_c]; rw [map_div₀]
  simp only [toRat, MvPolynomial.algebraMap_eq,
    IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L) (RatF (Fin 2) L)]

/-- **Same-Slope Multiaffine Basis Rigidity (`mobius_eq_of_slope_eq`)**:
Over `[CharZero L]`, if two multiaffine pairs `(f0, f1)` and `(g0, g1)` in `MvPolynomial (Fin 2) L`
have nonzero Wronskians and the same slope `W_0(f0, f1) * W_1(g0, g1) = W_1(f0, f1) * W_0(g0, g1)`,
then `g0 = C a * f0 + C b * f1` and `g1 = C c * f0 + C d * f1` for constants `a, b, c, d : L`
with `a * d - b * c ≠ 0`. -/
theorem mobius_eq_of_slope_eq [CharZero L]
    {f0 f1 g0 g1 : MvPolynomial (Fin 2) L}
    (hf0 : f0.degreeOf 0 ≤ 1 ∧ f0.degreeOf 1 ≤ 1)
    (hf1 : f1.degreeOf 0 ≤ 1 ∧ f1.degreeOf 1 ≤ 1)
    (hg0 : g0.degreeOf 0 ≤ 1 ∧ g0.degreeOf 1 ≤ 1)
    (hg1 : g1.degreeOf 0 ≤ 1 ∧ g1.degreeOf 1 ≤ 1)
    (hwf0 : wronsk2 0 f0 f1 ≠ 0) (hwf1 : wronsk2 1 f0 f1 ≠ 0)
    (hwg0 : wronsk2 0 g0 g1 ≠ 0) (hwg1 : wronsk2 1 g0 g1 ≠ 0)
    (hslope : wronsk2 0 f0 f1 * wronsk2 1 g0 g1 = wronsk2 1 f0 f1 * wronsk2 0 g0 g1) :
    ∃ a b c d : L, a * d - b * c ≠ 0 ∧
      g0 = C a * f0 + C b * f1 ∧ g1 = C c * f0 + C d * f1 := by
  have hf1_ne : f1 ≠ 0 := fun h0 ↦ hwf0 (by rw [h0]; unfold wronsk2; simp)
  have hg1_ne : g1 ≠ 0 := fun h0 ↦ hwg0 (by rw [h0]; unfold wronsk2; simp)
  -- Linear decomposition in `X 0`: `p = a * X 0 + b` with `pderiv 0 a = pderiv 0 b = 0`.
  have hlin0 : ∀ p : MvPolynomial (Fin 2) L, p.degreeOf 0 ≤ 1 →
      p = pderiv 0 p * X 0 + (p - pderiv 0 p * X 0) ∧
      pderiv 0 (pderiv 0 p) = 0 ∧ pderiv 0 (p - pderiv 0 p * X 0) = 0 := fun p hp ↦ by
    have hpp : pderiv 0 (pderiv 0 p) = 0 := by
      ext m; rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero]
      have hc0 : p.coeff (m + Finsupp.single 0 1 + Finsupp.single 0 1) = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_degreeOf_of_mem_support 0 (MvPolynomial.mem_support_iff.mpr hne)
        have hge : 2 ≤ (m + Finsupp.single 0 1 + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 := by simp
        omega
      rw [hc0]; simp
    refine ⟨by ring, hpp, ?_⟩
    rw [map_sub, Derivation.leibniz, pderiv_X, Pi.single_eq_same, hpp]; simp [smul_eq_mul]
  let a0 := pderiv 0 f0; let b0 := f0 - a0 * X 0
  let a1 := pderiv 0 f1; let b1 := f1 - a1 * X 0
  let c0 := pderiv 0 g0; let d0 := g0 - c0 * X 0
  let c1 := pderiv 0 g1; let d1 := g1 - c1 * X 0
  have ha0 := hlin0 f0 hf0.1; have ha1 := hlin0 f1 hf1.1
  have hc0 := hlin0 g0 hg0.1; have hc1 := hlin0 g1 hg1.1
  -- Define `P, Q, R, S` free of `X 0`: `P*f0 + Q*f1 = -W_0(f0,f1)*g1`, `R*f0 + S*f1 = -W_0(f0,f1)*g0`.
  let P : MvPolynomial (Fin 2) L := a1 * d1 - b1 * c1
  let Q : MvPolynomial (Fin 2) L := -(a0 * d1 - b0 * c1)
  let R : MvPolynomial (Fin 2) L := a1 * d0 - b1 * c0
  let S : MvPolynomial (Fin 2) L := -(a0 * d0 - b0 * c0)
  have hpd0_PQRS : pderiv 0 P = 0 ∧ pderiv 0 Q = 0 ∧ pderiv 0 R = 0 ∧ pderiv 0 S = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [P]; rw [map_sub, Derivation.leibniz, Derivation.leibniz, ha1.2.1, ha1.2.2, hc1.2.1, hc1.2.2]; simp
    · dsimp only [Q]; rw [map_neg, map_sub, Derivation.leibniz, Derivation.leibniz, ha0.2.1, ha0.2.2, hc1.2.1, hc1.2.2]; simp
    · dsimp only [R]; rw [map_sub, Derivation.leibniz, Derivation.leibniz, ha1.2.1, ha1.2.2, hc0.2.1, hc0.2.2]; simp
    · dsimp only [S]; rw [map_neg, map_sub, Derivation.leibniz, Derivation.leibniz, ha0.2.1, ha0.2.2, hc0.2.1, hc0.2.2]; simp
  have hW0_eq : wronsk2 0 f0 f1 = a0 * b1 - b0 * a1 := by
    unfold wronsk2
    calc pderiv 0 f0 * f1 - f0 * pderiv 0 f1 = a0 * (a1 * X 0 + b1) - (a0 * X 0 + b0) * a1 := by
          rw [← ha0.1, ← ha1.1]
      _ = a0 * b1 - b0 * a1 := by ring
  have hPQ_id : P * f0 + Q * f1 = -(wronsk2 0 f0 f1) * g1 := by
    rw [hW0_eq]; dsimp only [P, Q]
    calc (a1 * d1 - b1 * c1) * f0 + -(a0 * d1 - b0 * c1) * f1
        = (a1 * d1 - b1 * c1) * (a0 * X 0 + b0) + -(a0 * d1 - b0 * c1) * (a1 * X 0 + b1) := by
            rw [← ha0.1, ← ha1.1]
      _ = -(a0 * b1 - b0 * a1) * (c1 * X 0 + d1) := by ring
      _ = -(a0 * b1 - b0 * a1) * g1 := by rw [← hc1.1]
  have hRS_id : R * f0 + S * f1 = -(wronsk2 0 f0 f1) * g0 := by
    rw [hW0_eq]; dsimp only [R, S]
    calc (a1 * d0 - b1 * c0) * f0 + -(a0 * d0 - b0 * c0) * f1
        = (a1 * d0 - b1 * c0) * (a0 * X 0 + b0) + -(a0 * d0 - b0 * c0) * (a1 * X 0 + b1) := by
            rw [← ha0.1, ← ha1.1]
      _ = -(a0 * b1 - b0 * a1) * (c0 * X 0 + d0) := by ring
      _ = -(a0 * b1 - b0 * a1) * g0 := by rw [← hc0.1]
  -- Work in `RatF (Fin 2) L` with `ψf := toRat f0 / toRat f1` and `ψg := toRat g0 / toRat g1`.
  let ψf : RatF (Fin 2) L := toRat f0 / toRat f1
  let ψg : RatF (Fin 2) L := toRat g0 / toRat g1
  have hψf0 : pderivFrac 0 ψf ≠ 0 := by
    dsimp only [ψf]; rw [pderivFrac_div_toRat 0 f0 f1 hf1_ne]
    rw [show toRat (pderiv 0 f0) * toRat f1 - toRat f0 * toRat (pderiv 0 f1) = toRat (wronsk2 0 f0 f1) by
      unfold wronsk2; simp [toRat_sub, toRat_mul]]
    exact div_ne_zero (toRat_ne_zero_iff.mpr hwf0) (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hf1_ne))
  have hψg0 : pderivFrac 0 ψg ≠ 0 := by
    dsimp only [ψg]; rw [pderivFrac_div_toRat 0 g0 g1 hg1_ne]
    rw [show toRat (pderiv 0 g0) * toRat g1 - toRat g0 * toRat (pderiv 0 g1) = toRat (wronsk2 0 g0 g1) by
      unfold wronsk2; simp [toRat_sub, toRat_mul]]
    exact div_ne_zero (toRat_ne_zero_iff.mpr hwg0) (pow_ne_zero 2 (toRat_ne_zero_iff.mpr hg1_ne))
  let Pr := toRat P; let Qr := toRat Q; let Rr := toRat R; let Sr := toRat S
  have hPr0 : pderivFrac 0 Pr = 0 := by rw [pderivFrac_toRat, hpd0_PQRS.1, toRat_zero]
  have hQr0 : pderivFrac 0 Qr = 0 := by rw [pderivFrac_toRat, hpd0_PQRS.2.1, toRat_zero]
  have hRr0 : pderivFrac 0 Rr = 0 := by rw [pderivFrac_toRat, hpd0_PQRS.2.2.1, toRat_zero]
  have hSr0 : pderivFrac 0 Sr = 0 := by rw [pderivFrac_toRat, hpd0_PQRS.2.2.2, toRat_zero]
  have hden_ne : Pr * ψf + Qr ≠ 0 := fun h0 ↦ by
    have hmul : toRat (P * f0 + Q * f1) = 0 := by
      rw [toRat_add, toRat_mul, toRat_mul]
      have hf1r : toRat f1 ≠ 0 := toRat_ne_zero_iff.mpr hf1_ne
      have h1 : toRat P * (toRat f0 / toRat f1) + toRat Q = 0 := h0
      have h2 := congrArg (· * toRat f1) h1
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hf1r, zero_mul] at h2
      exact h2
    rw [hPQ_id] at hmul
    exact toRat_ne_zero_iff.mpr (mul_ne_zero (neg_ne_zero.mpr hwf0) hg1_ne) hmul
  have hrel : ψg * (Pr * ψf + Qr) = Rr * ψf + Sr := by
    have hf1r : toRat f1 ≠ 0 := toRat_ne_zero_iff.mpr hf1_ne
    have hg1r : toRat g1 ≠ 0 := toRat_ne_zero_iff.mpr hg1_ne
    have h1 : Pr * toRat f0 + Qr * toRat f1 = -(toRat (wronsk2 0 f0 f1)) * toRat g1 := by
      have h := congrArg toRat hPQ_id
      simp only [toRat_add, toRat_mul, map_neg] at h; exact h
    have h2 : Rr * toRat f0 + Sr * toRat f1 = -(toRat (wronsk2 0 f0 f1)) * toRat g0 := by
      have h := congrArg toRat hRS_id
      simp only [toRat_add, toRat_mul, map_neg] at h; exact h
    have hmul : -(toRat (wronsk2 0 f0 f1)) * (toRat g0 * (Pr * toRat f0 + Qr * toRat f1) -
        (Rr * toRat f0 + Sr * toRat f1) * toRat g1) = 0 := by
      linear_combination (Rr * toRat f0 + Sr * toRat f1) * h1 - (Pr * toRat f0 + Qr * toRat f1) * h2
    have hcross : toRat g0 * (Pr * toRat f0 + Qr * toRat f1) = (Rr * toRat f0 + Sr * toRat f1) * toRat g1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr (toRat_ne_zero_iff.mpr hwf0)))
    have hlhs : ψg * (Pr * ψf + Qr) = toRat g0 * (Pr * toRat f0 + Qr * toRat f1) / (toRat g1 * toRat f1) := by
      dsimp only [ψg, ψf]; field_simp [hf1r, hg1r]
    have hrhs : Rr * ψf + Sr = (Rr * toRat f0 + Sr * toRat f1) * toRat g1 / (toRat g1 * toRat f1) := by
      dsimp only [ψf]; field_simp [hf1r, hg1r]
    rw [hlhs, hrhs, hcross]
  -- Apply `D := ∂_1 - (∂_1 ψf / ∂_0 ψf) * ∂_0` to `hrel`!
  have hD_ψg : pderivFrac 1 ψg * pderivFrac 0 ψf = pderivFrac 0 ψg * pderivFrac 1 ψf := by
    dsimp only [ψf, ψg]
    rw [pderivFrac_div_toRat 0 f0 f1 hf1_ne, pderivFrac_div_toRat 1 f0 f1 hf1_ne,
      pderivFrac_div_toRat 0 g0 g1 hg1_ne, pderivFrac_div_toRat 1 g0 g1 hg1_ne]
    have hconv : ∀ (j : Fin 2) (u v : MvPolynomial (Fin 2) L),
        toRat (pderiv j u) * toRat v - toRat u * toRat (pderiv j v) = toRat (wronsk2 j u v) := fun j u v ↦ by
      unfold wronsk2; simp [toRat_sub, toRat_mul]
    rw [hconv 0 f0 f1, hconv 1 f0 f1, hconv 0 g0 g1, hconv 1 g0 g1]
    have hf1r := toRat_ne_zero_iff.mpr hf1_ne
    have hg1r := toRat_ne_zero_iff.mpr hg1_ne
    field_simp [hf1r, hg1r]
    have hs := congrArg toRat hslope
    simp only [toRat_mul] at hs; linear_combination hs
  have hrel' : ψg * (pderivFrac 1 Pr * ψf + pderivFrac 1 Qr) = pderivFrac 1 Rr * ψf + pderivFrac 1 Sr := by
    have hd0 := congrArg (pderivFrac 0) hrel
    have hd1 := congrArg (pderivFrac 1) hrel
    rw [pderivFrac_mul, pderivFrac_add, pderivFrac_mul, hPr0, hQr0,
      pderivFrac_add, pderivFrac_mul, hRr0, hSr0] at hd0
    rw [pderivFrac_mul, pderivFrac_add, pderivFrac_mul, pderivFrac_add, pderivFrac_mul] at hd1
    have hcomb : pderivFrac 0 ψf * (ψg * (pderivFrac 1 Pr * ψf + pderivFrac 1 Qr) -
        (pderivFrac 1 Rr * ψf + pderivFrac 1 Sr)) = 0 := by
      linear_combination pderivFrac 0 ψf * hd1 - pderivFrac 1 ψf * hd0 - (Pr * ψf + Qr) * hD_ψg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hψf0)
  -- Eliminate `ψg`: quadratic polynomial in `ψf` with `X 0`-free coefficients vanishes identically!
  let A2 := Rr * pderivFrac 1 Pr - pderivFrac 1 Rr * Pr
  let A1 := (Rr * pderivFrac 1 Qr - pderivFrac 1 Rr * Qr) + (Sr * pderivFrac 1 Pr - pderivFrac 1 Sr * Pr)
  let A0 := Sr * pderivFrac 1 Qr - pderivFrac 1 Sr * Qr
  have hquad : A2 * ψf ^ 2 + A1 * ψf + A0 = 0 := by
    dsimp only [A2, A1, A0]
    linear_combination (Pr * ψf + Qr) * hrel' - (pderivFrac 1 Pr * ψf + pderivFrac 1 Qr) * hrel
  have hA_pd0 : pderivFrac 0 A2 = 0 ∧ pderivFrac 0 A1 = 0 ∧ pderivFrac 0 A0 = 0 := by
    have h01P : pderivFrac 0 (pderivFrac 1 Pr) = 0 := by rw [pderivFrac_comm, hPr0, pderivFrac_zero]
    have h01Q : pderivFrac 0 (pderivFrac 1 Qr) = 0 := by rw [pderivFrac_comm, hQr0, pderivFrac_zero]
    have h01R : pderivFrac 0 (pderivFrac 1 Rr) = 0 := by rw [pderivFrac_comm, hRr0, pderivFrac_zero]
    have h01S : pderivFrac 0 (pderivFrac 1 Sr) = 0 := by rw [pderivFrac_comm, hSr0, pderivFrac_zero]
    refine ⟨?_, ?_, ?_⟩ <;>
    · dsimp only [A2, A1, A0]
      simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, hPr0, hQr0, hRr0, hSr0,
        h01P, h01Q, h01R, h01S, zero_mul, mul_zero, sub_self, add_zero]
  have hlin_ψf : 2 * A2 * ψf + A1 = 0 := by
    have hd := congrArg (pderivFrac 0) hquad
    have hsq : pderivFrac 0 (ψf ^ 2) = 2 * ψf * pderivFrac 0 ψf := by rw [sq, pderivFrac_mul]; ring
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_mul, hsq,
      pderivFrac_mul, hA_pd0.1, hA_pd0.2.1, hA_pd0.2.2] at hd
    have hfac : pderivFrac 0 ψf * (2 * A2 * ψf + A1) = 0 := by linear_combination hd
    exact (mul_eq_zero.mp hfac).resolve_left hψf0
  have hA2_0 : A2 = 0 := by
    have hd := congrArg (pderivFrac 0) hlin_ψf
    have h2z : pderivFrac 0 (2 : RatF (Fin 2) L) = 0 := by
      rw [show (2 : RatF (Fin 2) L) = 1 + 1 by ring, pderivFrac_add, pderivFrac_one, add_zero]
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, hA_pd0.1, hA_pd0.2.1, h2z] at hd
    have hfac : (2 : RatF (Fin 2) L) * pderivFrac 0 ψf * A2 = 0 := by linear_combination hd
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero two_ne_zero hψf0)
  have hA1_0 : A1 = 0 := by rw [hA2_0, mul_zero, zero_mul, zero_add] at hlin_ψf; exact hlin_ψf
  have hA0_0 : A0 = 0 := by rw [hA2_0, hA1_0, zero_mul, zero_mul, add_zero, zero_add] at hquad; exact hquad
  -- Extract constant Möbius relation `ψg = (r0*ψf + s0)/(p0*ψf + q0)` from `A2 = A1 = A0 = 0`!
  have hmob_rat : ∃ r0 s0 p0 q0 : L, r0 * q0 - s0 * p0 ≠ 0 ∧
      algebraMap L _ p0 * ψf + algebraMap L _ q0 ≠ 0 ∧
      ψg * (algebraMap L _ p0 * ψf + algebraMap L _ q0) = algebraMap L _ r0 * ψf + algebraMap L _ s0 := by
    have hconst_of_wronsk : ∀ U V : RatF (Fin 2) L, V ≠ 0 →
        pderivFrac 0 U = 0 → pderivFrac 0 V = 0 →
        U * pderivFrac 1 V - pderivFrac 1 U * V = 0 →
        ∃ c : L, U = algebraMap L (RatF (Fin 2) L) c * V := fun U V hV hU0 hV0 hW ↦ by
      have hd0 : pderivFrac 0 (U / V) = 0 := by rw [pderivFrac_div, hU0, hV0]; ring
      have hd1 : pderivFrac 1 (U / V) = 0 := by
        rw [pderivFrac_div]; rw [show pderivFrac 1 U * V - U * pderivFrac 1 V = 0 by linear_combination -hW, zero_div]
      obtain ⟨c, hc⟩ := exists_const_rat2 hd0 hd1
      exact ⟨c, (div_eq_iff hV).mp hc⟩
    by_cases hP0 : Pr = 0
    · have hQ_ne : Qr ≠ 0 := fun hQ0 ↦ hden_ne (by rw [hP0, hQ0]; simp)
      dsimp only [A1] at hA1_0
      simp only [hP0, pderivFrac_zero, mul_zero, zero_mul, sub_self, add_zero] at hA1_0
      obtain ⟨r0, hr0⟩ := hconst_of_wronsk Rr Qr hQ_ne hRr0 hQr0 hA1_0
      obtain ⟨s0, hs0⟩ := hconst_of_wronsk Sr Qr hQ_ne hSr0 hQr0 hA0_0
      have hrel1 : ψg = algebraMap L _ r0 * ψf + algebraMap L _ s0 := by
        rw [hP0, zero_mul, zero_add, hr0, hs0] at hrel
        exact mul_right_cancel₀ hQ_ne (by linear_combination hrel)
      have hr0_ne : r0 ≠ 0 := fun hz ↦ hψg0 (by rw [hrel1, hz, map_zero, zero_mul, zero_add, pderivFrac_C])
      refine ⟨r0, s0, 0, 1, by simpa using hr0_ne, by simp, ?_⟩
      simp [hrel1]
    · by_cases hQ0 : Qr = 0
      · dsimp only [A1] at hA1_0
        simp only [hQ0, pderivFrac_zero, mul_zero, zero_mul, sub_self, zero_add] at hA1_0
        obtain ⟨r0, hr0⟩ := hconst_of_wronsk Rr Pr hP0 hRr0 hPr0 hA2_0
        obtain ⟨s0, hs0⟩ := hconst_of_wronsk Sr Pr hP0 hSr0 hPr0 hA1_0
        have hψf_ne : ψf ≠ 0 := fun hz ↦ hden_ne (by rw [hz, hQ0]; simp)
        have hrel1 : ψg * ψf = algebraMap L _ r0 * ψf + algebraMap L _ s0 := by
          rw [hQ0, add_zero, hr0, hs0] at hrel
          exact mul_right_cancel₀ hP0 (by linear_combination hrel)
        have hs0_ne : s0 ≠ 0 := fun hz ↦ hψg0 (by
          rw [hz, map_zero, add_zero] at hrel1
          have : ψg = algebraMap L _ r0 := mul_right_cancel₀ hψf_ne hrel1
          rw [this, pderivFrac_C])
        refine ⟨r0, s0, 1, 0, by simpa using neg_ne_zero.mpr hs0_ne, by simpa using hψf_ne, ?_⟩
        simpa using hrel1
      · obtain ⟨c1, hc1⟩ := hconst_of_wronsk Rr Pr hP0 hRr0 hPr0 hA2_0
        obtain ⟨c2, hc2⟩ := hconst_of_wronsk Sr Qr hQ0 hSr0 hQr0 hA0_0
        have hA1_fac : (algebraMap L (RatF (Fin 2) L) c1 - algebraMap L _ c2) *
            (Pr * pderivFrac 1 Qr - pderivFrac 1 Pr * Qr) = 0 := by
          have hR1 : pderivFrac 1 Rr = algebraMap L _ c1 * pderivFrac 1 Pr := by rw [hc1, pderivFrac_mul, pderivFrac_C]; ring
          have hS1 : pderivFrac 1 Sr = algebraMap L _ c2 * pderivFrac 1 Qr := by rw [hc2, pderivFrac_mul, pderivFrac_C]; ring
          dsimp only [A1] at hA1_0
          rw [hR1, hS1, hc1, hc2] at hA1_0
          linear_combination hA1_0
        have hc12_ne : algebraMap L (RatF (Fin 2) L) c1 - algebraMap L _ c2 ≠ 0 := fun heq ↦ by
          have hc12 : algebraMap L (RatF (Fin 2) L) c1 = algebraMap L _ c2 := sub_eq_zero.mp heq
          rw [hc1, hc2, ← hc12] at hrel
          have : ψg = algebraMap L _ c1 := mul_right_cancel₀ hden_ne (by linear_combination hrel)
          exact hψg0 (by rw [this, pderivFrac_C])
        have hPQ_w : Qr * pderivFrac 1 Pr - pderivFrac 1 Qr * Pr = 0 := by
          have := (mul_eq_zero.mp hA1_fac).resolve_left hc12_ne
          linear_combination -this
        obtain ⟨c3, hc3⟩ := hconst_of_wronsk Qr Pr hP0 hQr0 hPr0 hPQ_w
        have hden' : ψf + algebraMap L _ c3 ≠ 0 := fun hz ↦ hden_ne (by rw [hc3]; linear_combination Pr * hz)
        have hc3_ne : c3 ≠ 0 := fun hz ↦ hQ0 (by rw [hc3, hz, map_zero, zero_mul])
        have hdet : c1 * c3 - (c2 * c3) * 1 ≠ 0 := fun hz ↦ hc12_ne (by
          have : c1 - c2 = 0 := (mul_eq_zero.mp (by linear_combination hz : (c1 - c2) * c3 = 0)).resolve_right hc3_ne
          rw [← map_sub, this, map_zero])
        refine ⟨c1, c2 * c3, 1, c3, hdet, by simpa using hden', ?_⟩
        rw [hc1, hc2, hc3] at hrel
        have hrel' := mul_right_cancel₀ hP0 (by
          rw [map_mul]; linear_combination hrel :
            (ψg * (ψf + algebraMap L _ c3)) * Pr = (algebraMap L _ c1 * ψf + algebraMap L _ (c2 * c3)) * Pr)
        simpa using hrel'
  -- Convert rational Möbius equality into coprime polynomial equality → scalar proportionality!
  obtain ⟨r0, s0, p0, q0, hdet, -, hmob⟩ := hmob_rat
  have hpoly : g0 * (C p0 * f0 + C q0 * f1) = g1 * (C r0 * f0 + C s0 * f1) := by
    apply toRat_injective
    have hf1r := toRat_ne_zero_iff.mpr hf1_ne
    have hg1r := toRat_ne_zero_iff.mpr hg1_ne
    have htoC : ∀ k : L, toRat (C k : MvPolynomial (Fin 2) L) = algebraMap L (RatF (Fin 2) L) k := fun _ ↦ rfl
    simp only [toRat_mul, toRat_add, htoC]
    dsimp only [ψf, ψg] at hmob; field_simp [hf1r, hg1r] at hmob; linear_combination hmob
  have hcop_g : IsRelPrime g0 g1 := isRelPrime_of_wronsk2_ne_zero hg0 hg1 hwg0 hwg1
  have hcop_f : IsRelPrime f0 f1 := isRelPrime_of_wronsk2_ne_zero hf0 hf1 hwf0 hwf1
  have hcop_RS : IsRelPrime (C r0 * f0 + C s0 * f1) (C p0 * f0 + C q0 * f1) := by
    intro u hu1 hu2
    have huf0 : u ∣ C (r0 * q0 - s0 * p0) * f0 := by
      have : C (r0 * q0 - s0 * p0) * f0 = C q0 * (C r0 * f0 + C s0 * f1) - C s0 * (C p0 * f0 + C q0 * f1) := by
        simp only [map_sub, map_mul]; ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hu1 _) (dvd_mul_of_dvd_right hu2 _)
    have huf1 : u ∣ C (r0 * q0 - s0 * p0) * f1 := by
      have : C (r0 * q0 - s0 * p0) * f1 = C r0 * (C p0 * f0 + C q0 * f1) - C p0 * (C r0 * f0 + C s0 * f1) := by
        simp only [map_sub, map_mul]; ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hu2 _) (dvd_mul_of_dvd_right hu1 _)
    have hunit : IsUnit (C (r0 * q0 - s0 * p0) : MvPolynomial (Fin 2) L) := isUnit_C_mv hdet
    have huf0' : u ∣ f0 := by
      obtain ⟨v, hv⟩ := huf0; obtain ⟨w, hw⟩ := hunit.exists_left_inv
      exact ⟨w * v, by calc f0 = (w * C (r0 * q0 - s0 * p0)) * f0 := by rw [hw, one_mul]
        _ = w * (C (r0 * q0 - s0 * p0) * f0) := by ring
        _ = w * (u * v) := by rw [hv]
        _ = u * (w * v) := by ring⟩
    have huf1' : u ∣ f1 := by
      obtain ⟨v, hv⟩ := huf1; obtain ⟨w, hw⟩ := hunit.exists_left_inv
      exact ⟨w * v, by calc f1 = (w * C (r0 * q0 - s0 * p0)) * f1 := by rw [hw, one_mul]
        _ = w * (C (r0 * q0 - s0 * p0) * f1) := by ring
        _ = w * (u * v) := by rw [hv]
        _ = u * (w * v) := by ring⟩
    exact hcop_f huf0' huf1'
  obtain ⟨u1, hu1⟩ : g0 ∣ C r0 * f0 + C s0 * f1 := hcop_g.dvd_of_dvd_mul_left ⟨C p0 * f0 + C q0 * f1, hpoly.symm⟩
  obtain ⟨u2, hu2⟩ : C r0 * f0 + C s0 * f1 ∣ g0 :=
    hcop_RS.dvd_of_dvd_mul_right ⟨g1, hpoly.trans (mul_comm _ _)⟩
  have hg0_ne : g0 ≠ 0 := fun h0 ↦ hwg0 (by rw [h0]; unfold wronsk2; simp)
  have hu_unit : IsUnit u2 := by
    have : u2 * u1 = 1 := mul_left_cancel₀ hg0_ne (by calc g0 * (u2 * u1) = (g0 * u1) * u2 := by ring
      _ = (C r0 * f0 + C s0 * f1) * u2 := by rw [← hu1]
      _ = g0 := hu2.symm
      _ = g0 * 1 := (mul_one g0).symm)
    exact isUnit_iff_exists_inv.mpr ⟨u1, this⟩
  have hu2_C : ∃ κ : L, κ ≠ 0 ∧ u2 = C κ := by
    have hdeg0 : u2.degreeOf 0 = 0 := by
      obtain ⟨v, hv⟩ := hu_unit.exists_right_inv
      have h0 := degreeOf_mul_eq (show u2 ≠ 0 from hu_unit.ne_zero) (show v ≠ 0 from fun hz ↦ by rw [hz, mul_zero] at hv; exact zero_ne_one hv) (n := 0)
      rw [hv, degreeOf_one] at h0; omega
    have hdeg1 : u2.degreeOf 1 = 0 := by
      obtain ⟨v, hv⟩ := hu_unit.exists_right_inv
      have h0 := degreeOf_mul_eq (show u2 ≠ 0 from hu_unit.ne_zero) (show v ≠ 0 from fun hz ↦ by rw [hz, mul_zero] at hv; exact zero_ne_one hv) (n := 1)
      rw [hv, degreeOf_one] at h0; omega
    have hC : u2 = C (u2.coeff 0) := by
      ext m; rw [coeff_C]; by_cases hm : m = 0
      · subst hm; simp
      · rw [if_neg (Ne.symm hm)]; by_contra hnz
        have h0 : m 0 = 0 := Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support 0 (MvPolynomial.mem_support_iff.mpr hnz)).trans (le_of_eq hdeg0))
        have h1 : m 1 = 0 := Nat.eq_zero_of_le_zero ((MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hnz)).trans (le_of_eq hdeg1))
        apply hm; ext j; match j with | 0 => exact h0 | 1 => exact h1
    exact ⟨u2.coeff 0, fun hz ↦ hu_unit.ne_zero (by rw [hC, hz, map_zero]), hC⟩
  obtain ⟨κ, hκ0, hκ_eq⟩ := hu2_C
  have hS_ne : C r0 * f0 + C s0 * f1 ≠ 0 := fun hz ↦ hg0_ne (by rw [hu2, hz, zero_mul])
  have hg0_eq : g0 = C (κ * r0) * f0 + C (κ * s0) * f1 := by
    rw [hu2, hκ_eq]; simp only [map_mul]; ring
  have hg1_eq : g1 = C (κ * p0) * f0 + C (κ * q0) * f1 := by
    have hmul : (C r0 * f0 + C s0 * f1) * g1 = (C r0 * f0 + C s0 * f1) * (C κ * (C p0 * f0 + C q0 * f1)) := by
      calc (C r0 * f0 + C s0 * f1) * g1 = g0 * (C p0 * f0 + C q0 * f1) := by rw [mul_comm, ← hpoly]
        _ = (C r0 * f0 + C s0 * f1) * (C κ * (C p0 * f0 + C q0 * f1)) := by rw [hu2, hκ_eq]; ring
    have h1 := mul_left_cancel₀ hS_ne hmul
    rw [h1]; simp only [map_mul]; ring
  refine ⟨κ * r0, κ * s0, κ * p0, κ * q0, ?_, hg0_eq, hg1_eq⟩
  have : (κ * r0) * (κ * q0) - (κ * s0) * (κ * p0) = κ ^ 2 * (r0 * q0 - s0 * p0) := by ring
  rw [this]; exact mul_ne_zero (pow_ne_zero 2 hκ0) hdet

end TwoVarMobius

section BilinearRep

variable {K : Type*} [Field K]

/-- Map `MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)`
sending `X 0 ↦ C (X 0), X 1 ↦ C (X 1), X 2 ↦ X 0, X 3 ↦ X 1`. -/
def toPoly22 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K) :=
  aeval ![C (X 0), C (X 1), X 0, X 1]

/-- Inverse of `toPoly22` (as a `RingHom`). -/
def fromPoly22 : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K) →+* MvPolynomial (Fin 4) K :=
  MvPolynomial.eval₂Hom (rename (![0, 1] : Fin 2 → Fin 4)).toRingHom (![X 2, X 3] : Fin 2 → MvPolynomial (Fin 4) K)

private lemma fromPoly22_toPoly22 (f : MvPolynomial (Fin 4) K) : fromPoly22 (toPoly22 f) = f := by
  have h : fromPoly22.comp (toPoly22 (K := K)).toRingHom = RingHom.id (MvPolynomial (Fin 4) K) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [toPoly22, fromPoly22, MvPolynomial.algebraMap_eq]
    · intro i; fin_cases i <;> simp [toPoly22, fromPoly22]
  exact RingHom.congr_fun h f

private lemma toPoly22_injective : Function.Injective (toPoly22 (K := K)) :=
  Function.LeftInverse.injective fromPoly22_toPoly22

/-- Embed `MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) (RatF (Fin 2) K)` treating
`(X 0, X 1)` as base-field rational scalars and `(X 2, X 3)` as the two polynomial variables. -/
def split4to2 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) (RatF (Fin 2) K) :=
  (MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) (RatF (Fin 2) K))).comp toPoly22

private lemma split4to2_injective : Function.Injective (split4to2 (K := K)) := by
  intro f g h
  apply toPoly22_injective
  have hmap : MvPolynomial.map (algebraMap (MvPolynomial (Fin 2) K) (RatF (Fin 2) K)) (toPoly22 f) =
      MvPolynomial.map (algebraMap (MvPolynomial (Fin 2) K) (RatF (Fin 2) K)) (toPoly22 g) := h
  exact MvPolynomial.map_injective _ toRat_injective hmap

private lemma split4to2_X (i : Fin 4) :
    split4to2 (X i : MvPolynomial (Fin 4) K) =
      match i with
      | 0 => C (toRat (X 0))
      | 1 => C (toRat (X 1))
      | 2 => X 0
      | 3 => X 1 := by
  fin_cases i <;> simp [split4to2, toPoly22, toRat]

private lemma split4to2_pderiv2 (f : MvPolynomial (Fin 4) K) :
    pderiv 0 (split4to2 f) = split4to2 (pderiv 2 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, hp, pderiv_X]
    match i with
    | 0 => simp [split4to2_X, pderiv_C]
    | 1 => simp [split4to2_X, pderiv_C]
    | 2 => simp [split4to2_X, pderiv_X]
    | 3 => simp [split4to2_X, pderiv_X]

private lemma split4to2_pderiv3 (f : MvPolynomial (Fin 4) K) :
    pderiv 1 (split4to2 f) = split4to2 (pderiv 3 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, hp, pderiv_X]
    match i with
    | 0 => simp [split4to2_X, pderiv_C]
    | 1 => simp [split4to2_X, pderiv_C]
    | 2 => simp [split4to2_X, pderiv_X]
    | 3 => simp [split4to2_X, pderiv_X]

private lemma split4to2_degreeOf (f : MvPolynomial (Fin 4) K) :
    (split4to2 f).degreeOf 0 ≤ f.degreeOf 2 ∧ (split4to2 f).degreeOf 1 ≤ f.degreeOf 3 := by
  have hle : ∀ (j : Fin 2) (k : Fin 4), (j = 0 ∧ k = 2 ∨ j = 1 ∧ k = 3) →
      (split4to2 f).degreeOf j ≤ f.degreeOf k := fun j k hjk ↦ by
    refine degreeOf_le_iff.mpr fun m hm ↦ ?_
    have hcoeff : (split4to2 f).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [← f.support_sum_monomial_coeff] at hcoeff
    simp only [map_sum, coeff_sum] at hcoeff
    obtain ⟨n, hn, hnc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    have hmon : ∀ (n : Fin 4 →₀ ℕ) (a : K), split4to2 (monomial n a) =
        C (toRat (monomial (Finsupp.single 0 (n 0) + Finsupp.single 1 (n 1)) a)) *
        monomial (Finsupp.single 0 (n 2) + Finsupp.single 1 (n 3)) 1 := by
      intro n a
      induction n using Finsupp.induction with
      | zero =>
        simp [split4to2, toPoly22, toRat, MvPolynomial.algebraMap_eq,
          IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K) (RatF (Fin 2) K)]
      | single_add i k s _ _ ih =>
        have hmul : monomial (Finsupp.single i k + s) a = X i ^ k * monomial s a := by
          rw [X_pow_eq_monomial, monomial_mul, one_mul]
        rw [hmul, map_mul, map_pow, ih]
        match i with
        | 0 =>
          rw [split4to2_X]; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (show (1 : Fin 4) ≠ 0 by decide),
            Finsupp.single_eq_of_ne (show (2 : Fin 4) ≠ 0 by decide),
            Finsupp.single_eq_of_ne (show (3 : Fin 4) ≠ 0 by decide), zero_add]
          rw [show Finsupp.single (0 : Fin 2) (k + s 0) + Finsupp.single 1 (s 1) =
            Finsupp.single 0 k + (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) by
            rw [Finsupp.single_add, add_assoc]]
          rw [show monomial (Finsupp.single (0 : Fin 2) k + (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1))) a =
            X 0 ^ k * monomial (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) a by
            rw [X_pow_eq_monomial, monomial_mul, one_mul]]
          rw [toRat_mul, show toRat (X 0 ^ k : MvPolynomial (Fin 2) K) = toRat (X 0) ^ k from map_pow _ _ _, C_mul, map_pow, mul_assoc]
        | 1 =>
          rw [split4to2_X]; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (show (0 : Fin 4) ≠ 1 by decide),
            Finsupp.single_eq_of_ne (show (2 : Fin 4) ≠ 1 by decide),
            Finsupp.single_eq_of_ne (show (3 : Fin 4) ≠ 1 by decide), zero_add]
          rw [show Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single 1 (k + s 1) =
            Finsupp.single 1 k + (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) by
            rw [Finsupp.single_add]; abel]
          rw [show monomial (Finsupp.single (1 : Fin 2) k + (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1))) a =
            X 1 ^ k * monomial (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) a by
            rw [X_pow_eq_monomial, monomial_mul, one_mul]]
          rw [toRat_mul, show toRat (X 1 ^ k : MvPolynomial (Fin 2) K) = toRat (X 1) ^ k from map_pow _ _ _, C_mul, map_pow, mul_assoc]
        | 2 =>
          rw [split4to2_X]; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (show (0 : Fin 4) ≠ 2 by decide),
            Finsupp.single_eq_of_ne (show (1 : Fin 4) ≠ 2 by decide),
            Finsupp.single_eq_of_ne (show (3 : Fin 4) ≠ 2 by decide), zero_add]
          rw [show Finsupp.single (0 : Fin 2) (k + s 2) + Finsupp.single 1 (s 3) =
            Finsupp.single 0 k + (Finsupp.single 0 (s 2) + Finsupp.single 1 (s 3)) by
            rw [Finsupp.single_add, add_assoc]]
          rw [show monomial (Finsupp.single (0 : Fin 2) k + (Finsupp.single 0 (s 2) + Finsupp.single 1 (s 3))) (1 : RatF (Fin 2) K) =
            X 0 ^ k * monomial (Finsupp.single 0 (s 2) + Finsupp.single 1 (s 3)) 1 by
            rw [X_pow_eq_monomial, monomial_mul, one_mul]]; ring
        | 3 =>
          rw [split4to2_X]; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (show (0 : Fin 4) ≠ 3 by decide),
            Finsupp.single_eq_of_ne (show (1 : Fin 4) ≠ 3 by decide),
            Finsupp.single_eq_of_ne (show (2 : Fin 4) ≠ 3 by decide), zero_add]
          rw [show Finsupp.single (0 : Fin 2) (s 2) + Finsupp.single 1 (k + s 3) =
            Finsupp.single 1 k + (Finsupp.single 0 (s 2) + Finsupp.single 1 (s 3)) by
            rw [Finsupp.single_add]; abel]
          rw [show monomial (Finsupp.single (1 : Fin 2) k + (Finsupp.single 0 (s 2) + Finsupp.single 1 (s 3))) (1 : RatF (Fin 2) K) =
            X 1 ^ k * monomial (Finsupp.single 0 (s 2) + Finsupp.single 1 (s 3)) 1 by
            rw [X_pow_eq_monomial, monomial_mul, one_mul]]; ring
    rw [hmon n (f.coeff n), coeff_C_mul, coeff_monomial] at hnc
    have hmeq : Finsupp.single 0 (n 2) + Finsupp.single 1 (n 3) = m := by
      by_contra hne; rw [if_neg hne, mul_zero] at hnc; exact hnc rfl
    have hnk := MvPolynomial.le_degreeOf_of_mem_support k hn
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : m 0 = n 2 := by rw [← hmeq]; simp
      omega
    · have : m 1 = n 3 := by rw [← hmeq]; simp
      omega
  exact ⟨hle 0 2 (Or.inl ⟨rfl, rfl⟩), hle 1 3 (Or.inr ⟨rfl, rfl⟩)⟩

private lemma split4to2_rename01 (r : MvPolynomial (Fin 2) K) :
    split4to2 (rename ![0, 1] r) = C (toRat r) := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    simp [split4to2, toPoly22, toRat, MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K) (RatF (Fin 2) K)]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, rename_X, map_mul, hp]
    fin_cases i <;> simp [split4to2_X, toRat_mul, C_mul]

/-- Construct the bijection `Fin 4 ⊕ Fin 4 ≃ Fin 8` from a complementary pair `(loMap, hiMap)`. -/
def splitEquiv (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j) :
    Fin 4 ⊕ Fin 4 ≃ Fin 8 :=
  Equiv.ofBijective (Sum.elim loMap hiMap) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ by
        cases a <;> cases b
        · exact congrArg Sum.inl (hlo h)
        · exact absurd h (hdisj _ _)
        · exact absurd h.symm (hdisj _ _)
        · exact congrArg Sum.inr (hhi h),
       by decide⟩

/-- Algebra homomorphism `MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K)`
viewing `hiMap` as outer variables and `loMap` as inner coefficient polynomials. -/
def toHiLo (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j) :
    MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) :=
  aeval (fun v ↦ match (splitEquiv loMap hiMap hlo hhi hdisj).symm v with
    | Sum.inl j => C (X j)
    | Sum.inr j => X j)

/-- Inverse of `toHiLo` (as a `RingHom`). -/
def fromHiLo (loMap hiMap : Fin 4 → Fin 8) :
    MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) →+* MvPolynomial (Fin 8) K :=
  MvPolynomial.eval₂Hom (rename loMap).toRingHom (fun j ↦ X (hiMap j))

private lemma toHiLo_X_lo (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j) (j : Fin 4) :
    toHiLo (K := K) loMap hiMap hlo hhi hdisj (X (loMap j)) = C (X j) := by
  unfold toHiLo; rw [aeval_X]
  have h : (splitEquiv loMap hiMap hlo hhi hdisj).symm (loMap j) = Sum.inl j := by
    apply (splitEquiv loMap hiMap hlo hhi hdisj).injective; simp [splitEquiv]
  rw [h]

private lemma toHiLo_X_hi (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j) (j : Fin 4) :
    toHiLo (K := K) loMap hiMap hlo hhi hdisj (X (hiMap j)) = X j := by
  unfold toHiLo; rw [aeval_X]
  have h : (splitEquiv loMap hiMap hlo hhi hdisj).symm (hiMap j) = Sum.inr j := by
    apply (splitEquiv loMap hiMap hlo hhi hdisj).injective; simp [splitEquiv]
  rw [h]

private lemma fromHiLo_toHiLo (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j)
    (Q : MvPolynomial (Fin 8) K) :
    fromHiLo loMap hiMap (toHiLo (K := K) loMap hiMap hlo hhi hdisj Q) = Q := by
  have h : (fromHiLo (K := K) loMap hiMap).comp (toHiLo (K := K) loMap hiMap hlo hhi hdisj).toRingHom =
      RingHom.id (MvPolynomial (Fin 8) K) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [toHiLo, fromHiLo, MvPolynomial.algebraMap_eq]
    · intro v
      obtain ⟨x, rfl⟩ := (splitEquiv loMap hiMap hlo hhi hdisj).surjective v
      cases x with
      | inl j => simp [splitEquiv, toHiLo_X_lo, fromHiLo]
      | inr j => simp [splitEquiv, toHiLo_X_hi, fromHiLo]
  exact RingHom.congr_fun h Q

private lemma toHiLo_rename_lo (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j)
    (f : MvPolynomial (Fin 4) K) :
    toHiLo (K := K) loMap hiMap hlo hhi hdisj (rename loMap f) = C f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [toHiLo, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, rename_X, map_mul, hp, toHiLo_X_lo, C_mul]

private lemma toHiLo_pderiv_lo (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j)
    (j : Fin 4) (Q : MvPolynomial (Fin 8) K) (m : Fin 4 →₀ ℕ) :
    (toHiLo (K := K) loMap hiMap hlo hhi hdisj (pderiv (loMap j) Q)).coeff m =
      pderiv j ((toHiLo (K := K) loMap hiMap hlo hhi hdisj Q).coeff m) := by
  induction Q using MvPolynomial.induction_on generalizing m with
  | C a => simp [pderiv_C, coeff_C, apply_ite]
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    change ((toHiLo loMap hiMap hlo hhi hdisj) ((pderiv (loMap j)) p)).coeff m +
      ((toHiLo loMap hiMap hlo hhi hdisj) ((pderiv (loMap j)) q)).coeff m =
      (pderiv j) (((toHiLo loMap hiMap hlo hhi hdisj) p).coeff m + ((toHiLo loMap hiMap hlo hhi hdisj) q).coeff m)
    rw [map_add, hp, hq]
  | mul_X p v hp =>
    obtain ⟨x, rfl⟩ := (splitEquiv loMap hiMap hlo hhi hdisj).surjective v
    cases x with
    | inl k =>
      change (toHiLo loMap hiMap hlo hhi hdisj (pderiv (loMap j) (p * X (loMap k)))).coeff m =
        pderiv j ((toHiLo loMap hiMap hlo hhi hdisj (p * X (loMap k))).coeff m)
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, toHiLo_X_lo]
      by_cases hjk : k = j
      · subst hjk
        rw [Pi.single_eq_same, map_one, mul_one]
        change ((toHiLo loMap hiMap hlo hhi hdisj) p).coeff m +
          (C (X k) * (toHiLo loMap hiMap hlo hhi hdisj) ((pderiv (loMap k)) p)).coeff m =
          (pderiv k) (((toHiLo loMap hiMap hlo hhi hdisj) p * C (X k)).coeff m)
        rw [coeff_C_mul, hp, mul_comm _ (C (X k)), coeff_C_mul, Derivation.leibniz, pderiv_X, Pi.single_eq_same, smul_eq_mul, smul_eq_mul]; ring
      · have hne : loMap k ≠ loMap j := fun h ↦ hjk (hlo h)
        rw [Pi.single_eq_of_ne hne, map_zero, mul_zero, zero_add, coeff_C_mul, hp,
          mul_comm _ (C (X k)), coeff_C_mul, Derivation.leibniz, pderiv_X,
          Pi.single_eq_of_ne hjk, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    | inr k =>
      change (toHiLo loMap hiMap hlo hhi hdisj (pderiv (loMap j) (p * X (hiMap k)))).coeff m =
        pderiv j ((toHiLo loMap hiMap hlo hhi hdisj (p * X (hiMap k))).coeff m)
      rw [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (hdisj j k).symm, smul_eq_mul, smul_eq_mul,
        mul_zero, zero_add, map_mul, map_mul, toHiLo_X_hi]
      by_cases hmk : 1 ≤ m k
      · obtain ⟨m', hm'⟩ : ∃ m', m = m' + Finsupp.single k 1 :=
          ⟨m - Finsupp.single k 1, by
            ext u; by_cases huk : u = k
            · subst huk; simp [tsub_add_cancel_of_le hmk]
            · simp [huk]⟩
        rw [hm', mul_comm (X k), coeff_mul_X, coeff_mul_X, hp]
      · have hm0 : m k = 0 := by omega
        have hcz : ∀ R : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K), (R * X k).coeff m = 0 := fun R ↦ by
          rw [X, coeff_mul_monomial']
          have hnot : ¬ (Finsupp.single k 1 ≤ m) := fun hle ↦ by have := hle k; simp [hm0] at this
          simp [hnot]
        rw [mul_comm (X k), hcz, hcz, map_zero]

private lemma toHiLo_monomial (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j)
    (u : Fin 8 →₀ ℕ) (a : K) :
    toHiLo (K := K) loMap hiMap hlo hhi hdisj (monomial u a) =
      monomial (Finsupp.equivFunOnFinite.symm (fun i ↦ u (hiMap i)))
        (monomial (Finsupp.equivFunOnFinite.symm (fun i ↦ u (loMap i))) a) := by
  induction u using Finsupp.induction with
  | zero =>
    have hz : ∀ f : Fin 4 → Fin 8, Finsupp.equivFunOnFinite.symm (fun i : Fin 4 ↦ (0 : Fin 8 →₀ ℕ) (f i)) = 0 :=
      fun _ ↦ by ext i; simp
    rw [monomial_zero', hz hiMap, hz loMap, monomial_zero', monomial_zero']
    simp [toHiLo, MvPolynomial.algebraMap_eq]
  | single_add v k s _ _ ih =>
    have hmul : monomial (Finsupp.single v k + s) a = X v ^ k * monomial s a := by
      rw [X_pow_eq_monomial, monomial_mul, one_mul]
    rw [hmul, map_mul, map_pow, ih]
    obtain ⟨x, rfl⟩ := (splitEquiv loMap hiMap hlo hhi hdisj).surjective v
    cases x with
    | inl j =>
      have hXeq : (splitEquiv loMap hiMap hlo hhi hdisj) (Sum.inl j) = loMap j := rfl
      rw [hXeq, toHiLo_X_lo]
      have hhi_eq : (Finsupp.equivFunOnFinite.symm fun i ↦ (Finsupp.single (loMap j) k + s) (hiMap i)) =
          Finsupp.equivFunOnFinite.symm fun i ↦ s (hiMap i) := by
        ext i; simp [Finsupp.single_eq_of_ne (hdisj j i).symm]
      have hlo_eq : (Finsupp.equivFunOnFinite.symm fun i ↦ (Finsupp.single (loMap j) k + s) (loMap i)) =
          Finsupp.single j k + Finsupp.equivFunOnFinite.symm fun i ↦ s (loMap i) := by
        ext i; by_cases hij : i = j
        · subst hij; simp
        · simp [Finsupp.single_eq_of_ne (fun h ↦ hij (hlo h)), Finsupp.single_eq_of_ne hij]
      rw [hhi_eq, hlo_eq, ← map_pow, C_mul_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
    | inr j =>
      have hXeq : (splitEquiv loMap hiMap hlo hhi hdisj) (Sum.inr j) = hiMap j := rfl
      rw [hXeq, toHiLo_X_hi]
      have hlo_eq : (Finsupp.equivFunOnFinite.symm fun i ↦ (Finsupp.single (hiMap j) k + s) (loMap i)) =
          Finsupp.equivFunOnFinite.symm fun i ↦ s (loMap i) := by
        ext i; simp [Finsupp.single_eq_of_ne (hdisj i j)]
      have hhi_eq : (Finsupp.equivFunOnFinite.symm fun i ↦ (Finsupp.single (hiMap j) k + s) (hiMap i)) =
          Finsupp.single j k + Finsupp.equivFunOnFinite.symm fun i ↦ s (hiMap i) := by
        ext i; by_cases hij : i = j
        · subst hij; simp
        · simp [Finsupp.single_eq_of_ne (fun h ↦ hij (hhi h)), Finsupp.single_eq_of_ne hij]
      rw [hlo_eq, hhi_eq, X_pow_eq_monomial, monomial_mul, one_mul]

private lemma toHiLo_coeff_degreeOf_le (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j)
    {Q : MvPolynomial (Fin 8) K} (hQ : PolyMA Q) (m : Fin 4 →₀ ℕ) (j : Fin 4) :
    ((toHiLo (K := K) loMap hiMap hlo hhi hdisj Q).coeff m).degreeOf j ≤ 1 := by
  refine degreeOf_le_iff.mpr fun n hn ↦ ?_
  have hcoeff : ((toHiLo loMap hiMap hlo hhi hdisj Q).coeff m).coeff n ≠ 0 := mem_support_iff.mp hn
  rw [← Q.support_sum_monomial_coeff] at hcoeff
  simp only [map_sum, coeff_sum] at hcoeff
  obtain ⟨u, hu, huc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [toHiLo_monomial, coeff_monomial] at huc
  by_cases hmu : Finsupp.equivFunOnFinite.symm (fun i ↦ u (hiMap i)) = m
  · rw [if_pos hmu, coeff_monomial] at huc
    by_cases hnu : Finsupp.equivFunOnFinite.symm (fun i ↦ u (loMap i)) = n
    · have hle := MvPolynomial.le_degreeOf_of_mem_support (loMap j) hu
      have hnj : n j = u (loMap j) := by rw [← hnu]; simp
      have := hQ (loMap j); omega
    · rw [if_neg hnu] at huc; exact absurd rfl huc
  · rw [if_neg hmu, AddMonoidAlgebra.coeff_zero] at huc; exact absurd rfl huc

private lemma exists_rename_of_vars_subset (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j)
    {Q : MvPolynomial (Fin 8) K} (hfree : ∀ j : Fin 4, Q.degreeOf (hiMap j) = 0) :
    ∃ q : MvPolynomial (Fin 4) K, Q = rename loMap q := by
  let q : MvPolynomial (Fin 4) K := (toHiLo loMap hiMap hlo hhi hdisj Q).coeff 0
  refine ⟨q, ?_⟩
  have hQ_eq : toHiLo (K := K) loMap hiMap hlo hhi hdisj Q = C q := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp [q, coeff_C]
    · rw [coeff_C, if_neg (Ne.symm hm)]
      by_contra hnz
      rw [← Q.support_sum_monomial_coeff] at hnz
      simp only [map_sum, coeff_sum] at hnz
      obtain ⟨u, hu, huc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have hu_hi0 : (Finsupp.equivFunOnFinite.symm (fun i ↦ u (hiMap i)) : Fin 4 →₀ ℕ) = 0 := by
        ext i; simp; have := MvPolynomial.le_degreeOf_of_mem_support (hiMap i) hu; have := hfree i; omega
      rw [toHiLo_monomial, hu_hi0, coeff_monomial, if_neg (Ne.symm hm)] at huc
      exact huc rfl
  calc Q = fromHiLo loMap hiMap (toHiLo loMap hiMap hlo hhi hdisj Q) := (fromHiLo_toHiLo _ _ _ _ _ Q).symm
    _ = fromHiLo loMap hiMap (C q) := by rw [hQ_eq]
    _ = rename loMap q := by simp [fromHiLo]

/-- Helper: given a finite family `f : ι → MvPolynomial (Fin 2) L` whose pairwise Wronskians satisfy
`d * W_0(f_i, f_j) = n * W_1(f_i, f_j)` (`n ≠ 0, d ≠ 0`), its `L`-span has dimension `≤ 2`:
either all `f_i` lie in a 1D `L`-span, or there exist two indices `i0, i1` forming an `L`-basis
of `{f_i}`. -/
private lemma fin_family_rank_le_two {L : Type*} [Field L] {ι : Type*}
    {n d : MvPolynomial (Fin 2) L} (hn0 : n ≠ 0) (hd0 : d ≠ 0)
    (f : ι → MvPolynomial (Fin 2) L)
    (hMA : ∀ i, (f i).degreeOf 0 ≤ 1 ∧ (f i).degreeOf 1 ≤ 1)
    (hsl : ∀ i j, d * wronsk2 0 (f i) (f j) = n * wronsk2 1 (f i) (f j)) :
    (∃ g : MvPolynomial (Fin 2) L, ∀ i, ∃ α : L, f i = C α * g) ∨
    (∃ i0 i1 : ι,
      (∀ a b : L, C a * f i0 + C b * f i1 = 0 → a = 0 ∧ b = 0) ∧
      ∀ i, ∃ α β : L, f i = C α * f i0 + C β * f i1) := by
  by_cases hex2 : ∃ i0 i1 : ι, ∀ a b : L, C a * f i0 + C b * f i1 = 0 → a = 0 ∧ b = 0
  · right
    obtain ⟨i0, i1, hind⟩ := hex2
    refine ⟨i0, i1, hind, fun i ↦ ?_⟩
    obtain ⟨c, ⟨k, hk⟩, hsum⟩ := multiaffine_fin2_linDep_of_slope_eq hn0 hd0
      ![f i0, f i1, f i]
      (fun t ↦ by fin_cases t <;> exact hMA _)
      (fun t1 t2 ↦ by fin_cases t1 <;> fin_cases t2 <;> exact hsl _ _)
    rw [Fin.sum_univ_three] at hsum
    change C (c 0) * f i0 + C (c 1) * f i1 + C (c 2) * f i = 0 at hsum
    have hc2_ne : c 2 ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, zero_mul, add_zero] at hsum
      have ⟨h00, h11⟩ := hind (c 0) (c 1) hsum
      fin_cases k
      · exact hk h00
      · exact hk h11
      · exact hk h0
    refine ⟨-(c 0 / c 2), -(c 1 / c 2), ?_⟩
    have h1 : C (c 2) * f i = C (-(c 0)) * f i0 + C (-(c 1)) * f i1 := by
      simp only [map_neg]; linear_combination hsum
    have h2 := congrArg (C (c 2)⁻¹ * ·) h1
    simp only [← mul_assoc, mul_add, ← map_mul, inv_mul_cancel₀ hc2_ne, map_one, one_mul] at h2
    rw [h2]; simp only [div_eq_mul_inv, neg_mul, mul_neg, map_neg, map_mul]; ring
  · left
    push Not at hex2
    by_cases hex1 : ∃ i0 : ι, f i0 ≠ 0
    · obtain ⟨i0, hi0⟩ := hex1
      refine ⟨f i0, fun i ↦ ?_⟩
      obtain ⟨a, b, hsum, hne⟩ := hex2 i0 i
      have hb_ne : b ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero, zero_mul, add_zero] at hsum
        have ha0 : a = 0 := by
          by_contra ha
          have h1 := congrArg (C a⁻¹ * ·) hsum
          simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul, mul_zero] at h1
          exact hi0 h1
        exact hne ha0 h0
      refine ⟨-(a / b), ?_⟩
      have h1 : C b * f i = C (-a) * f i0 := by simp only [map_neg]; linear_combination hsum
      have h2 := congrArg (C b⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb_ne, map_one, one_mul] at h2
      rw [h2]; simp only [div_eq_mul_inv, neg_mul, mul_neg, map_neg, map_mul]; ring
    · push Not at hex1
      exact ⟨0, fun i ↦ ⟨0, by simp [hex1 i]⟩⟩

/-- Extract a rank-2 decomposition on a single side `loMap` from `hLo`. -/
private theorem extract_one_side_rank2 [CharZero K]
    (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    {nΦ dΦ : MvPolynomial (Fin 4) K} (hn0 : nΦ ≠ 0) (hd0 : dΦ ≠ 0)
    (hLo : P ∣ (pderiv (loMap 2) P * rename loMap dΦ - pderiv (loMap 3) P * rename loMap nΦ)) :
    ∃ (N0 D0 : MvPolynomial (Fin 4) K) (Klo : MvPolynomial (Fin 2) K) (A B : MvPolynomial (Fin 8) K),
      (∀ j : Fin 4, N0.degreeOf j ≤ 1) ∧ (∀ j : Fin 4, D0.degreeOf j ≤ 1) ∧
      N0 ≠ 0 ∧ D0 ≠ 0 ∧
      (∀ a b : RatF (Fin 2) K, C a * split4to2 N0 + C b * split4to2 D0 = 0 → a = 0 ∧ b = 0) ∧
      pderiv 2 N0 * D0 - N0 * pderiv 2 D0 ≠ 0 ∧
      pderiv 3 N0 * D0 - N0 * pderiv 3 D0 ≠ 0 ∧
      dΦ * (pderiv 2 N0 * D0 - N0 * pderiv 2 D0) = nΦ * (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) ∧
      Klo ≠ 0 ∧
      A.degreeOf (loMap 2) = 0 ∧ A.degreeOf (loMap 3) = 0 ∧
      B.degreeOf (loMap 2) = 0 ∧ B.degreeOf (loMap 3) = 0 ∧
      rename loMap (rename ![0, 1] Klo) * P = rename loMap N0 * A + rename loMap D0 * B := by
  classical
  have hP_ne : P ≠ 0 := hirr.ne_zero
  have hP_deg1 : ∀ v : Fin 8, P.degreeOf v = 1 := fun v ↦ by
    have hmem : v ∈ P.vars := by rw [hvars]; exact mem_univ v
    obtain ⟨m, hms, hmv⟩ := (mem_vars_iff_mem_support v).mp hmem
    have hge : 1 ≤ P.degreeOf v := le_trans (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)) (MvPolynomial.le_degreeOf_of_mem_support v hms)
    have hle := hMA v; omega
  obtain ⟨Qlo, hQlo⟩ := hLo
  have hQ_free : ∃ q : MvPolynomial (Fin 4) K, Qlo = rename loMap q := by
    apply exists_rename_of_vars_subset loMap hiMap hlo hhi hdisj
    intro j
    by_cases hQ0 : Qlo = 0
    · simp [hQ0]
    · have hren0 : ∀ r : MvPolynomial (Fin 4) K, (rename loMap r).degreeOf (hiMap j) = 0 := fun r ↦ by
        refine degreeOf_eq_zero_of_support fun m hm ↦ ?_
        by_contra hne
        have hv : hiMap j ∈ (rename loMap r).vars := (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename loMap r hv)
        exact hdisj i j hi
      have hLHS : (pderiv (loMap 2) P * rename loMap dΦ - pderiv (loMap 3) P * rename loMap nΦ).degreeOf (hiMap j) ≤ 1 := by
        refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
        · exact le_trans (degreeOf_mul_le _ _ _) (by rw [hren0 dΦ, add_zero]; exact le_trans (degreeOf_pderiv_le' _ _ _) (hMA _))
        · exact le_trans (degreeOf_mul_le _ _ _) (by rw [hren0 nΦ, add_zero]; exact le_trans (degreeOf_pderiv_le' _ _ _) (hMA _))
      rw [hQlo, mul_comm, degreeOf_mul_eq hQ0 hP_ne, hP_deg1 (hiMap j)] at hLHS; omega
  obtain ⟨qLo, rfl⟩ := hQ_free
  let Φhi := toHiLo (K := K) loMap hiMap hlo hhi hdisj
  let cLo : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 4) K := fun m ↦ (Φhi P).coeff m
  have hcLo_V : ∀ m, pderiv 2 (cLo m) * dΦ - pderiv 3 (cLo m) * nΦ = qLo * cLo m := fun m ↦ by
    have h1 := congrArg (fun R ↦ (Φhi R).coeff m) hQlo
    dsimp only [Φhi] at h1
    simp only [map_sub, map_mul, toHiLo_rename_lo] at h1
    rw [mul_comm (toHiLo loMap hiMap hlo hhi hdisj (pderiv (loMap 2) P)) (C dΦ),
      mul_comm (toHiLo loMap hiMap hlo hhi hdisj (pderiv (loMap 3) P)) (C nΦ),
      mul_comm (toHiLo loMap hiMap hlo hhi hdisj P) (C qLo)] at h1
    change (C dΦ * toHiLo loMap hiMap hlo hhi hdisj (pderiv (loMap 2) P)).coeff m -
      (C nΦ * toHiLo loMap hiMap hlo hhi hdisj (pderiv (loMap 3) P)).coeff m =
      (C qLo * toHiLo loMap hiMap hlo hhi hdisj P).coeff m at h1
    rw [coeff_C_mul, coeff_C_mul, coeff_C_mul, toHiLo_pderiv_lo, toHiLo_pderiv_lo] at h1
    linear_combination h1
  have hcLo_MA : ∀ m j, (cLo m).degreeOf j ≤ 1 := fun m j ↦ toHiLo_coeff_degreeOf_le loMap hiMap hlo hhi hdisj hMA m j
  let n2 : MvPolynomial (Fin 2) (RatF (Fin 2) K) := split4to2 nΦ
  let d2 : MvPolynomial (Fin 2) (RatF (Fin 2) K) := split4to2 dΦ
  have hn2 : n2 ≠ 0 := fun h0 ↦ hn0 (split4to2_injective (h0.trans (map_zero _).symm))
  have hd2 : d2 ≠ 0 := fun h0 ↦ hd0 (split4to2_injective (h0.trans (map_zero _).symm))
  have hcLo_wronsk : ∀ m1 m2, d2 * wronsk2 0 (split4to2 (cLo m1)) (split4to2 (cLo m2)) =
      n2 * wronsk2 1 (split4to2 (cLo m1)) (split4to2 (cLo m2)) := fun m1 m2 ↦ by
    have hrel : dΦ * (pderiv 2 (cLo m1) * cLo m2 - cLo m1 * pderiv 2 (cLo m2)) =
        nΦ * (pderiv 3 (cLo m1) * cLo m2 - cLo m1 * pderiv 3 (cLo m2)) := by
      linear_combination cLo m2 * hcLo_V m1 - cLo m1 * hcLo_V m2
    have h2 := congrArg split4to2 hrel
    unfold wronsk2; simp only [map_mul, map_sub, split4to2_pderiv2, split4to2_pderiv3] at h2 ⊢
    exact h2
  have hrankLo := fin_family_rank_le_two hn2 hd2 (fun m ↦ split4to2 (cLo m))
    (fun m ↦ ⟨le_trans (split4to2_degreeOf _).1 (hcLo_MA m 2), le_trans (split4to2_degreeOf _).2 (hcLo_MA m 3)⟩)
    hcLo_wronsk
  have hex_lo_basis : ∃ m0 m1 : Fin 4 →₀ ℕ,
      (∀ a b : RatF (Fin 2) K, C a * split4to2 (cLo m0) + C b * split4to2 (cLo m1) = 0 → a = 0 ∧ b = 0) ∧
      ∀ m, ∃ α β : RatF (Fin 2) K, split4to2 (cLo m) = C α * split4to2 (cLo m0) + C β * split4to2 (cLo m1) := by
    rcases hrankLo with ⟨g, hg⟩ | h2
    · exfalso
      obtain ⟨m0, hm0⟩ : ∃ m0, cLo m0 ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : Φhi P = 0 := MvPolynomial.ext _ _ fun m ↦ by rw [AddMonoidAlgebra.coeff_zero]; exact hall m
        exact hP_ne (by rw [← fromHiLo_toHiLo loMap hiMap hlo hhi hdisj P]; change fromHiLo loMap hiMap (Φhi P) = 0; rw [h0, map_zero])
      obtain ⟨α0, hα0⟩ := hg m0
      have hα0_ne : α0 ≠ 0 := fun hz ↦ by
        rw [hz, map_zero, zero_mul] at hα0
        exact hm0 (split4to2_injective (hα0.trans (map_zero _).symm))
      have hprop : ∀ m, ∃ (r s : MvPolynomial (Fin 2) K), s ≠ 0 ∧ rename ![0, 1] s * cLo m = rename ![0, 1] r * cLo m0 := fun m ↦ by
        obtain ⟨α, hα⟩ := hg m
        obtain ⟨r, s, hs0, hfrac⟩ := exists_rat_rep' (α / α0)
        refine ⟨r, s, hs0, split4to2_injective ?_⟩
        rw [map_mul, map_mul, split4to2_rename01, split4to2_rename01]
        have h1 : split4to2 (cLo m) = C (α / α0) * split4to2 (cLo m0) := by
          rw [hα, hα0, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hα0_ne]
        rw [h1, hfrac, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ (toRat_ne_zero_iff.mpr hs0)]
      choose rM sM hsM_ne hsM_eq using hprop
      let Sprod : MvPolynomial (Fin 2) K := ∏ m ∈ (Φhi P).support, sM m
      have hSprod_ne : Sprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hsM_ne m
      let Hpoly : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) :=
        ∑ m ∈ (Φhi P).support, monomial m (rename ![0, 1] ((∏ m' ∈ (Φhi P).support.erase m, sM m') * rM m))
      have hfact_hi : C (rename ![0, 1] Sprod) * Φhi P = C (cLo m0) * Hpoly := by
        refine MvPolynomial.ext _ _ fun m ↦ ?_
        rw [coeff_C_mul, coeff_C_mul]
        dsimp only [Hpoly]; rw [coeff_sum]
        by_cases hm : m ∈ (Φhi P).support
        · rw [Finset.sum_eq_single m]
          · rw [coeff_monomial, if_pos rfl, map_mul]
            have hprod_eq : Sprod = (∏ m' ∈ (Φhi P).support.erase m, sM m') * sM m := by
              rw [mul_comm]; exact (Finset.mul_prod_erase _ _ hm).symm
            rw [hprod_eq, map_mul]
            have heq := hsM_eq m; dsimp only [cLo] at heq
            calc rename ![0, 1] (∏ m' ∈ (Φhi P).support.erase m, sM m') * rename ![0, 1] (sM m) * (Φhi P).coeff m
                = rename ![0, 1] (∏ m' ∈ (Φhi P).support.erase m, sM m') * (rename ![0, 1] (sM m) * (Φhi P).coeff m) := by ring
              _ = rename ![0, 1] (∏ m' ∈ (Φhi P).support.erase m, sM m') * (rename ![0, 1] (rM m) * cLo m0) := by rw [heq]
              _ = cLo m0 * (rename ![0, 1] (∏ m' ∈ (Φhi P).support.erase m, sM m') * rename ![0, 1] (rM m)) := by ring
          · intro b _ hbm; rw [coeff_monomial, if_neg hbm]
          · intro hnm; exact absurd hm hnm
        · have hcz : (Φhi P).coeff m = 0 := notMem_support_iff.mp hm
          rw [hcz, mul_zero]; symm; rw [mul_eq_zero]; right
          exact Finset.sum_eq_zero fun b hb ↦ by rw [coeff_monomial, if_neg (show b ≠ m from fun h ↦ hm (h ▸ hb))]
      have hfact8 := congrArg (fromHiLo loMap hiMap) hfact_hi
      have hfromC : ∀ f : MvPolynomial (Fin 4) K, fromHiLo loMap hiMap (C f) = rename loMap f := fun f ↦ by
        simp [fromHiLo]
      rw [map_mul, map_mul, hfromC, hfromC, fromHiLo_toHiLo] at hfact8
      have hP_dvd : P ∣ rename loMap (cLo m0) * fromHiLo loMap hiMap Hpoly :=
        ⟨rename loMap (rename ![0, 1] Sprod), by linear_combination hfact8.symm⟩
      have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
      have hnot_lo : ¬ P ∣ rename loMap (cLo m0) := fun ⟨u, hu⟩ ↦ by
        have hu_ne : u ≠ 0 := fun h0 ↦ hm0 (by
          rw [h0, mul_zero] at hu
          exact (rename_injective loMap hlo) (hu.trans (map_zero _).symm))
        have hdeg : (rename loMap (cLo m0)).degreeOf (hiMap 0) = 0 := by
          refine degreeOf_eq_zero_of_support fun m hm' ↦ ?_
          by_contra hne
          have hv := (mem_vars_iff_mem_support _).mpr ⟨m, hm', Finsupp.mem_support_iff.mpr hne⟩
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename loMap _ hv)
          exact hdisj i 0 hi
        rw [hu, degreeOf_mul_eq hP_ne hu_ne, hP_deg1 (hiMap 0)] at hdeg; omega
      have hP_dvd_H : P ∣ fromHiLo loMap hiMap Hpoly := (hP_prime.dvd_or_dvd hP_dvd).resolve_left hnot_lo
      have hH_deg0 : (fromHiLo loMap hiMap Hpoly).degreeOf (loMap 2) = 0 := by
        dsimp only [Hpoly]; rw [map_sum]
        have hterm : ∀ m ∈ (Φhi P).support,
            (fromHiLo loMap hiMap (monomial m (rename ![0, 1] ((∏ m' ∈ (Φhi P).support.erase m, sM m') * rM m)))).degreeOf (loMap 2) = 0 := by
          intro m _
          have hvars_sub : (fromHiLo loMap hiMap (monomial m (rename ![0, 1] ((∏ m' ∈ (Φhi P).support.erase m, sM m') * rM m)))).vars ⊆
              Finset.univ.image (fun i : Fin 2 ↦ loMap (![0, 1] i)) ∪ Finset.univ.image hiMap := by
            rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
            refine subset_trans (vars_mul _ _) (Finset.union_subset_union ?_ ?_)
            · rw [hfromC, rename_rename]
              intro v hv; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
              exact Finset.mem_image.mpr ⟨i, mem_univ i, rfl⟩
            · intro v hv; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (vars_prod _ hv)
              have hXhi : fromHiLo loMap hiMap (X i ^ m i) = (X (hiMap i) : MvPolynomial (Fin 8) K) ^ m i := by
                simp [fromHiLo]
              rw [hXhi] at hi
              have hle := vars_pow (X (hiMap i) : MvPolynomial (Fin 8) K) (m i) hi
              rw [vars_X] at hle; have hveq := Finset.mem_singleton.mp hle
              exact Finset.mem_image.mpr ⟨i, mem_univ i, hveq.symm⟩
          refine degreeOf_eq_zero_of_support fun u hu' ↦ ?_
          by_contra hne
          have hv := hvars_sub ((mem_vars_iff_mem_support _).mpr ⟨u, hu', Finsupp.mem_support_iff.mpr hne⟩)
          rcases Finset.mem_union.mp hv with h1 | h2
          · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h1
            fin_cases i
            · exact absurd (hlo hi) (by decide)
            · exact absurd (hlo hi) (by decide)
          · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h2
            exact hdisj 2 i hi.symm
        refine degreeOf_eq_zero_of_support fun u hu' ↦ ?_
        by_contra hne
        have hnz : (∑ m ∈ (Φhi P).support, fromHiLo loMap hiMap (monomial m (rename ![0, 1] ((∏ m' ∈ (Φhi P).support.erase m, sM m') * rM m)))).coeff u ≠ 0 :=
          mem_support_iff.mp hu'
        rw [coeff_sum] at hnz
        obtain ⟨m, hm, hmc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        have := MvPolynomial.le_degreeOf_of_mem_support (loMap 2) (mem_support_iff.mpr hmc)
        have := hterm m hm; omega
      obtain ⟨w, hw⟩ := hP_dvd_H
      have hw_ne : w ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hw; rw [hw, mul_zero] at hfact8
        have hS_ne8 : rename loMap (rename ![0, 1] Sprod) ≠ 0 := fun hz ↦ by
          have h1 := (rename_injective loMap hlo) (hz.trans (map_zero _).symm)
          have hinj01 : Injective (![0, 1] : Fin 2 → Fin 4) := fun a b h ↦ by
            match a, b with | 0, 0 => rfl | 1, 1 => rfl | 0, 1 => simp at h | 1, 0 => simp at h
          exact hSprod_ne ((rename_injective ![0, 1] hinj01) (h1.trans (map_zero _).symm))
        exact mul_ne_zero hS_ne8 hP_ne hfact8
      rw [hw, degreeOf_mul_eq hP_ne hw_ne, hP_deg1 (loMap 2)] at hH_deg0; omega
    · exact h2
  obtain ⟨m0, m1, hlo_ind, hlo_span⟩ := hex_lo_basis
  let N0 : MvPolynomial (Fin 4) K := cLo m0
  let D0 : MvPolynomial (Fin 4) K := cLo m1
  have hN0_ne : N0 ≠ 0 := fun hz ↦ by
    have := hlo_ind 1 0 (by simp [N0, hz]); exact one_ne_zero this.1
  have hD0_ne : D0 ≠ 0 := fun hz ↦ by
    have := hlo_ind 0 1 (by simp [D0, hz]); exact one_ne_zero this.2
  have hW_rel : dΦ * (pderiv 2 N0 * D0 - N0 * pderiv 2 D0) = nΦ * (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) := by
    linear_combination D0 * hcLo_V m0 - N0 * hcLo_V m1
  have hW2_ne : pderiv 2 N0 * D0 - N0 * pderiv 2 D0 ≠ 0 := by
    intro h0
    have hW3 : pderiv 3 N0 * D0 - N0 * pderiv 3 D0 = 0 := by
      rw [h0, mul_zero] at hW_rel; exact (mul_eq_zero.mp hW_rel.symm).resolve_left hn0
    have hD2_ne : split4to2 D0 ≠ 0 := fun hz ↦ hD0_ne (split4to2_injective (hz.trans (map_zero _).symm))
    have hpd0 : pderivFrac 0 (toRat (split4to2 N0) / toRat (split4to2 D0)) = 0 := by
      rw [pderivFrac_div_toRat 0 _ _ hD2_ne, split4to2_pderiv2, split4to2_pderiv2]
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub, ← map_mul, ← map_mul, ← map_sub, h0, map_zero, toRat_zero, zero_div]
    have hpd1 : pderivFrac 1 (toRat (split4to2 N0) / toRat (split4to2 D0)) = 0 := by
      rw [pderivFrac_div_toRat 1 _ _ hD2_ne, split4to2_pderiv3, split4to2_pderiv3]
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub, ← map_mul, ← map_mul, ← map_sub, hW3, map_zero, toRat_zero, zero_div]
    obtain ⟨c, hc⟩ := exists_const_rat2 hpd0 hpd1
    have heq : split4to2 N0 = C c * split4to2 D0 := by
      apply toRat_injective
      rw [toRat_mul]; exact (div_eq_iff (toRat_ne_zero_iff.mpr hD2_ne)).mp hc
    have := hlo_ind 1 (-c) (by rw [map_one, one_mul, map_neg, heq]; ring)
    exact one_ne_zero this.1
  have hW3_ne : pderiv 3 N0 * D0 - N0 * pderiv 3 D0 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hW_rel; exact hW2_ne ((mul_eq_zero.mp hW_rel).resolve_left hd0)
  have hlo_clear : ∀ m, ∃ (s rA rB : MvPolynomial (Fin 2) K), s ≠ 0 ∧
      rename ![0, 1] s * cLo m = rename ![0, 1] rA * N0 + rename ![0, 1] rB * D0 := fun m ↦ by
    obtain ⟨α, β, hαβ⟩ := hlo_span m
    obtain ⟨na, da, hda, hfa⟩ := exists_rat_rep' α
    obtain ⟨nb, db, hdb, hfb⟩ := exists_rat_rep' β
    refine ⟨da * db, na * db, nb * da, mul_ne_zero hda hdb, split4to2_injective ?_⟩
    simp only [map_add, map_mul, split4to2_rename01, toRat_mul, C_mul]
    rw [hαβ, hfa, hfb]
    have hd1 : toRat da ≠ 0 := toRat_ne_zero_iff.mpr hda
    have hd2' : toRat db ≠ 0 := toRat_ne_zero_iff.mpr hdb
    have h1 : C (toRat da) * C (toRat db) * (C (toRat na / toRat da) * split4to2 N0 + C (toRat nb / toRat db) * split4to2 D0) =
        C (toRat da * toRat db * (toRat na / toRat da)) * split4to2 N0 +
        C (toRat da * toRat db * (toRat nb / toRat db)) * split4to2 D0 := by simp only [C_mul, mul_add, mul_assoc]
    rw [h1, show toRat da * toRat db * (toRat na / toRat da) = toRat na * toRat db by field_simp [hd1],
      show toRat da * toRat db * (toRat nb / toRat db) = toRat nb * toRat da by field_simp [hd2']]
    simp only [C_mul]
  choose sLo rALo rBLo hsLo_ne hsLo_eq using hlo_clear
  let Klo : MvPolynomial (Fin 2) K := ∏ m ∈ (Φhi P).support, sLo m
  have hKlo_ne : Klo ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hsLo_ne m
  let A_hi : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) :=
    ∑ m ∈ (Φhi P).support, monomial m (rename ![0, 1] ((∏ m' ∈ (Φhi P).support.erase m, sLo m') * rALo m))
  let B_hi : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) K) :=
    ∑ m ∈ (Φhi P).support, monomial m (rename ![0, 1] ((∏ m' ∈ (Φhi P).support.erase m, sLo m') * rBLo m))
  have hP_lo_hi : C (rename ![0, 1] Klo) * Φhi P = C N0 * A_hi + C D0 * B_hi := by
    refine MvPolynomial.ext _ _ fun m ↦ ?_
    rw [coeff_C_mul, MvPolynomial.coeff_add, coeff_C_mul, coeff_C_mul]
    dsimp only [A_hi, B_hi]; rw [coeff_sum, coeff_sum]
    by_cases hm : m ∈ (Φhi P).support
    · rw [Finset.sum_eq_single m, Finset.sum_eq_single m]
      · rw [coeff_monomial, if_pos rfl, coeff_monomial, if_pos rfl, map_mul, map_mul]
        have hprod_eq : Klo = (∏ m' ∈ (Φhi P).support.erase m, sLo m') * sLo m := by
          rw [mul_comm]; exact (Finset.mul_prod_erase _ _ hm).symm
        rw [hprod_eq, map_mul]
        have heq := hsLo_eq m; dsimp only [cLo] at heq
        calc rename ![0, 1] (∏ m' ∈ (Φhi P).support.erase m, sLo m') * rename ![0, 1] (sLo m) * (Φhi P).coeff m
            = rename ![0, 1] (∏ m' ∈ (Φhi P).support.erase m, sLo m') * (rename ![0, 1] (sLo m) * (Φhi P).coeff m) := by ring
          _ = rename ![0, 1] (∏ m' ∈ (Φhi P).support.erase m, sLo m') * (rename ![0, 1] (rALo m) * N0 + rename ![0, 1] (rBLo m) * D0) := by rw [heq]
          _ = N0 * (rename ![0, 1] (∏ m' ∈ (Φhi P).support.erase m, sLo m') * rename ![0, 1] (rALo m)) +
              D0 * (rename ![0, 1] (∏ m' ∈ (Φhi P).support.erase m, sLo m') * rename ![0, 1] (rBLo m)) := by ring
      · intro b _ hbm; rw [coeff_monomial, if_neg hbm]
      · intro hnm; exact absurd hm hnm
      · intro b _ hbm; rw [coeff_monomial, if_neg hbm]
      · intro hnm; exact absurd hm hnm
    · have hcz : (Φhi P).coeff m = 0 := notMem_support_iff.mp hm
      rw [hcz, mul_zero]; symm
      have hza : ∑ b ∈ (Φhi P).support, (monomial b (rename (![0, 1] : Fin 2 → Fin 4) ((∏ m' ∈ (Φhi P).support.erase b, sLo m') * rALo b))).coeff m = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by rw [coeff_monomial, if_neg (show b ≠ m from fun h ↦ hm (h ▸ hb))]
      have hzb : ∑ b ∈ (Φhi P).support, (monomial b (rename (![0, 1] : Fin 2 → Fin 4) ((∏ m' ∈ (Φhi P).support.erase b, sLo m') * rBLo b))).coeff m = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by rw [coeff_monomial, if_neg (show b ≠ m from fun h ↦ hm (h ▸ hb))]
      linear_combination N0 * hza + D0 * hzb
  have hfromC : ∀ f : MvPolynomial (Fin 4) K, fromHiLo loMap hiMap (C f) = rename loMap f := fun f ↦ by
    simp [fromHiLo]
  have hdeg_fromHiLo : ∀ (r : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 2) K) (k : Fin 4), (k = 2 ∨ k = 3) →
      (fromHiLo loMap hiMap (∑ m ∈ (Φhi P).support, monomial m (rename ![0, 1] (r m)))).degreeOf (loMap k) = 0 := by
    intro r k hk
    rw [map_sum]
    have hterm : ∀ m ∈ (Φhi P).support,
        (fromHiLo loMap hiMap (monomial m (rename ![0, 1] (r m)))).degreeOf (loMap k) = 0 := by
      intro m _
      have hvars_sub : (fromHiLo loMap hiMap (monomial m (rename ![0, 1] (r m)))).vars ⊆
          Finset.univ.image (fun i : Fin 2 ↦ loMap (![0, 1] i)) ∪ Finset.univ.image hiMap := by
        rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
        refine subset_trans (vars_mul _ _) (Finset.union_subset_union ?_ ?_)
        · rw [hfromC, rename_rename]
          intro v hv; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
          exact Finset.mem_image.mpr ⟨i, mem_univ i, rfl⟩
        · intro v hv; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (vars_prod _ hv)
          have hXhi : fromHiLo loMap hiMap (X i ^ m i) = (X (hiMap i) : MvPolynomial (Fin 8) K) ^ m i := by
            simp [fromHiLo]
          rw [hXhi] at hi
          have hle := vars_pow (X (hiMap i) : MvPolynomial (Fin 8) K) (m i) hi
          rw [vars_X] at hle; have hveq := Finset.mem_singleton.mp hle
          exact Finset.mem_image.mpr ⟨i, mem_univ i, hveq.symm⟩
      refine degreeOf_eq_zero_of_support fun u hu' ↦ ?_
      by_contra hne
      have hv := hvars_sub ((mem_vars_iff_mem_support _).mpr ⟨u, hu', Finsupp.mem_support_iff.mpr hne⟩)
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h1
        have hki := hlo hi
        rcases hk with rfl | rfl <;> (fin_cases i <;> simp at hki)
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h2
        exact hdisj k i hi.symm
    refine degreeOf_eq_zero_of_support fun u hu' ↦ ?_
    by_contra hne
    have hnz : (∑ m ∈ (Φhi P).support, fromHiLo loMap hiMap (monomial m (rename ![0, 1] (r m)))).coeff u ≠ 0 :=
      mem_support_iff.mp hu'
    rw [coeff_sum] at hnz
    obtain ⟨m, hm, hmc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have := MvPolynomial.le_degreeOf_of_mem_support (loMap k) (mem_support_iff.mpr hmc)
    have := hterm m hm; omega
  have hP8 := congrArg (fromHiLo loMap hiMap) hP_lo_hi
  rw [map_mul, map_add, map_mul, map_mul, hfromC, hfromC, hfromC, fromHiLo_toHiLo] at hP8
  refine ⟨N0, D0, Klo, fromHiLo loMap hiMap A_hi, fromHiLo loMap hiMap B_hi,
    hcLo_MA m0, hcLo_MA m1, hN0_ne, hD0_ne, hlo_ind, hW2_ne, hW3_ne, hW_rel, hKlo_ne,
    hdeg_fromHiLo _ 2 (Or.inl rfl), hdeg_fromHiLo _ 3 (Or.inr rfl),
    hdeg_fromHiLo _ 2 (Or.inl rfl), hdeg_fromHiLo _ 3 (Or.inr rfl), ?_⟩
  exact hP8

/-- Project a multiaffine polynomial onto the 4 `(v2, v3)`-monomial coefficients (`X_{v2} X_{v3}`,
`X_{v2}`, `X_{v3}`, `1`) using `pderiv` and `evalVarZero`. -/
private def proj23 (v2 v3 : Fin 8) (k : Fin 4) (Q : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
  match k with
  | 0 => pderiv v2 (pderiv v3 Q)
  | 1 => evalVarZero v3 (pderiv v2 Q)
  | 2 => evalVarZero v2 (pderiv v3 Q)
  | 3 => evalVarZero v2 (evalVarZero v3 Q)

private lemma proj23_add (v2 v3 : Fin 8) (k : Fin 4) (Q1 Q2 : MvPolynomial (Fin 8) K) :
    proj23 v2 v3 k (Q1 + Q2) = proj23 v2 v3 k Q1 + proj23 v2 v3 k Q2 := by
  fin_cases k <;> simp [proj23, evalVarZero, map_add]

private lemma proj23_mul_right (v2 v3 : Fin 8) (k : Fin 4) (F G : MvPolynomial (Fin 8) K)
    (hG2 : G.degreeOf v2 = 0) (hG3 : G.degreeOf v3 = 0) :
    proj23 v2 v3 k (F * G) = proj23 v2 v3 k F * G := by
  have hpG2 : pderiv v2 G = 0 := pderiv_eq_zero_of_degreeOf_zero hG2
  have hpG3 : pderiv v3 G = 0 := pderiv_eq_zero_of_degreeOf_zero hG3
  have hev_id : ∀ (v : Fin 8) (H : MvPolynomial (Fin 8) K), H.degreeOf v = 0 → evalVarZero v H = H := fun v H hH ↦ by
    unfold evalVarZero
    have hsub : H ∈ supported K (↑(Finset.univ.erase v) : Set (Fin 8)) := mem_supported.mpr fun w hw ↦ by
      simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      rintro rfl
      obtain ⟨m, hms, hmv⟩ := (mem_vars_iff_mem_support w).mp (by exact_mod_cast hw)
      have hle := MvPolynomial.le_degreeOf_of_mem_support w hms
      have hpos : 1 ≤ m w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
      omega
    rw [supported_eq_adjoin_X] at hsub
    refine Algebra.adjoin_induction (p := fun r _ ↦ aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) v 0) r = r)
      ?_ ?_ ?_ ?_ hsub
    · rintro _ ⟨w, hw, rfl⟩
      have hwv : w ≠ v := by simpa using hw
      simp [hwv]
    · intro c; simp [MvPolynomial.algebraMap_eq]
    · intro x y _ _ hx hy; rw [map_add, hx, hy]
    · intro x y _ _ hx hy; rw [map_mul, hx, hy]
  have hev_mul : ∀ (v : Fin 8) (X1 X2 : MvPolynomial (Fin 8) K),
      evalVarZero v (X1 * X2) = evalVarZero v X1 * evalVarZero v X2 := fun v X1 X2 ↦ map_mul _ X1 X2
  have hevG2 := hev_id v2 G hG2
  have hevG3 := hev_id v3 G hG3
  fin_cases k
  · dsimp only [proj23]; rw [Derivation.leibniz, hpG3, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      Derivation.leibniz, hpG2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; ring
  · dsimp only [proj23]; rw [Derivation.leibniz, hpG2, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      hev_mul, hevG3]; ring
  · dsimp only [proj23]; rw [Derivation.leibniz, hpG3, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      hev_mul, hevG2]; ring
  · dsimp only [proj23]; rw [hev_mul, hev_mul, hevG3, hevG2]

private lemma proj23_mul_left (v2 v3 : Fin 8) (k : Fin 4) (F G : MvPolynomial (Fin 8) K)
    (hF2 : F.degreeOf v2 = 0) (hF3 : F.degreeOf v3 = 0) :
    proj23 v2 v3 k (F * G) = F * proj23 v2 v3 k G := by
  rw [mul_comm, proj23_mul_right v2 v3 k G F hF2 hF3, mul_comm]

private lemma evalVarZero_monomial (v : Fin 8) (u : Fin 8 →₀ ℕ) (c : K) :
    evalVarZero v (monomial u c) = if u v = 0 then monomial u c else 0 := by
  induction u using Finsupp.induction with
  | zero =>
    simp [evalVarZero, monomial_zero', MvPolynomial.algebraMap_eq]
  | single_add w k s _ _ ih =>
    have hmul : monomial (Finsupp.single w k + s) c = X w ^ k * monomial s c := by
      rw [X_pow_eq_monomial, monomial_mul, one_mul]
    rw [hmul, evalVarZero, map_mul, map_pow, aeval_X, ← evalVarZero, ih]
    by_cases hvw : w = v
    · subst hvw
      have hk0 : k ≠ 0 := by assumption
      have hne : (Finsupp.single w k + s) w ≠ 0 := by simp [hk0]
      rw [if_neg hne, Function.update_self, zero_pow hk0, zero_mul]
    · have hu_eq : (Finsupp.single w k + s) v = s v := by simp [Finsupp.single_eq_of_ne (Ne.symm hvw)]
      rw [hu_eq, Function.update_of_ne hvw]
      by_cases hsv : s v = 0
      · rw [if_pos hsv, if_pos hsv, ← hmul]
      · rw [if_neg hsv, if_neg hsv, mul_zero]

private lemma evalVarZero_degreeOf_le (v w : Fin 8) (R : MvPolynomial (Fin 8) K) :
    (evalVarZero v R).degreeOf w ≤ R.degreeOf w := by
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  have hnz : (evalVarZero v R).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [← R.support_sum_monomial_coeff] at hnz
  simp only [evalVarZero, map_sum, coeff_sum] at hnz
  obtain ⟨u, hu, huc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  change (evalVarZero v (monomial u (R.coeff u))).coeff m ≠ 0 at huc
  rw [evalVarZero_monomial] at huc
  by_cases huv : u v = 0
  · rw [if_pos huv, coeff_monomial] at huc
    have hmu : u = m := by by_contra hne; rw [if_neg hne] at huc; exact huc rfl
    subst hmu; exact MvPolynomial.le_degreeOf_of_mem_support w hu
  · rw [if_neg huv, AddMonoidAlgebra.coeff_zero] at huc; exact absurd rfl huc

private lemma evalVarZero_degreeOf_self (v : Fin 8) (R : MvPolynomial (Fin 8) K) :
    (evalVarZero v R).degreeOf v = 0 := by
  refine degreeOf_eq_zero_of_support fun m hm ↦ ?_
  have hnz : (evalVarZero v R).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [← R.support_sum_monomial_coeff] at hnz
  simp only [evalVarZero, map_sum, coeff_sum] at hnz
  obtain ⟨u, _, huc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  change (evalVarZero v (monomial u (R.coeff u))).coeff m ≠ 0 at huc
  rw [evalVarZero_monomial] at huc
  by_cases huv : u v = 0
  · rw [if_pos huv, coeff_monomial] at huc
    have hmu : u = m := by by_contra hne; rw [if_neg hne] at huc; exact huc rfl
    subst hmu; exact huv
  · rw [if_neg huv, AddMonoidAlgebra.coeff_zero] at huc; exact absurd rfl huc

private lemma proj23_degreeOf_zero (v2 v3 w : Fin 8) (hne23 : v2 ≠ v3) (k : Fin 4)
    (Q : MvPolynomial (Fin 8) K) (hQ : Q.degreeOf w = 0) :
    (proj23 v2 v3 k Q).degreeOf w = 0 := by
  have hev_deg : ∀ (v : Fin 8) (R : MvPolynomial (Fin 8) K), R.degreeOf w = 0 → (evalVarZero v R).degreeOf w = 0 := fun v R hR ↦
    Nat.eq_zero_of_le_zero ((evalVarZero_degreeOf_le v w R).trans (le_of_eq hR))
  have hpd_deg : ∀ (v : Fin 8) (R : MvPolynomial (Fin 8) K), R.degreeOf w = 0 → (pderiv v R).degreeOf w = 0 := fun v R hR ↦
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le' v R w).trans (le_of_eq hR))
  fin_cases k
  · exact hpd_deg v2 _ (hpd_deg v3 Q hQ)
  · exact hev_deg v3 _ (hpd_deg v2 Q hQ)
  · exact hev_deg v2 _ (hpd_deg v3 Q hQ)
  · exact hev_deg v2 _ (hev_deg v3 Q hQ)

private lemma proj23_self_degreeOf_zero (v2 v3 : Fin 8) (hne23 : v2 ≠ v3) (k : Fin 4)
    (Q : MvPolynomial (Fin 8) K) (hQ2 : Q.degreeOf v2 ≤ 1) (hQ3 : Q.degreeOf v3 ≤ 1) :
    (proj23 v2 v3 k Q).degreeOf v2 = 0 ∧ (proj23 v2 v3 k Q).degreeOf v3 = 0 := by
  have hpd_self : ∀ (v : Fin 8) (R : MvPolynomial (Fin 8) K), R.degreeOf v ≤ 1 → (pderiv v R).degreeOf v = 0 := fun v R hR ↦ by
    refine degreeOf_eq_zero_of_support fun m hm ↦ ?_
    by_contra hne
    have hcoeff : (pderiv v R).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hcoeff
    have hrc : R.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hcoeff (by rw [h0, zero_mul])
    have hle := MvPolynomial.le_degreeOf_of_mem_support v (mem_support_iff.mpr hrc)
    simp at hle; omega
  have hev_le : ∀ (v u : Fin 8) (R : MvPolynomial (Fin 8) K), R.degreeOf u = 0 → (evalVarZero v R).degreeOf u = 0 := fun v u R hR ↦
    Nat.eq_zero_of_le_zero ((evalVarZero_degreeOf_le v u R).trans (le_of_eq hR))
  fin_cases k
  · exact ⟨hpd_self v2 _ (le_trans (degreeOf_pderiv_le' _ _ _) hQ2),
      Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le' _ _ _).trans (le_of_eq (hpd_self v3 Q hQ3)))⟩
  · exact ⟨hev_le v3 v2 _ (hpd_self v2 Q hQ2), evalVarZero_degreeOf_self v3 _⟩
  · exact ⟨evalVarZero_degreeOf_self v2 _, hev_le v2 v3 _ (hpd_self v3 Q hQ3)⟩
  · exact ⟨evalVarZero_degreeOf_self v2 _, hev_le v2 v3 _ (evalVarZero_degreeOf_self v3 Q)⟩

private lemma proj23_rename_lo_coeff (loMap : Fin 4 → Fin 8) (hlo : Injective loMap)
    (F : MvPolynomial (Fin 4) K) (hF2 : F.degreeOf 2 ≤ 1) (hF3 : F.degreeOf 3 ≤ 1) (k : Fin 4) :
    ∃ r : MvPolynomial (Fin 2) K,
      proj23 (loMap 2) (loMap 3) k (rename loMap F) = rename loMap (rename ![0, 1] r) ∧
      toRat r = vecOfMa2 (split4to2 F) k := by
  let v23 := toPoly22 F
  have hv23_2 : v23.degreeOf 0 ≤ 1 := by
    refine degreeOf_le_iff.mpr fun m hm ↦ ?_
    have hcoeff : (split4to2 F).coeff m ≠ 0 := by
      change (MvPolynomial.map (algebraMap (MvPolynomial (Fin 2) K) (RatF (Fin 2) K)) v23).coeff m ≠ 0
      rw [coeff_map]; exact toRat_ne_zero_iff.mpr (mem_support_iff.mp hm)
    exact le_trans (MvPolynomial.le_degreeOf_of_mem_support 0 (mem_support_iff.mpr hcoeff))
      (le_trans (split4to2_degreeOf F).1 hF2)
  have hv23_3 : v23.degreeOf 1 ≤ 1 := by
    refine degreeOf_le_iff.mpr fun m hm ↦ ?_
    have hcoeff : (split4to2 F).coeff m ≠ 0 := by
      change (MvPolynomial.map (algebraMap (MvPolynomial (Fin 2) K) (RatF (Fin 2) K)) v23).coeff m ≠ 0
      rw [coeff_map]; exact toRat_ne_zero_iff.mpr (mem_support_iff.mp hm)
    exact le_trans (MvPolynomial.le_degreeOf_of_mem_support 1 (mem_support_iff.mpr hcoeff))
      (le_trans (split4to2_degreeOf F).2 hF3)
  let c0 := v23.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let c1 := v23.coeff (Finsupp.single 0 1)
  let c2 := v23.coeff (Finsupp.single 1 1)
  let c3 := v23.coeff 0
  have hF_exp : F = rename ![0, 1] c0 * X 2 * X 3 + rename ![0, 1] c1 * X 2 + rename ![0, 1] c2 * X 3 + rename ![0, 1] c3 := by
    apply split4to2_injective
    have hma := (ma2OfVec_vecOfMa2 (le_trans (split4to2_degreeOf F).1 hF2) (le_trans (split4to2_degreeOf F).2 hF3)).symm
    have hcoef : ∀ m, (split4to2 F).coeff m = toRat (v23.coeff m) := fun m ↦ by
      change (MvPolynomial.map (algebraMap (MvPolynomial (Fin 2) K) (RatF (Fin 2) K)) v23).coeff m = _
      exact MvPolynomial.coeff_map _ v23 m
    simp only [map_add, map_mul, split4to2_rename01, split4to2_X]
    rw [hma]; dsimp only [ma2OfVec, vecOfMa2, c0, c1, c2, c3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_succ, Function.comp_apply, Matrix.vecHead, Matrix.vecTail, hcoef]
  have hren_deg0 : ∀ (r : MvPolynomial (Fin 2) K) (j : Fin 4), (j = 2 ∨ j = 3) →
      (rename loMap (rename ![0, 1] r)).degreeOf (loMap j) = 0 := fun r j hj ↦ by
    refine degreeOf_eq_zero_of_support fun m hm ↦ ?_
    by_contra hne
    have hv := (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
    rw [rename_rename] at hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ r hv)
    have hji := hlo hi
    rcases hj with rfl | rfl <;> (fin_cases i <;> simp at hji)
  have hne23 : loMap 2 ≠ loMap 3 := fun h ↦ absurd (hlo h) (by decide)
  have hrenF : rename loMap F =
      rename loMap (rename ![0, 1] c0) * (X (loMap 2) * X (loMap 3)) +
      rename loMap (rename ![0, 1] c1) * X (loMap 2) +
      rename loMap (rename ![0, 1] c2) * X (loMap 3) +
      rename loMap (rename ![0, 1] c3) * 1 := by
    rw [hF_exp]; simp only [map_add, map_mul, rename_X]; ring
  have hcoef : ∀ m, toRat (v23.coeff m) = (split4to2 F).coeff m := fun m ↦ by
    change _ = (MvPolynomial.map (algebraMap (MvPolynomial (Fin 2) K) (RatF (Fin 2) K)) v23).coeff m
    exact (MvPolynomial.coeff_map _ v23 m).symm
  rw [hrenF]
  rw [proj23_add, proj23_add, proj23_add,
    proj23_mul_left _ _ _ _ _ (hren_deg0 c0 2 (Or.inl rfl)) (hren_deg0 c0 3 (Or.inr rfl)),
    proj23_mul_left _ _ _ _ _ (hren_deg0 c1 2 (Or.inl rfl)) (hren_deg0 c1 3 (Or.inr rfl)),
    proj23_mul_left _ _ _ _ _ (hren_deg0 c2 2 (Or.inl rfl)) (hren_deg0 c2 3 (Or.inr rfl)),
    proj23_mul_left _ _ _ _ _ (hren_deg0 c3 2 (Or.inl rfl)) (hren_deg0 c3 3 (Or.inr rfl))]
  fin_cases k
  · refine ⟨c0, ?_, by simp [vecOfMa2, c0, hcoef]⟩
    simp [proj23, Derivation.leibniz, pderiv_X, pderiv_one, Pi.single_eq_of_ne hne23, Pi.single_eq_of_ne hne23.symm, smul_eq_mul]
  · refine ⟨c1, ?_, by simp [vecOfMa2, c1, hcoef]⟩
    simp [proj23, Derivation.leibniz, pderiv_X, pderiv_one, Pi.single_eq_of_ne hne23, Pi.single_eq_of_ne hne23.symm, evalVarZero, smul_eq_mul]
  · refine ⟨c2, ?_, by simp [vecOfMa2, c2, hcoef]⟩
    simp [proj23, Derivation.leibniz, pderiv_X, pderiv_one, Pi.single_eq_of_ne hne23, Pi.single_eq_of_ne hne23.symm, evalVarZero, smul_eq_mul]
  · refine ⟨c3, ?_, by simp [vecOfMa2, c3, hcoef]⟩
    simp [proj23, evalVarZero, hne23]

set_option maxHeartbeats 600000 in
/-- **Universal Bilinear Representation Theorem (`exists_bilinear_rep_of_opp_dvd`)**:
For any complementary 4+4 partition `(loMap, hiMap)` of `Fin 8` and any irreducible, full-support,
multi-affine `P : MvPolynomial (Fin 8) K` satisfying both opposite-face slope divisibilities `hLo`
and `hHi`, there exist a SINGLE multiaffine pair `(N0, D0)` on `Fin 4` and polynomials
`K0, aM, bM, cM, dM` on `midMap := ![loMap 0, loMap 1, hiMap 0, hiMap 1]` with `K0 ≠ 0`,
`aM * dM - bM * cM ≠ 0`, and
`rename midMap K0 * P = rename midMap aM * rename loMap N0 * rename hiMap N0 + ...`. -/
theorem exists_bilinear_rep_of_opp_dvd [CharZero K]
    (loMap hiMap : Fin 4 → Fin 8)
    (hlo : Injective loMap) (hhi : Injective hiMap) (hdisj : ∀ i j, loMap i ≠ hiMap j)
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    {nΦ dΦ : MvPolynomial (Fin 4) K} (hn0 : nΦ ≠ 0) (hd0 : dΦ ≠ 0)
    (hLo : P ∣ (pderiv (loMap 2) P * rename loMap dΦ - pderiv (loMap 3) P * rename loMap nΦ))
    (hHi : P ∣ (pderiv (hiMap 2) P * rename hiMap dΦ - pderiv (hiMap 3) P * rename hiMap nΦ)) :
    let midMap : Fin 4 → Fin 8 := ![loMap 0, loMap 1, hiMap 0, hiMap 1]
    ∃ (N0 D0 : MvPolynomial (Fin 4) K) (K0 aM bM cM dM : MvPolynomial (Fin 4) K),
      (∀ j : Fin 4, N0.degreeOf j ≤ 1) ∧ (∀ j : Fin 4, D0.degreeOf j ≤ 1) ∧
      N0 ≠ 0 ∧ D0 ≠ 0 ∧
      pderiv 2 N0 * D0 - N0 * pderiv 2 D0 ≠ 0 ∧
      pderiv 3 N0 * D0 - N0 * pderiv 3 D0 ≠ 0 ∧
      dΦ * (pderiv 2 N0 * D0 - N0 * pderiv 2 D0) = nΦ * (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) ∧
      K0 ≠ 0 ∧ aM * dM - bM * cM ≠ 0 ∧
      rename midMap K0 * P =
        rename midMap aM * rename loMap N0 * rename hiMap N0 +
        rename midMap bM * rename loMap N0 * rename hiMap D0 +
        rename midMap cM * rename loMap D0 * rename hiMap N0 +
        rename midMap dM * rename loMap D0 * rename hiMap D0 := by
  classical
  let midMap : Fin 4 → Fin 8 := ![loMap 0, loMap 1, hiMap 0, hiMap 1]
  let outMap : Fin 4 → Fin 8 := ![loMap 2, loMap 3, hiMap 2, hiMap 3]
  have hmid : Injective midMap := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [midMap] at h ⊢
    · exact absurd (hlo h) (by decide)
    · exact absurd h (hdisj 0 0)
    · exact absurd h (hdisj 0 1)
    · exact absurd (hlo h) (by decide)
    · exact absurd h (hdisj 1 0)
    · exact absurd h (hdisj 1 1)
    · exact absurd h.symm (hdisj 0 0)
    · exact absurd h.symm (hdisj 1 0)
    · exact absurd (hhi h) (by decide)
    · exact absurd h.symm (hdisj 0 1)
    · exact absurd h.symm (hdisj 1 1)
    · exact absurd (hhi h) (by decide)
  have hout : Injective outMap := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [outMap] at h ⊢
    · exact absurd (hlo h) (by decide)
    · exact absurd h (hdisj 2 2)
    · exact absurd h (hdisj 2 3)
    · exact absurd (hlo h) (by decide)
    · exact absurd h (hdisj 3 2)
    · exact absurd h (hdisj 3 3)
    · exact absurd h.symm (hdisj 2 2)
    · exact absurd h.symm (hdisj 3 2)
    · exact absurd (hhi h) (by decide)
    · exact absurd h.symm (hdisj 2 3)
    · exact absurd h.symm (hdisj 3 3)
    · exact absurd (hhi h) (by decide)
  have hmd : ∀ i j, midMap i ≠ outMap j := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [midMap, outMap] at h
    · exact absurd (hlo h) (by decide)
    · exact absurd (hlo h) (by decide)
    · exact hdisj 0 2 h
    · exact hdisj 0 3 h
    · exact absurd (hlo h) (by decide)
    · exact absurd (hlo h) (by decide)
    · exact hdisj 1 2 h
    · exact hdisj 1 3 h
    · exact hdisj 2 0 h.symm
    · exact hdisj 3 0 h.symm
    · exact absurd (hhi h) (by decide)
    · exact absurd (hhi h) (by decide)
    · exact hdisj 2 1 h.symm
    · exact hdisj 3 1 h.symm
    · exact absurd (hhi h) (by decide)
    · exact absurd (hhi h) (by decide)
  -- Extract rank-2 decompositions on BOTH `loMap` and `hiMap`!
  obtain ⟨N0, D0, Klo, A, B, hN0_MA, hD0_MA, hN0_ne, hD0_ne, hlo_ind, hW2_ne, hW3_ne, hW_rel,
    hKlo_ne, hA2, hA3, hB2, hB3, hPlo⟩ :=
    extract_one_side_rank2 loMap hiMap hlo hhi hdisj hirr hMA hvars hn0 hd0 hLo
  obtain ⟨N1, D1, Khi0, A1, B1, hN1_MA, hD1_MA, _, _, _, hW12_ne, hW13_ne, hW1_rel,
    hKhi0_ne, hA12, hA13, hB12, hB13, hPhi0⟩ :=
    extract_one_side_rank2 hiMap loMap hhi hlo (fun i j ↦ (hdisj j i).symm) hirr hMA hvars hn0 hd0 hHi
  -- Relate `(N1, D1)` to `(N0, D0)` via `mobius_eq_of_slope_eq`!
  have hslope01 : wronsk2 0 (split4to2 N0) (split4to2 D0) * wronsk2 1 (split4to2 N1) (split4to2 D1) =
      wronsk2 1 (split4to2 N0) (split4to2 D0) * wronsk2 0 (split4to2 N1) (split4to2 D1) := by
    have hpoly : (pderiv 2 N0 * D0 - N0 * pderiv 2 D0) * (pderiv 3 N1 * D1 - N1 * pderiv 3 D1) =
        (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) * (pderiv 2 N1 * D1 - N1 * pderiv 2 D1) := by
      have hmul : dΦ * nΦ * ((pderiv 2 N0 * D0 - N0 * pderiv 2 D0) * (pderiv 3 N1 * D1 - N1 * pderiv 3 D1) -
          (pderiv 3 N0 * D0 - N0 * pderiv 3 D0) * (pderiv 2 N1 * D1 - N1 * pderiv 2 D1)) = 0 := by
        linear_combination (nΦ * (pderiv 3 N1 * D1 - N1 * pderiv 3 D1)) * hW_rel -
          (nΦ * (pderiv 3 N0 * D0 - N0 * pderiv 3 D0)) * hW1_rel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd0 hn0))
    have h := congrArg split4to2 hpoly
    unfold wronsk2; simp only [map_mul, map_sub, split4to2_pderiv2, split4to2_pderiv3] at h ⊢; exact h
  have hwf0 : wronsk2 0 (split4to2 N0) (split4to2 D0) ≠ 0 := fun hz ↦ hW2_ne (split4to2_injective (by
    rw [map_sub, map_mul, map_mul, ← split4to2_pderiv2, ← split4to2_pderiv2, map_zero]; exact hz))
  have hwf1 : wronsk2 1 (split4to2 N0) (split4to2 D0) ≠ 0 := fun hz ↦ hW3_ne (split4to2_injective (by
    rw [map_sub, map_mul, map_mul, ← split4to2_pderiv3, ← split4to2_pderiv3, map_zero]; exact hz))
  have hwg0 : wronsk2 0 (split4to2 N1) (split4to2 D1) ≠ 0 := fun hz ↦ hW12_ne (split4to2_injective (by
    rw [map_sub, map_mul, map_mul, ← split4to2_pderiv2, ← split4to2_pderiv2, map_zero]; exact hz))
  have hwg1 : wronsk2 1 (split4to2 N1) (split4to2 D1) ≠ 0 := fun hz ↦ hW13_ne (split4to2_injective (by
    rw [map_sub, map_mul, map_mul, ← split4to2_pderiv3, ← split4to2_pderiv3, map_zero]; exact hz))
  obtain ⟨ma, mb, mc, md, _, hN1_eq, hD1_eq⟩ := mobius_eq_of_slope_eq
    (f0 := split4to2 N0) (f1 := split4to2 D0) (g0 := split4to2 N1) (g1 := split4to2 D1)
    ⟨le_trans (split4to2_degreeOf N0).1 (hN0_MA 2), le_trans (split4to2_degreeOf N0).2 (hN0_MA 3)⟩
    ⟨le_trans (split4to2_degreeOf D0).1 (hD0_MA 2), le_trans (split4to2_degreeOf D0).2 (hD0_MA 3)⟩
    ⟨le_trans (split4to2_degreeOf N1).1 (hN1_MA 2), le_trans (split4to2_degreeOf N1).2 (hN1_MA 3)⟩
    ⟨le_trans (split4to2_degreeOf D1).1 (hD1_MA 2), le_trans (split4to2_degreeOf D1).2 (hD1_MA 3)⟩
    hwf0 hwf1 hwg0 hwg1 hslope01
  -- Clear denominators of `ma, mb, mc, md` into `MvPolynomial (Fin 2) K`!
  obtain ⟨na, da, hda, hfa⟩ := exists_rat_rep' ma
  obtain ⟨nb, db, hdb, hfb⟩ := exists_rat_rep' mb
  obtain ⟨nc, dc, hdc, hfc⟩ := exists_rat_rep' mc
  obtain ⟨nd, dd, hdd, hfd⟩ := exists_rat_rep' md
  let Dmob : MvPolynomial (Fin 2) K := da * db * dc * dd
  have hDmob_ne : Dmob ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hda hdb) hdc) hdd
  let ma' := na * db * dc * dd; let mb' := nb * da * dc * dd
  let mc' := nc * da * db * dd; let md' := nd * da * db * dc
  have hN1_poly : rename ![0, 1] Dmob * N1 = rename ![0, 1] ma' * N0 + rename ![0, 1] mb' * D0 := by
    apply split4to2_injective
    simp only [map_add, map_mul, split4to2_rename01, hN1_eq, hfa, hfb]
    dsimp only [Dmob, ma', mb']
    have h1 := toRat_ne_zero_iff.mpr hda; have h2 := toRat_ne_zero_iff.mpr hdb
    simp only [toRat_mul, C_mul, mul_add]
    have hA : C (toRat da) * C (toRat db) * C (toRat dc) * C (toRat dd) * (C (toRat na / toRat da) * split4to2 N0) =
        C (toRat na) * C (toRat db) * C (toRat dc) * C (toRat dd) * split4to2 N0 := by
      simp only [← mul_assoc, ← C_mul]; congr 2; field_simp [h1]
    have hB : C (toRat da) * C (toRat db) * C (toRat dc) * C (toRat dd) * (C (toRat nb / toRat db) * split4to2 D0) =
        C (toRat nb) * C (toRat da) * C (toRat dc) * C (toRat dd) * split4to2 D0 := by
      simp only [← mul_assoc, ← C_mul]; congr 2; field_simp [h2]
    linear_combination hA + hB
  have hD1_poly : rename ![0, 1] Dmob * D1 = rename ![0, 1] mc' * N0 + rename ![0, 1] md' * D0 := by
    apply split4to2_injective
    simp only [map_add, map_mul, split4to2_rename01, hD1_eq, hfc, hfd]
    dsimp only [Dmob, mc', md']
    have h3 := toRat_ne_zero_iff.mpr hdc; have h4 := toRat_ne_zero_iff.mpr hdd
    simp only [toRat_mul, C_mul, mul_add]
    have hC : C (toRat da) * C (toRat db) * C (toRat dc) * C (toRat dd) * (C (toRat nc / toRat dc) * split4to2 N0) =
        C (toRat nc) * C (toRat da) * C (toRat db) * C (toRat dd) * split4to2 N0 := by
      simp only [← mul_assoc, ← C_mul]; congr 2; field_simp [h3]
    have hD : C (toRat da) * C (toRat db) * C (toRat dc) * C (toRat dd) * (C (toRat nd / toRat dd) * split4to2 D0) =
        C (toRat nd) * C (toRat da) * C (toRat db) * C (toRat dc) * split4to2 D0 := by
      simp only [← mul_assoc, ← C_mul]; congr 2; field_simp [h4]
    linear_combination hC + hD
  -- Rewrite the `hi`-side equation in terms of `(N0, D0)`!
  let Khi : MvPolynomial (Fin 2) K := Dmob * Khi0
  have hKhi_ne : Khi ≠ 0 := mul_ne_zero hDmob_ne hKhi0_ne
  let A' : MvPolynomial (Fin 8) K := rename hiMap (rename ![0, 1] ma') * A1 + rename hiMap (rename ![0, 1] mc') * B1
  let B' : MvPolynomial (Fin 8) K := rename hiMap (rename ![0, 1] mb') * A1 + rename hiMap (rename ![0, 1] md') * B1
  have hPhi : rename hiMap (rename ![0, 1] Khi) * P = rename hiMap N0 * A' + rename hiMap D0 * B' := by
    dsimp only [Khi, A', B']
    have h1 := congrArg (rename hiMap (rename ![0, 1] Dmob) * ·) hPhi0
    have hN1_8 := congrArg (rename hiMap) hN1_poly
    have hD1_8 := congrArg (rename hiMap) hD1_poly
    simp only [map_mul, map_add] at h1 hN1_8 hD1_8 ⊢
    linear_combination h1 + A1 * hN1_8 + B1 * hD1_8
  have hren01_deg : ∀ (emb : Fin 4 → Fin 8), Injective emb →
      ∀ (r : MvPolynomial (Fin 2) K) (j : Fin 4), (j = 2 ∨ j = 3) →
      (rename emb (rename ![0, 1] r)).degreeOf (emb j) = 0 := fun emb hemb r j hj ↦ by
    refine degreeOf_eq_zero_of_support fun m hm ↦ ?_
    by_contra hne
    have hv := (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
    rw [rename_rename] at hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ r hv)
    have hji := hemb hi
    rcases hj with rfl | rfl <;> (fin_cases i <;> simp at hji)
  have hA'hi : A'.degreeOf (hiMap 2) = 0 ∧ A'.degreeOf (hiMap 3) = 0 := by
    constructor <;> {
      dsimp only [A']
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_mul_le _ _ _).trans (by rw [hren01_deg hiMap hhi ma' _ (by omega)]; simp [hA12, hA13])
      · exact (degreeOf_mul_le _ _ _).trans (by rw [hren01_deg hiMap hhi mc' _ (by omega)]; simp [hB12, hB13]) }
  have hB'hi : B'.degreeOf (hiMap 2) = 0 ∧ B'.degreeOf (hiMap 3) = 0 := by
    constructor <;> {
      dsimp only [B']
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_mul_le _ _ _).trans (by rw [hren01_deg hiMap hhi mb' _ (by omega)]; simp [hA12, hA13])
      · exact (degreeOf_mul_le _ _ _).trans (by rw [hren01_deg hiMap hhi md' _ (by omega)]; simp [hB12, hB13]) }
  -- Step 4: 2×2 Cramer's rule using `proj23 (loMap 2) (loMap 3)`!
  -- First pick two indices `k1, k2 : Fin 4` whose 2×2 minor of `(vecOfMa2 (split4to2 N0), vecOfMa2 (split4to2 D0))` is nonzero!
  have hex_minor : ∃ k1 k2 : Fin 4,
      vecOfMa2 (split4to2 N0) k1 * vecOfMa2 (split4to2 D0) k2 -
      vecOfMa2 (split4to2 N0) k2 * vecOfMa2 (split4to2 D0) k1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hD_nz : ∃ k0 : Fin 4, vecOfMa2 (split4to2 D0) k0 ≠ 0 := by
      by_contra hz; push Not at hz
      have h0 : split4to2 D0 = 0 := by
        rw [← ma2OfVec_vecOfMa2 (le_trans (split4to2_degreeOf D0).1 (hD0_MA 2))
          (le_trans (split4to2_degreeOf D0).2 (hD0_MA 3))]
        simp [ma2OfVec, hz]
      exact hD0_ne (split4to2_injective (h0.trans (map_zero _).symm))
    obtain ⟨k0, hk0⟩ := hD_nz
    let lam := vecOfMa2 (split4to2 N0) k0 / vecOfMa2 (split4to2 D0) k0
    have hveq : ∀ k : Fin 4, vecOfMa2 (split4to2 N0) k = lam * vecOfMa2 (split4to2 D0) k := fun k ↦ by
      have h := hall k k0
      dsimp only [lam]; field_simp [hk0]; linear_combination h
    have heq : split4to2 N0 = C lam * split4to2 D0 := by
      rw [← ma2OfVec_vecOfMa2 (le_trans (split4to2_degreeOf N0).1 (hN0_MA 2))
        (le_trans (split4to2_degreeOf N0).2 (hN0_MA 3)),
        ← ma2OfVec_vecOfMa2 (le_trans (split4to2_degreeOf D0).1 (hD0_MA 2))
        (le_trans (split4to2_degreeOf D0).2 (hD0_MA 3))]
      simp only [ma2OfVec, hveq, map_mul]; ring
    exact one_ne_zero (hlo_ind 1 (-lam) (by rw [map_one, one_mul, map_neg, heq]; ring)).1
  obtain ⟨k1, k2, hminor_ne⟩ := hex_minor
  obtain ⟨n1, hn1_eq, hn1_rat⟩ := proj23_rename_lo_coeff loMap hlo N0 (hN0_MA 2) (hN0_MA 3) k1
  obtain ⟨n2', hn2_eq, hn2_rat⟩ := proj23_rename_lo_coeff loMap hlo N0 (hN0_MA 2) (hN0_MA 3) k2
  obtain ⟨d1, hd1_eq, hd1_rat⟩ := proj23_rename_lo_coeff loMap hlo D0 (hD0_MA 2) (hD0_MA 3) k1
  obtain ⟨d2', hd2_eq, hd2_rat⟩ := proj23_rename_lo_coeff loMap hlo D0 (hD0_MA 2) (hD0_MA 3) k2
  let Δ : MvPolynomial (Fin 2) K := n1 * d2' - n2' * d1
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hminor_ne (by
    rw [← hn1_rat, ← hn2_rat, ← hd1_rat, ← hd2_rat, ← toRat_mul, ← toRat_mul, ← toRat_sub]
    dsimp only [Δ] at h0; rw [h0, toRat_zero])
  -- Apply `proj23 (loMap 2) (loMap 3)` at `k1` and `k2` to `Khi * (Klo * P) = Klo * (Khi * P)`!
  have heq_both : rename loMap N0 * (rename hiMap (rename ![0, 1] Khi) * A) +
      rename loMap D0 * (rename hiMap (rename ![0, 1] Khi) * B) =
      rename hiMap N0 * (rename loMap (rename ![0, 1] Klo) * A') +
      rename hiMap D0 * (rename loMap (rename ![0, 1] Klo) * B') := by
    linear_combination rename hiMap (rename ![0, 1] Khi) * (-hPlo) + rename loMap (rename ![0, 1] Klo) * hPhi
  have hhi_deg_lo : ∀ (f : MvPolynomial (Fin 4) K) (j : Fin 4), (rename hiMap f).degreeOf (loMap j) = 0 := fun f j ↦ by
    refine degreeOf_eq_zero_of_support fun m hm ↦ ?_
    by_contra hne
    have hv := (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename hiMap f hv)
    exact hdisj j i hi.symm
  have hlo_deg_hi : ∀ (f : MvPolynomial (Fin 4) K) (j : Fin 4), (rename loMap f).degreeOf (hiMap j) = 0 := fun f j ↦ by
    refine degreeOf_eq_zero_of_support fun m hm ↦ ?_
    by_contra hne
    have hv := (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename loMap f hv)
    exact hdisj i j hi
  have hKA_deg : (rename hiMap (rename ![0, 1] Khi) * A).degreeOf (loMap 2) = 0 ∧
      (rename hiMap (rename ![0, 1] Khi) * A).degreeOf (loMap 3) = 0 :=
    ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hhi_deg_lo _ 2, hA2])),
     Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hhi_deg_lo _ 3, hA3]))⟩
  have hKB_deg : (rename hiMap (rename ![0, 1] Khi) * B).degreeOf (loMap 2) = 0 ∧
      (rename hiMap (rename ![0, 1] Khi) * B).degreeOf (loMap 3) = 0 :=
    ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hhi_deg_lo _ 2, hB2])),
     Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hhi_deg_lo _ 3, hB3]))⟩
  let u1 := proj23 (loMap 2) (loMap 3) k1 (rename loMap (rename ![0, 1] Klo) * A')
  let v1 := proj23 (loMap 2) (loMap 3) k1 (rename loMap (rename ![0, 1] Klo) * B')
  let u2 := proj23 (loMap 2) (loMap 3) k2 (rename loMap (rename ![0, 1] Klo) * A')
  let v2 := proj23 (loMap 2) (loMap 3) k2 (rename loMap (rename ![0, 1] Klo) * B')
  have hproj1 : rename loMap (rename ![0, 1] n1) * (rename hiMap (rename ![0, 1] Khi) * A) +
      rename loMap (rename ![0, 1] d1) * (rename hiMap (rename ![0, 1] Khi) * B) =
      rename hiMap N0 * u1 + rename hiMap D0 * v1 := by
    have h := congrArg (proj23 (loMap 2) (loMap 3) k1) heq_both
    rw [proj23_add, proj23_add,
      proj23_mul_right _ _ _ _ _ hKA_deg.1 hKA_deg.2,
      proj23_mul_right _ _ _ _ _ hKB_deg.1 hKB_deg.2,
      proj23_mul_left _ _ _ _ _ (hhi_deg_lo N0 2) (hhi_deg_lo N0 3),
      proj23_mul_left _ _ _ _ _ (hhi_deg_lo D0 2) (hhi_deg_lo D0 3),
      hn1_eq, hd1_eq] at h
    exact h
  have hproj2 : rename loMap (rename ![0, 1] n2') * (rename hiMap (rename ![0, 1] Khi) * A) +
      rename loMap (rename ![0, 1] d2') * (rename hiMap (rename ![0, 1] Khi) * B) =
      rename hiMap N0 * u2 + rename hiMap D0 * v2 := by
    have h := congrArg (proj23 (loMap 2) (loMap 3) k2) heq_both
    rw [proj23_add, proj23_add,
      proj23_mul_right _ _ _ _ _ hKA_deg.1 hKA_deg.2,
      proj23_mul_right _ _ _ _ _ hKB_deg.1 hKB_deg.2,
      proj23_mul_left _ _ _ _ _ (hhi_deg_lo N0 2) (hhi_deg_lo N0 3),
      proj23_mul_left _ _ _ _ _ (hhi_deg_lo D0 2) (hhi_deg_lo D0 3),
      hn2_eq, hd2_eq] at h
    exact h
  -- Note `u1, v1, u2, v2` depend ONLY on `midMap` (degree 0 in `loMap 2, loMap 3, hiMap 2, hiMap 3`)!
  -- Wait: `A'` and `B'` might have `degreeOf (loMap 2) > 1`? NO! Look at `A1, B1`:
  -- Wait: `A1, B1` were constructed as `∑ m ∈ (Φlo P).support, monomial m (rename ![0,1] ...)`, where
  -- `m` is in `(Φlo P).support` (outer `loMap`!), and `P` is multiaffine so `m j ≤ 1` for ALL `j : Fin 4`!
  -- Even simpler: `proj23_self_degreeOf_zero` ONLY needs `(Klo * A').degreeOf (loMap 2) ≤ 1`!
  -- Let's check `A1, B1` degree in `loMap 2, loMap 3` directly from `hPhi`: wait — we can ALSO read it off
  -- from `hproj1, hproj2`? Even simpler: `u1, v1, u2, v2` STILL have `degreeOf (hiMap 2) = degreeOf (hiMap 3) = 0`,
  -- AND what about `loMap 2, loMap 3`? In `proj23`, `Klo` has `deg_{lo2} = deg_{lo3} = 0`, and `A'` has `deg_{lo2} ≤ 1, deg_{lo3} ≤ 1`?
  -- WAIT: check `hMA`! In `extract_one_side_rank2`, `A_hi = ∑ m ∈ (Φhi P).support, monomial m (...)` has `m j ≤ 1`
  -- because `P` is multiaffine! Let's check `degreeOf (loMap 2) (A1) ≤ 1`!
  -- ACTUALLY: `Klo * (Khi * P) = ...` has `degreeOf (loMap 2) = 1`, `N0, D0` on `hiMap` have `degreeOf (loMap 2) = 0`,
  -- and `N0, D0` are linearly independent on `hiMap`, so `A'` and `B'` AUTOMATICALLY have `degreeOf (loMap 2) ≤ 1` and `degreeOf (loMap 3) ≤ 1`!
  have hKA'_deg_lo : ∀ (Q : MvPolynomial (Fin 8) K),
      Q.degreeOf (loMap 2) ≤ 1 ∧ Q.degreeOf (loMap 3) ≤ 1 →
      Q.degreeOf (hiMap 2) = 0 ∧ Q.degreeOf (hiMap 3) = 0 →
      ∀ k : Fin 4, ∃ r : MvPolynomial (Fin 4) K, proj23 (loMap 2) (loMap 3) k Q = rename midMap r := by
    intro Q hQlo hQhi k
    have hne23 : loMap 2 ≠ loMap 3 := fun h ↦ absurd (hlo h) (by decide)
    apply exists_rename_of_vars_subset midMap outMap hmid hout hmd
    intro j
    fin_cases j
    · exact (proj23_self_degreeOf_zero (loMap 2) (loMap 3) hne23 k Q hQlo.1 hQlo.2).1
    · exact (proj23_self_degreeOf_zero (loMap 2) (loMap 3) hne23 k Q hQlo.1 hQlo.2).2
    · exact proj23_degreeOf_zero (loMap 2) (loMap 3) (hiMap 2) hne23 k Q hQhi.1
    · exact proj23_degreeOf_zero (loMap 2) (loMap 3) (hiMap 3) hne23 k Q hQhi.2
  -- Prove `A'.degreeOf (loMap j) ≤ 1` and `B'.degreeOf (loMap j) ≤ 1` for `j = 2, 3` via `proj23 (hiMap 2) (hiMap 3)`!
  have hAB'_deg_lo : ∀ j : Fin 4, (j = 2 ∨ j = 3) →
      A'.degreeOf (loMap j) ≤ 1 ∧ B'.degreeOf (loMap j) ≤ 1 := by
    intro j hj
    obtain ⟨n1', hn1'e, hn1'r⟩ := proj23_rename_lo_coeff hiMap hhi N0 (hN0_MA 2) (hN0_MA 3) k1
    obtain ⟨n2'', hn2'e, hn2'r⟩ := proj23_rename_lo_coeff hiMap hhi N0 (hN0_MA 2) (hN0_MA 3) k2
    obtain ⟨d1', hd1'e, hd1'r⟩ := proj23_rename_lo_coeff hiMap hhi D0 (hD0_MA 2) (hD0_MA 3) k1
    obtain ⟨d2'', hd2'e, hd2'r⟩ := proj23_rename_lo_coeff hiMap hhi D0 (hD0_MA 2) (hD0_MA 3) k2
    let Δ' : MvPolynomial (Fin 2) K := n1' * d2'' - n2'' * d1'
    have hΔ'_ne : Δ' ≠ 0 := fun h0 ↦ hminor_ne (by
      rw [← hn1'r, ← hn2'r, ← hd1'r, ← hd2'r, ← toRat_mul, ← toRat_mul, ← toRat_sub]
      dsimp only [Δ'] at h0; rw [h0, toRat_zero])
    have hp1 := congrArg (proj23 (hiMap 2) (hiMap 3) k1) hPhi
    have hp2 := congrArg (proj23 (hiMap 2) (hiMap 3) k2) hPhi
    rw [proj23_add, proj23_mul_right _ _ _ _ _ hA'hi.1 hA'hi.2, proj23_mul_right _ _ _ _ _ hB'hi.1 hB'hi.2,
      proj23_mul_left _ _ _ _ _ (hren01_deg hiMap hhi Khi 2 (Or.inl rfl)) (hren01_deg hiMap hhi Khi 3 (Or.inr rfl)),
      hn1'e, hd1'e] at hp1
    rw [proj23_add, proj23_mul_right _ _ _ _ _ hA'hi.1 hA'hi.2, proj23_mul_right _ _ _ _ _ hB'hi.1 hB'hi.2,
      proj23_mul_left _ _ _ _ _ (hren01_deg hiMap hhi Khi 2 (Or.inl rfl)) (hren01_deg hiMap hhi Khi 3 (Or.inr rfl)),
      hn2'e, hd2'e] at hp2
    have hprojP_le : ∀ k, (proj23 (hiMap 2) (hiMap 3) k P).degreeOf (loMap j) ≤ 1 := fun k ↦ by
      fin_cases k
      · exact le_trans (degreeOf_pderiv_le' _ _ _) (le_trans (degreeOf_pderiv_le' _ _ _) (hMA _))
      · exact le_trans (evalVarZero_degreeOf_le _ _ _) (le_trans (degreeOf_pderiv_le' _ _ _) (hMA _))
      · exact le_trans (evalVarZero_degreeOf_le _ _ _) (le_trans (degreeOf_pderiv_le' _ _ _) (hMA _))
      · exact le_trans (evalVarZero_degreeOf_le _ _ _) (le_trans (evalVarZero_degreeOf_le _ _ _) (hMA _))
    have h01_inj : Injective (![0, 1] : Fin 2 → Fin 4) := fun a b h ↦ by
      match a, b with
      | 0, 0 => rfl | 1, 1 => rfl | 0, 1 => simp at h | 1, 0 => simp at h
    have hΔ'8_ne : rename hiMap (rename ![0, 1] Δ') ≠ 0 := fun hz ↦
      hΔ'_ne ((rename_injective (![0, 1] : Fin 2 → Fin 4) h01_inj)
        ((rename_injective hiMap hhi (hz.trans (map_zero _).symm)).trans (map_zero _).symm))
    have hA'_eq : rename hiMap (rename ![0, 1] Δ') * A' =
        rename hiMap (rename ![0, 1] (d2'' * Khi)) * proj23 (hiMap 2) (hiMap 3) k1 P -
        rename hiMap (rename ![0, 1] (d1' * Khi)) * proj23 (hiMap 2) (hiMap 3) k2 P := by
      dsimp only [Δ']; simp only [map_sub, map_mul]
      linear_combination rename hiMap (rename ![0, 1] d2'') * hp1.symm - rename hiMap (rename ![0, 1] d1') * hp2.symm
    have hB'_eq : rename hiMap (rename ![0, 1] Δ') * B' =
        rename hiMap (rename ![0, 1] (n1' * Khi)) * proj23 (hiMap 2) (hiMap 3) k2 P -
        rename hiMap (rename ![0, 1] (n2'' * Khi)) * proj23 (hiMap 2) (hiMap 3) k1 P := by
      dsimp only [Δ']; simp only [map_sub, map_mul]
      linear_combination rename hiMap (rename ![0, 1] n1') * hp2.symm - rename hiMap (rename ![0, 1] n2'') * hp1.symm
    constructor
    · by_cases hA'0 : A' = 0
      · simp [hA'0]
      · have hle : (rename hiMap (rename ![0, 1] Δ') * A').degreeOf (loMap j) ≤ 1 := by
          rw [hA'_eq]
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · exact (degreeOf_mul_le _ _ _).trans (by rw [hhi_deg_lo _ j, zero_add]; exact hprojP_le k1)
          · exact (degreeOf_mul_le _ _ _).trans (by rw [hhi_deg_lo _ j, zero_add]; exact hprojP_le k2)
        rw [degreeOf_mul_eq hΔ'8_ne hA'0, hhi_deg_lo _ j, zero_add] at hle; exact hle
    · by_cases hB'0 : B' = 0
      · simp [hB'0]
      · have hle : (rename hiMap (rename ![0, 1] Δ') * B').degreeOf (loMap j) ≤ 1 := by
          rw [hB'_eq]
          refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
          · exact (degreeOf_mul_le _ _ _).trans (by rw [hhi_deg_lo _ j, zero_add]; exact hprojP_le k2)
          · exact (degreeOf_mul_le _ _ _).trans (by rw [hhi_deg_lo _ j, zero_add]; exact hprojP_le k1)
        rw [degreeOf_mul_eq hΔ'8_ne hB'0, hhi_deg_lo _ j, zero_add] at hle; exact hle
  -- Extract `midMap` preimages of `u1, v1, u2, v2`!
  have hKA'_lo : (rename loMap (rename ![0, 1] Klo) * A').degreeOf (loMap 2) ≤ 1 ∧
      (rename loMap (rename ![0, 1] Klo) * A').degreeOf (loMap 3) ≤ 1 :=
    ⟨(degreeOf_mul_le _ _ _).trans (by rw [hren01_deg loMap hlo Klo 2 (Or.inl rfl), zero_add]; exact (hAB'_deg_lo 2 (Or.inl rfl)).1),
     (degreeOf_mul_le _ _ _).trans (by rw [hren01_deg loMap hlo Klo 3 (Or.inr rfl), zero_add]; exact (hAB'_deg_lo 3 (Or.inr rfl)).1)⟩
  have hKB'_lo : (rename loMap (rename ![0, 1] Klo) * B').degreeOf (loMap 2) ≤ 1 ∧
      (rename loMap (rename ![0, 1] Klo) * B').degreeOf (loMap 3) ≤ 1 :=
    ⟨(degreeOf_mul_le _ _ _).trans (by rw [hren01_deg loMap hlo Klo 2 (Or.inl rfl), zero_add]; exact (hAB'_deg_lo 2 (Or.inl rfl)).2),
     (degreeOf_mul_le _ _ _).trans (by rw [hren01_deg loMap hlo Klo 3 (Or.inr rfl), zero_add]; exact (hAB'_deg_lo 3 (Or.inr rfl)).2)⟩
  have hKA'_hi : (rename loMap (rename ![0, 1] Klo) * A').degreeOf (hiMap 2) = 0 ∧
      (rename loMap (rename ![0, 1] Klo) * A').degreeOf (hiMap 3) = 0 :=
    ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hlo_deg_hi _ 2, hA'hi.1])),
     Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hlo_deg_hi _ 3, hA'hi.2]))⟩
  have hKB'_hi : (rename loMap (rename ![0, 1] Klo) * B').degreeOf (hiMap 2) = 0 ∧
      (rename loMap (rename ![0, 1] Klo) * B').degreeOf (hiMap 3) = 0 :=
    ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hlo_deg_hi _ 2, hB'hi.1])),
     Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [hlo_deg_hi _ 3, hB'hi.2]))⟩
  obtain ⟨u1m, hu1m⟩ := hKA'_deg_lo _ hKA'_lo hKA'_hi k1
  obtain ⟨v1m, hv1m⟩ := hKA'_deg_lo _ hKB'_lo hKB'_hi k1
  obtain ⟨u2m, hu2m⟩ := hKA'_deg_lo _ hKA'_lo hKA'_hi k2
  obtain ⟨v2m, hv2m⟩ := hKA'_deg_lo _ hKB'_lo hKB'_hi k2
  -- Assemble `K0, aM, bM, cM, dM` on `midMap`!
  let emb01 : Fin 2 → Fin 4 := ![0, 1]
  let emb23 : Fin 2 → Fin 4 := ![2, 3]
  have hren_mid01 : ∀ r : MvPolynomial (Fin 2) K, rename loMap (rename ![0, 1] r) = rename midMap (rename emb01 r) := fun r ↦ by
    rw [rename_rename, rename_rename]
    exact congrArg (fun f ↦ rename f r) (by funext i; match i with | 0 => rfl | 1 => rfl)
  have hren_mid23 : ∀ r : MvPolynomial (Fin 2) K, rename hiMap (rename ![0, 1] r) = rename midMap (rename emb23 r) := fun r ↦ by
    rw [rename_rename, rename_rename]
    exact congrArg (fun f ↦ rename f r) (by funext i; match i with | 0 => rfl | 1 => rfl)
  let K0 : MvPolynomial (Fin 4) K := rename emb01 (Δ * Klo) * rename emb23 Khi
  let aM : MvPolynomial (Fin 4) K := rename emb01 d2' * u1m - rename emb01 d1 * u2m
  let bM : MvPolynomial (Fin 4) K := rename emb01 d2' * v1m - rename emb01 d1 * v2m
  let cM : MvPolynomial (Fin 4) K := rename emb01 n1 * u2m - rename emb01 n2' * u1m
  let dM : MvPolynomial (Fin 4) K := rename emb01 n1 * v2m - rename emb01 n2' * v1m
  have hK0_ne : K0 ≠ 0 := by
    have h01 : Injective emb01 := fun a b h ↦ by
      match a, b with | 0, 0 => rfl | 1, 1 => rfl | 0, 1 => simp [emb01] at h | 1, 0 => simp [emb01] at h
    have h23 : Injective emb23 := fun a b h ↦ by
      match a, b with | 0, 0 => rfl | 1, 1 => rfl | 0, 1 => simp [emb23] at h | 1, 0 => simp [emb23] at h
    exact mul_ne_zero
      (fun hz ↦ mul_ne_zero hΔ_ne hKlo_ne (rename_injective emb01 h01 (hz.trans (map_zero _).symm)))
      (fun hz ↦ hKhi_ne (rename_injective emb23 h23 (hz.trans (map_zero _).symm)))
  have hbilin : rename midMap K0 * P =
      rename midMap aM * rename loMap N0 * rename hiMap N0 +
      rename midMap bM * rename loMap N0 * rename hiMap D0 +
      rename midMap cM * rename loMap D0 * rename hiMap N0 +
      rename midMap dM * rename loMap D0 * rename hiMap D0 := by
    have hΔA : rename loMap (rename ![0, 1] Δ) * (rename hiMap (rename ![0, 1] Khi) * A) =
        rename midMap aM * rename hiMap N0 + rename midMap bM * rename hiMap D0 := by
      dsimp only [Δ, aM, bM]; simp only [map_sub, map_mul, ← hren_mid01, ← hu1m, ← hu2m, ← hv1m, ← hv2m]
      linear_combination rename loMap (rename ![0, 1] d2') * hproj1 - rename loMap (rename ![0, 1] d1) * hproj2
    have hΔB : rename loMap (rename ![0, 1] Δ) * (rename hiMap (rename ![0, 1] Khi) * B) =
        rename midMap cM * rename hiMap N0 + rename midMap dM * rename hiMap D0 := by
      dsimp only [Δ, cM, dM]; simp only [map_sub, map_mul, ← hren_mid01, ← hu1m, ← hu2m, ← hv1m, ← hv2m]
      linear_combination rename loMap (rename ![0, 1] n1) * hproj2 - rename loMap (rename ![0, 1] n2') * hproj1
    dsimp only [K0]; simp only [map_mul, ← hren_mid01, ← hren_mid23]
    linear_combination rename loMap (rename ![0, 1] Δ) * rename hiMap (rename ![0, 1] Khi) * hPlo +
      rename loMap N0 * hΔA + rename loMap D0 * hΔB
  -- Check `aM * dM - bM * cM ≠ 0` (otherwise `P` factors across `lo2, lo3 | hi2, hi3`, contradicting irreducibility!)
  have hdet_ne : aM * dM - bM * cM ≠ 0 := by
    intro hdet0
    have hP_ne : P ≠ 0 := hirr.ne_zero
    have hP_deg1 : ∀ v : Fin 8, P.degreeOf v = 1 := fun v ↦ by
      have hmem : v ∈ P.vars := by rw [hvars]; exact mem_univ v
      obtain ⟨m, hms, hmv⟩ := (mem_vars_iff_mem_support v).mp hmem
      have hge : 1 ≤ P.degreeOf v := le_trans (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)) (MvPolynomial.le_degreeOf_of_mem_support v hms)
      have hle := hMA v; omega
    have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hK0_8_ne : rename midMap K0 ≠ 0 := fun hz ↦ hK0_ne (rename_injective midMap hmid (hz.trans (map_zero _).symm))
    have hnot_mid : ∀ Q : MvPolynomial (Fin 8) K, (∃ j : Fin 4, Q.degreeOf (outMap j) = 0) → Q ≠ 0 → ¬ P ∣ Q := by
      rintro Q ⟨j, hj⟩ hQ0 ⟨w, hw⟩
      have hw0 : w ≠ 0 := fun hz ↦ hQ0 (by rw [hw, hz, mul_zero])
      rw [hw, degreeOf_mul_eq hP_ne hw0, hP_deg1 (outMap j)] at hj; omega
    by_cases ha0 : aM = 0
    · by_cases hb0 : bM = 0
      · -- `P ∣ rename loMap D0 * (...)`
        have hfac : rename midMap K0 * P = rename loMap D0 * (rename midMap cM * rename hiMap N0 + rename midMap dM * rename hiMap D0) := by
          rw [hbilin, ha0, hb0]; simp; ring
        have hP_dvd : P ∣ rename loMap D0 * (rename midMap cM * rename hiMap N0 + rename midMap dM * rename hiMap D0) :=
          ⟨rename midMap K0, by linear_combination hfac.symm⟩
        rcases hP_prime.dvd_or_dvd hP_dvd with h1 | h2
        · exact hnot_mid _ ⟨2, hlo_deg_hi D0 2⟩ (fun hz ↦ hD0_ne (rename_injective loMap hlo (hz.trans (map_zero _).symm))) h1
        · have hnz : rename midMap cM * rename hiMap N0 + rename midMap dM * rename hiMap D0 ≠ 0 := fun hz ↦
            mul_ne_zero hK0_8_ne hP_ne (by rw [hfac, hz, mul_zero])
          have hdeg0 : (rename midMap cM * rename hiMap N0 + rename midMap dM * rename hiMap D0).degreeOf (loMap 2) = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
            · exact (degreeOf_mul_le _ _ _).trans (by
                have h1 : (rename midMap cM).degreeOf (loMap 2) = 0 := by
                  refine degreeOf_eq_zero_of_support fun m hm ↦ ?_; by_contra hne
                  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename midMap cM ((mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩))
                  exact hmd i 0 hi
                rw [h1, hhi_deg_lo N0 2])
            · exact (degreeOf_mul_le _ _ _).trans (by
                have h1 : (rename midMap dM).degreeOf (loMap 2) = 0 := by
                  refine degreeOf_eq_zero_of_support fun m hm ↦ ?_; by_contra hne
                  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename midMap dM ((mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩))
                  exact hmd i 0 hi
                rw [h1, hhi_deg_lo D0 2])
          exact hnot_mid _ ⟨0, hdeg0⟩ hnz h2
      · have hc0 : cM = 0 := by
          rw [ha0, zero_mul, zero_sub, neg_eq_zero] at hdet0
          exact (mul_eq_zero.mp hdet0).resolve_left hb0
        have hfac : rename midMap K0 * P = rename hiMap D0 * (rename midMap bM * rename loMap N0 + rename midMap dM * rename loMap D0) := by
          rw [hbilin, ha0, hc0]; simp; ring
        have hP_dvd : P ∣ rename hiMap D0 * (rename midMap bM * rename loMap N0 + rename midMap dM * rename loMap D0) :=
          ⟨rename midMap K0, by linear_combination hfac.symm⟩
        rcases hP_prime.dvd_or_dvd hP_dvd with h1 | h2
        · exact hnot_mid _ ⟨0, hhi_deg_lo D0 2⟩ (fun hz ↦ hD0_ne (rename_injective hiMap hhi (hz.trans (map_zero _).symm))) h1
        · have hnz : rename midMap bM * rename loMap N0 + rename midMap dM * rename loMap D0 ≠ 0 := fun hz ↦
            mul_ne_zero hK0_8_ne hP_ne (by rw [hfac, hz, mul_zero])
          have hdeg0 : (rename midMap bM * rename loMap N0 + rename midMap dM * rename loMap D0).degreeOf (hiMap 2) = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
            · exact (degreeOf_mul_le _ _ _).trans (by
                have h1 : (rename midMap bM).degreeOf (hiMap 2) = 0 := by
                  refine degreeOf_eq_zero_of_support fun m hm ↦ ?_; by_contra hne
                  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename midMap bM ((mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩))
                  exact hmd i 2 hi
                rw [h1, hlo_deg_hi N0 2])
            · exact (degreeOf_mul_le _ _ _).trans (by
                have h1 : (rename midMap dM).degreeOf (hiMap 2) = 0 := by
                  refine degreeOf_eq_zero_of_support fun m hm ↦ ?_; by_contra hne
                  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename midMap dM ((mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩))
                  exact hmd i 2 hi
                rw [h1, hlo_deg_hi D0 2])
          exact hnot_mid _ ⟨2, hdeg0⟩ hnz h2
    · -- `aM ≠ 0`: `aM * K0 * P = (aM * N0(lo) + cM * D0(lo)) * (aM * N0(hi) + bM * D0(hi))`!
      have hfac : rename midMap (aM * K0) * P =
          (rename midMap aM * rename loMap N0 + rename midMap cM * rename loMap D0) *
          (rename midMap aM * rename hiMap N0 + rename midMap bM * rename hiMap D0) := by
        rw [map_mul, mul_assoc, hbilin]
        have hdet8 : rename midMap aM * rename midMap dM - rename midMap bM * rename midMap cM = 0 := by
          rw [← map_mul, ← map_mul, ← map_sub, hdet0, map_zero]
        linear_combination (rename loMap D0 * rename hiMap D0) * hdet8
      have haK_ne : rename midMap (aM * K0) ≠ 0 := fun hz ↦
        mul_ne_zero ha0 hK0_ne (rename_injective midMap hmid (hz.trans (map_zero _).symm))
      have hP_dvd : P ∣ (rename midMap aM * rename loMap N0 + rename midMap cM * rename loMap D0) *
          (rename midMap aM * rename hiMap N0 + rename midMap bM * rename hiMap D0) :=
        ⟨rename midMap (aM * K0), by linear_combination hfac.symm⟩
      have hprod_ne : (rename midMap aM * rename loMap N0 + rename midMap cM * rename loMap D0) *
          (rename midMap aM * rename hiMap N0 + rename midMap bM * rename hiMap D0) ≠ 0 := by
        rw [← hfac]; exact mul_ne_zero haK_ne hP_ne
      rcases hP_prime.dvd_or_dvd hP_dvd with h1 | h2
      · have hdeg0 : (rename midMap aM * rename loMap N0 + rename midMap cM * rename loMap D0).degreeOf (hiMap 2) = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
          · exact (degreeOf_mul_le _ _ _).trans (by
              have hm : (rename midMap aM).degreeOf (hiMap 2) = 0 := by
                refine degreeOf_eq_zero_of_support fun m hm' ↦ ?_; by_contra hne
                obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename midMap aM ((mem_vars_iff_mem_support _).mpr ⟨m, hm', Finsupp.mem_support_iff.mpr hne⟩))
                exact hmd i 2 hi
              rw [hm, hlo_deg_hi N0 2])
          · exact (degreeOf_mul_le _ _ _).trans (by
              have hm : (rename midMap cM).degreeOf (hiMap 2) = 0 := by
                refine degreeOf_eq_zero_of_support fun m hm' ↦ ?_; by_contra hne
                obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename midMap cM ((mem_vars_iff_mem_support _).mpr ⟨m, hm', Finsupp.mem_support_iff.mpr hne⟩))
                exact hmd i 2 hi
              rw [hm, hlo_deg_hi D0 2])
        exact hnot_mid _ ⟨2, hdeg0⟩ (left_ne_zero_of_mul hprod_ne) h1
      · have hdeg0 : (rename midMap aM * rename hiMap N0 + rename midMap bM * rename hiMap D0).degreeOf (loMap 2) = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
          · exact (degreeOf_mul_le _ _ _).trans (by
              have hm : (rename midMap aM).degreeOf (loMap 2) = 0 := by
                refine degreeOf_eq_zero_of_support fun m hm' ↦ ?_; by_contra hne
                obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename midMap aM ((mem_vars_iff_mem_support _).mpr ⟨m, hm', Finsupp.mem_support_iff.mpr hne⟩))
                exact hmd i 0 hi
              rw [hm, hhi_deg_lo N0 2])
          · exact (degreeOf_mul_le _ _ _).trans (by
              have hm : (rename midMap bM).degreeOf (loMap 2) = 0 := by
                refine degreeOf_eq_zero_of_support fun m hm' ↦ ?_; by_contra hne
                obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename midMap bM ((mem_vars_iff_mem_support _).mpr ⟨m, hm', Finsupp.mem_support_iff.mpr hne⟩))
                exact hmd i 0 hi
              rw [hm, hhi_deg_lo D0 2])
        exact hnot_mid _ ⟨0, hdeg0⟩ (right_ne_zero_of_mul hprod_ne) h2
  exact ⟨N0, D0, K0, aM, bM, cM, dM, hN0_MA, hD0_MA, hN0_ne, hD0_ne, hW2_ne, hW3_ne, hW_rel,
    hK0_ne, hdet_ne, hbilin⟩

end BilinearRep

end

end IntegrableSystems.CubeType.O2DirectPhase3
