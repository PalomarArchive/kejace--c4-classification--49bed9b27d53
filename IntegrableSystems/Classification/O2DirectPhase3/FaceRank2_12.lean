/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2_12Mobius

/-!
# O2 Direct-Proof Phase 3 — `Face12RankLE2 P → O2TriRankLE2 P`
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open MvPolynomial IntegrableSystems.CubeType.O2Direct IntegrableSystems.CubeType.O2DirectPhase2

section

variable {K : Type*} [Field K]

private lemma pderivFrac_sq_12 {n : ℕ} (u : Fin n) (f : RatF (Fin n) K) :
    pderivFrac u (f ^ 2) = 2 * f * pderivFrac u f := by
  rw [sq, pderivFrac_mul]; ring

private lemma pderivFrac_pow4_12 {n : ℕ} (u : Fin n) (f : RatF (Fin n) K) (h : pderivFrac u f = 0) :
    pderivFrac u (f ^ 4) = 0 := by
  rw [show f ^ 4 = (f ^ 2) ^ 2 by ring, pderivFrac_sq_12, pderivFrac_sq_12, h]; ring

private lemma mob_div_eq_12 {F : Type*} [Field F] (a b c d m n : F) (hn : n ≠ 0) :
    (a * (m / n) + b) / (c * (m / n) + d) = (a * m + b * n) / (c * m + d * n) := by
  field_simp [hn]

private lemma mob_den_eq_zero_12 {F : Type*} [Field F] (c d m n : F) (hn : n ≠ 0) (hz : c * m + d * n = 0) :
    c * (m / n) + d = 0 := by
  field_simp [hn]; linear_combination hz

private lemma face12_ratio_cancel_12 {F : Type*} [Field F]
    (dt den n0 cr l1 l2 l01 l02 jp0 jp3 : F)
    (hdt : dt ≠ 0) (hden : den ≠ 0) (hn0 : n0 ≠ 0) (hcr : cr ≠ 0) (hl01 : l01 ≠ 0) (hl02 : l02 ≠ 0) (hjp3 : jp3 ≠ 0) :
    (dt * (-(cr ^ 2) * l1 * l2 * jp0 / n0 ^ 2) / den ^ 2) /
      (dt * (-(cr ^ 2) * l01 * l02 * jp3 / n0 ^ 2) / den ^ 2) =
      l1 * l2 / (l01 * l02) * (jp0 / jp3) := by
  field_simp [hdt, hden, hn0, hcr, hl01, hl02, hjp3]

private lemma quad_coeff_zero_12 [CharZero K] {n : ℕ} (u : Fin n) (Q2 Q1 Q0 x : RatF (Fin n) K)
    (hQ2 : pderivFrac u Q2 = 0) (hQ1 : pderivFrac u Q1 = 0) (hQ0 : pderivFrac u Q0 = 0)
    (hx : pderivFrac u x ≠ 0) (hquad : Q2 * x ^ 2 + Q1 * x + Q0 = 0) : Q2 = 0 := by
  have hpd2 : pderivFrac u (2 : RatF (Fin n) K) = 0 := by
    rw [← one_add_one_eq_two, pderivFrac_add, pderivFrac_one, add_zero]
  have hlin : 2 * Q2 * x + Q1 = 0 := by
    have h1 := congrArg (pderivFrac u) hquad
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_sq_12, hQ2, hQ1, hQ0] at h1
    have hfac : (2 * Q2 * x + Q1) * pderivFrac u x = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hfac).resolve_right hx
  have h2 := congrArg (pderivFrac u) hlin
  rw [pderivFrac_zero, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, hpd2, hQ2, hQ1] at h2
  have hfac : 2 * Q2 * pderivFrac u x = 0 := by linear_combination h2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hx)).resolve_left two_ne_zero

private lemma quad_expand_12 {F : Type*} [Field F]
    (cr j4 j10 α r' s' p' q' Mlo0 Nlo0 Mhi0 Nhi0 x : F)
    (h : (r' * (-(cr ^ 2) * j4 * x + Mlo0) + s' * (cr ^ 2 * x + Nlo0)) *
          (-(cr ^ 2) * j10 * α * x + Mhi0) -
        (p' * (-(cr ^ 2) * j4 * x + Mlo0) + q' * (cr ^ 2 * x + Nlo0)) *
          (cr ^ 2 * α * x + Nhi0) = 0) :
    (α * cr ^ 4 * (r' * j4 * j10 - s' * j10 + p' * j4 - q')) * x ^ 2 +
    ((r' * (-(cr ^ 2) * j4) + s' * cr ^ 2) * Mhi0 +
      (r' * Mlo0 + s' * Nlo0) * (-(cr ^ 2) * j10 * α) -
      (p' * (-(cr ^ 2) * j4) + q' * cr ^ 2) * Nhi0 -
      (p' * Mlo0 + q' * Nlo0) * (cr ^ 2 * α)) * x +
    ((r' * Mlo0 + s' * Nlo0) * Mhi0 - (p' * Mlo0 + q' * Nlo0) * Nhi0) = 0 := by
  linear_combination h

private lemma bilin_kill_12 {n : ℕ} (u4 u10 : Fin n) (r' s' p' q' : K)
    (j4 j10 jp4 jp10 : RatF (Fin n) K)
    (hdet' : p' * s' - q' * r' ≠ 0)
    (hjp4 : jp4 ≠ 0) (hjp10 : jp10 ≠ 0)
    (h10_4 : pderivFrac u10 j4 = 0) (h10_10 : pderivFrac u10 j10 = jp10)
    (h4_4 : pderivFrac u4 j4 = jp4)
    (hbilin : algebraMap K (RatF (Fin n) K) r' * j4 * j10 - algebraMap K _ s' * j10 +
      algebraMap K _ p' * j4 - algebraMap K _ q' = 0) : False := by
  have h10 := congrArg (pderivFrac u10) hbilin
  rw [pderivFrac_zero, pderivFrac_sub, pderivFrac_add, pderivFrac_sub,
    pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
    pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_C, h10_4, h10_10] at h10
  have hlin4 : algebraMap K (RatF (Fin n) K) r' * j4 - algebraMap K _ s' = 0 := by
    have hfac : (algebraMap K (RatF (Fin n) K) r' * j4 - algebraMap K _ s') * jp10 = 0 := by
      linear_combination h10
    exact (mul_eq_zero.mp hfac).resolve_right hjp10
  have h4 := congrArg (pderivFrac u4) hlin4
  rw [pderivFrac_zero, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_C, h4_4] at h4
  simp only [zero_mul, zero_add, sub_zero] at h4
  have hr'0 : r' = 0 :=
    (algebraMap K (RatF (Fin n) K)).injective (((mul_eq_zero.mp h4).resolve_right hjp4).trans (map_zero _).symm)
  rw [hr'0, map_zero, zero_mul, zero_sub, neg_eq_zero] at hlin4
  have hs'0 : s' = 0 := (algebraMap K (RatF (Fin n) K)).injective (hlin4.trans (map_zero _).symm)
  exact hdet' (by rw [hr'0, hs'0]; ring)

set_option maxHeartbeats 600000 in
/-- **Case 2b Subcase `k = -1, c ≠ 0`**: from `face12_schwarzian_mobius`, `a/b = T(W)` for a
constant Möbius map `T` (`W = M_0 / N_0`). Then `(I4)` gives `J_15 = α * J_12 + β` affine in `J_12`
(`∂_5 α = ∂_5 β = 0`), and differentiating `cube 7` (`W(hi 7) = M'(W(lo 7))`) TWICE wrt `u = 5`
forces `r' * J_4 * J_10 - s' * J_10 + p' * J_4 - q' = 0` → `r' = s' = 0`, contradicting `det M' ≠ 0`! -/
private theorem face12_case2b_kill_km1 [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hrel : IsRelPrime a b)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face12LoMap a * (C p * rename face12HiMap b - C r * rename face12HiMap a) -
             rename face12LoMap b * (C s * rename face12HiMap a - C q * rename face12HiMap b)))
    {jp jq : Polynomial K} {c d : K}
    (hc0 : c ≠ 0) (hjp0 : jp ≠ 0) (hjq0 : jq ≠ 0) (hjp_d : jp.derivative * jq - jp * jq.derivative ≠ 0)
    (hq_eq : slope4 1 a b = algebraMap K _ (-1 : K) *
      ((evalJ4' jp jq 2 + algebraMap K _ c * evalJ4' jp jq 3 + algebraMap K _ d) /
       (evalJ4' jp jq 0 + algebraMap K _ c * evalJ4' jp jq 1 + algebraMap K _ d)) *
      (evalJp4' jp jq 1 / evalJp4' jp jq 3))
    (hr_eq : slope4 2 a b = algebraMap K _ (-1 : K) *
      ((evalJ4' jp jq 1 + algebraMap K _ c * evalJ4' jp jq 3 + algebraMap K _ d) /
       (evalJ4' jp jq 0 + algebraMap K _ c * evalJ4' jp jq 2 + algebraMap K _ d)) *
      (evalJp4' jp jq 2 / evalJp4' jp jq 3)) : False := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨hN0_ne, A0, B0, C0, D0, hdet0, hden0, hΦ_W⟩ :=
    face12_schwarzian_mobius ha hb ha0 hb0 hrel hpd_all hc0 hjp0 hjq0 hjp_d hq_eq hr_eq
  let J := evalJ4' jp jq
  let Jp := evalJp4' jp jq
  let cr4 : RatF (Fin 4) K := algebraMap K _ c
  let dr4 : RatF (Fin 4) K := algebraMap K _ d
  let M0 : RatF (Fin 4) K := -(cr4 ^ 2) * J 0 * J 3 + cr4 ^ 2 * J 1 * J 2 + (1 - cr4) * dr4 * J 0 + cr4 * dr4 * (J 1 + J 2) + dr4 ^ 2
  let N0 : RatF (Fin 4) K := cr4 ^ 2 * J 3 + cr4 * (J 1 + J 2) + J 0 + (cr4 + 1) * dr4
  let W : RatF (Fin 4) K := M0 / N0
  have hJp_ne4 : ∀ t : Fin 4, Jp t ≠ 0 := fun t ↦
    evalUnivar_ne_zero_of_pderivFrac (u := t)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero)
      hjp_d (pow_ne_zero 2 hjq0)
  have hJ_pd4 : ∀ t : Fin 4, pderivFrac t (J t) = Jp t := fun t ↦ by
    dsimp only [J, Jp, evalJ4', evalJp4']
    rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one]
  have hJ_pd_ne4 : ∀ s t : Fin 4, s ≠ t → pderivFrac s (J t) = 0 := fun s t hst ↦ by
    dsimp only [J, evalJ4']; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hst.symm, toRat_zero, mul_zero]
  have hpd_cr4 : ∀ u, pderivFrac u cr4 = 0 := fun u ↦ pderivFrac_C u c
  have hpd_dr4 : ∀ u, pderivFrac u dr4 = 0 := fun u ↦ pderivFrac_C u d
  have hlin01_ne : J 0 + cr4 * J 1 + dr4 ≠ 0 := fun h0 ↦ by
    have h := congrArg (pderivFrac 0) h0
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cr4, hpd_dr4, hJ_pd4 0, hJ_pd_ne4 0 1 (by decide)] at h
    simp only [zero_mul, mul_zero, add_zero] at h; exact hJp_ne4 0 h
  have hlin02_ne : J 0 + cr4 * J 2 + dr4 ≠ 0 := fun h0 ↦ by
    have h := congrArg (pderivFrac 0) h0
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cr4, hpd_dr4, hJ_pd4 0, hJ_pd_ne4 0 2 (by decide)] at h
    simp only [zero_mul, mul_zero, add_zero] at h; exact hJp_ne4 0 h
  -- Compute `slope4 0 a b = (J1+c*J3+d)*(J2+c*J3+d)/((J0+c*J1+d)*(J0+c*J2+d)) * (Jp 0 / Jp 3)` from `hΦ_W`!
  have hp_eq : slope4 0 a b =
      (J 1 + cr4 * J 3 + dr4) * (J 2 + cr4 * J 3 + dr4) /
        ((J 0 + cr4 * J 1 + dr4) * (J 0 + cr4 * J 2 + dr4)) * (Jp 0 / Jp 3) := by
    rw [slope4_eq_pderivFrac_div hb0 0, hΦ_W]
    have hpd_mob : ∀ j : Fin 4,
        pderivFrac j ((algebraMap K _ A0 * W + algebraMap K _ B0) / (algebraMap K _ C0 * W + algebraMap K _ D0)) =
          algebraMap K _ (A0 * D0 - B0 * C0) * pderivFrac j W / (algebraMap K _ C0 * W + algebraMap K _ D0) ^ 2 := fun j ↦ by
      rw [pderivFrac_div, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
        pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_C, map_sub, map_mul, map_mul]; ring
    rw [hpd_mob 0, hpd_mob 3]
    have hW0 : pderivFrac 0 W = -(cr4 ^ 2) * (J 1 + cr4 * J 3 + dr4) * (J 2 + cr4 * J 3 + dr4) * Jp 0 / N0 ^ 2 := by
      dsimp only [W, M0, N0]
      simp only [pderivFrac_div, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg,
        pderivFrac_sq_12, pderivFrac_one, hpd_cr4, hpd_dr4, hJ_pd4 0,
        hJ_pd_ne4 0 1 (by decide), hJ_pd_ne4 0 2 (by decide), hJ_pd_ne4 0 3 (by decide)]
      ring
    have hW3 : pderivFrac 3 W = -(cr4 ^ 2) * (J 0 + cr4 * J 1 + dr4) * (J 0 + cr4 * J 2 + dr4) * Jp 3 / N0 ^ 2 := by
      dsimp only [W, M0, N0]
      simp only [pderivFrac_div, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg,
        pderivFrac_sq_12, pderivFrac_one, hpd_cr4, hpd_dr4, hJ_pd4 3,
        hJ_pd_ne4 3 0 (by decide), hJ_pd_ne4 3 1 (by decide), hJ_pd_ne4 3 2 (by decide)]
      ring
    rw [hW0, hW3]
    have hcr4_ne : cr4 ≠ 0 := (map_ne_zero _).mpr hc0
    have hdet0' : algebraMap K (RatF (Fin 4) K) (A0 * D0 - B0 * C0) ≠ 0 := (map_ne_zero _).mpr hdet0
    exact face12_ratio_cancel_12 _ _ _ _ _ _ _ _ _ _ hdet0' hden0 hN0_ne hcr4_ne hlin01_ne hlin02_ne (hJp_ne4 3)
  -- Evaluate on the 4-cube!
  let Jv : Fin 16 → RatF (Fin 11) K := fun v ↦ evalUnivar jp jq (solCoord P v)
  let Jpv : Fin 16 → RatF (Fin 11) K := fun v ↦
    evalUnivar (jp.derivative * jq - jp * jq.derivative) (jq ^ 2) (solCoord P v)
  let cr : RatF (Fin 11) K := algebraMap K _ c
  let dr : RatF (Fin 11) K := algebraMap K _ d
  have hcr_ne : cr ≠ 0 := (map_ne_zero _).mpr hc0
  have hJp_ne11 : ∀ v : Fin 16, Jpv v ≠ 0 := fun v ↦
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec
      hjp_d (pow_ne_zero 2 hjq0)
  have hpd_cr : ∀ u, pderivFrac u cr = 0 := fun u ↦ pderivFrac_C u c
  have hpd_dr : ∀ u, pderivFrac u dr = 0 := fun u ↦ pderivFrac_C u d
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinj_hi : ∀ c : Fin 8, Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (face12HiMap j))).toRingHom :=
    fun c ↦ aeval_cube_hi_injective hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) hy7_0 c
  -- Step 1: `(I4)` gives `A_15 * Jv 15 + B_12 * Jv 12 + C_0 = 0` where `A_15, B_12, C_0` are FREE of `u = 5`!
  let A15 : RatF (Fin 11) K := cr * (2 * Jv 10 * Jv 7 * cr - 2 * Jv 10 * Jv 9 * cr -
    Jv 13 * Jv 4 * cr - Jv 13 * Jv 9 * cr ^ 2 - Jv 13 * cr * dr +
    Jv 14 * Jv 4 * cr + Jv 14 * Jv 7 * cr ^ 2 + Jv 14 * cr * dr +
    Jv 4 * Jv 7 - Jv 4 * Jv 9 + Jv 7 * cr * dr + Jv 7 * dr - Jv 9 * cr * dr - Jv 9 * dr)
  let B12 : RatF (Fin 11) K := cr * (-Jv 10 * Jv 13 * cr + Jv 10 * Jv 14 * cr + Jv 10 * Jv 7 - Jv 10 * Jv 9 -
    2 * Jv 13 * Jv 4 - Jv 13 * Jv 9 * cr - 2 * Jv 13 * dr + 2 * Jv 14 * Jv 4 + Jv 14 * Jv 7 * cr +
    2 * Jv 14 * dr + Jv 7 * dr - Jv 9 * dr)
  let C0_14 : RatF (Fin 11) K :=
    -Jv 10 * Jv 13 * Jv 9 * cr - Jv 10 * Jv 13 * cr * dr + Jv 10 * Jv 14 * Jv 7 * cr + Jv 10 * Jv 14 * cr * dr +
    2 * Jv 10 * Jv 7 * cr * dr - 2 * Jv 10 * Jv 9 * cr * dr - Jv 13 * Jv 4 * Jv 9 - Jv 13 * Jv 4 * cr * dr -
    Jv 13 * Jv 4 * dr - Jv 13 * Jv 9 * cr ^ 2 * dr - Jv 13 * Jv 9 * dr - Jv 13 * cr * dr ^ 2 - Jv 13 * dr ^ 2 +
    Jv 14 * Jv 4 * Jv 7 + Jv 14 * Jv 4 * cr * dr + Jv 14 * Jv 4 * dr + Jv 14 * Jv 7 * cr ^ 2 * dr +
    Jv 14 * Jv 7 * dr + Jv 14 * cr * dr ^ 2 + Jv 14 * dr ^ 2 + Jv 4 * Jv 7 * dr - Jv 4 * Jv 9 * dr +
    Jv 7 * cr * dr ^ 2 + Jv 7 * dr ^ 2 - Jv 9 * cr * dr ^ 2 - Jv 9 * dr ^ 2
  have hI4_aff : A15 * Jv 15 + B12 * Jv 12 + C0_14 = 0 := by
    obtain ⟨-, -, -, hI4⟩ := face12_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP
    dsimp only at hI4
    have hev_p : ∀ c : Fin 8, slopeP a b (fun j ↦ cubeRestrict P c (face12HiMap j)) =
        (Jv (cubeVertex c (face12HiMap 1)) + cr * Jv (cubeVertex c (face12HiMap 3)) + dr) *
        (Jv (cubeVertex c (face12HiMap 2)) + cr * Jv (cubeVertex c (face12HiMap 3)) + dr) /
        ((Jv (cubeVertex c (face12HiMap 0)) + cr * Jv (cubeVertex c (face12HiMap 1)) + dr) *
         (Jv (cubeVertex c (face12HiMap 0)) + cr * Jv (cubeVertex c (face12HiMap 2)) + dr)) *
        (Jpv (cubeVertex c (face12HiMap 0)) / Jpv (cubeVertex c (face12HiMap 3))) := fun c ↦ by
      dsimp only [slopeP]; rw [← liftEval4to11_slope4 _ (hinj_hi c), hp_eq]
      dsimp only [J, Jp, evalJ4', evalJp4', cr4, dr4, Jv, Jpv, cr, dr]
      simp only [map_mul, map_div₀, map_add, AlgHom.commutes, liftEval4to11_evalUnivar, cubeRestrict]
    have hev_q : ∀ c : Fin 8, slopeQ a b (fun j ↦ cubeRestrict P c (face12HiMap j)) =
        -((Jv (cubeVertex c (face12HiMap 2)) + cr * Jv (cubeVertex c (face12HiMap 3)) + dr) /
          (Jv (cubeVertex c (face12HiMap 0)) + cr * Jv (cubeVertex c (face12HiMap 1)) + dr)) *
        (Jpv (cubeVertex c (face12HiMap 1)) / Jpv (cubeVertex c (face12HiMap 3))) := fun c ↦ by
      dsimp only [slopeQ]; rw [← liftEval4to11_slope4 _ (hinj_hi c), hq_eq]
      dsimp only [J, Jp, evalJ4', evalJp4', Jv, Jpv, cr, dr]
      simp only [map_mul, map_div₀, map_add, map_neg, map_one, AlgHom.commutes, liftEval4to11_evalUnivar, cubeRestrict]; ring
    have hev_r : ∀ c : Fin 8, slopeR a b (fun j ↦ cubeRestrict P c (face12HiMap j)) =
        -((Jv (cubeVertex c (face12HiMap 1)) + cr * Jv (cubeVertex c (face12HiMap 3)) + dr) /
          (Jv (cubeVertex c (face12HiMap 0)) + cr * Jv (cubeVertex c (face12HiMap 2)) + dr)) *
        (Jpv (cubeVertex c (face12HiMap 2)) / Jpv (cubeVertex c (face12HiMap 3))) := fun c ↦ by
      dsimp only [slopeR]; rw [← liftEval4to11_slope4 _ (hinj_hi c), hr_eq]
      dsimp only [J, Jp, evalJ4', evalJp4', Jv, Jpv, cr, dr]
      simp only [map_mul, map_div₀, map_add, map_neg, map_one, AlgHom.commutes, liftEval4to11_evalUnivar, cubeRestrict]; ring
    rw [hev_q 4, hev_q 5, hev_r 4, hev_r 5, hev_p 1, hev_p 2, hev_p 3] at hI4
    have hlin_ne11 : ∀ c : Fin 8,
        (Jv (cubeVertex c (face12HiMap 0)) + cr * Jv (cubeVertex c (face12HiMap 1)) + dr) ≠ 0 ∧
        (Jv (cubeVertex c (face12HiMap 0)) + cr * Jv (cubeVertex c (face12HiMap 2)) + dr) ≠ 0 := fun c ↦ by
      constructor
      · intro h0; apply hlin01_ne; refine liftEval4to11_injective _ (hinj_hi c) ?_
        dsimp only [J, evalJ4', cr4, dr4]; simp only [map_add, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, map_zero]
        exact h0
      · intro h0; apply hlin02_ne; refine liftEval4to11_injective _ (hinj_hi c) ?_
        dsimp only [J, evalJ4', cr4, dr4]; simp only [map_add, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, map_zero]
        exact h0
    have h47 : Jv 4 + cr * Jv 7 + dr ≠ 0 := by
      have h := (hlin_ne11 1).1
      rw [show cubeVertex 1 (face12HiMap 0) = 4 from by decide, show cubeVertex 1 (face12HiMap 1) = 7 from by decide] at h; exact h
    have h49 : Jv 4 + cr * Jv 9 + dr ≠ 0 := by
      have h := (hlin_ne11 1).2
      rw [show cubeVertex 1 (face12HiMap 0) = 4 from by decide, show cubeVertex 1 (face12HiMap 2) = 9 from by decide] at h; exact h
    have h410 : Jv 4 + cr * Jv 10 + dr ≠ 0 := by
      have h := (hlin_ne11 2).2
      rw [show cubeVertex 2 (face12HiMap 0) = 4 from by decide, show cubeVertex 2 (face12HiMap 2) = 10 from by decide] at h; exact h
    have h712 : Jv 7 + cr * Jv 12 + dr ≠ 0 := by
      have h := (hlin_ne11 4).1
      rw [show cubeVertex 4 (face12HiMap 0) = 7 from by decide, show cubeVertex 4 (face12HiMap 1) = 12 from by decide] at h; exact h
    have h713 : Jv 7 + cr * Jv 13 + dr ≠ 0 := by
      have h := (hlin_ne11 4).2
      rw [show cubeVertex 4 (face12HiMap 0) = 7 from by decide, show cubeVertex 4 (face12HiMap 2) = 13 from by decide] at h; exact h
    have h912 : Jv 9 + cr * Jv 12 + dr ≠ 0 := by
      have h := (hlin_ne11 5).1
      rw [show cubeVertex 5 (face12HiMap 0) = 9 from by decide, show cubeVertex 5 (face12HiMap 1) = 12 from by decide] at h; exact h
    have h914 : Jv 9 + cr * Jv 14 + dr ≠ 0 := by
      have h := (hlin_ne11 5).2
      rw [show cubeVertex 5 (face12HiMap 0) = 9 from by decide, show cubeVertex 5 (face12HiMap 2) = 14 from by decide] at h; exact h
    rw [show cubeVertex 4 (face12HiMap 0) = 7 from by decide, show cubeVertex 4 (face12HiMap 1) = 12 from by decide,
      show cubeVertex 4 (face12HiMap 2) = 13 from by decide, show cubeVertex 4 (face12HiMap 3) = 15 from by decide,
      show cubeVertex 5 (face12HiMap 0) = 9 from by decide, show cubeVertex 5 (face12HiMap 1) = 12 from by decide,
      show cubeVertex 5 (face12HiMap 2) = 14 from by decide, show cubeVertex 5 (face12HiMap 3) = 15 from by decide,
      show cubeVertex 1 (face12HiMap 0) = 4 from by decide, show cubeVertex 1 (face12HiMap 1) = 7 from by decide,
      show cubeVertex 1 (face12HiMap 2) = 9 from by decide, show cubeVertex 1 (face12HiMap 3) = 12 from by decide,
      show cubeVertex 2 (face12HiMap 0) = 4 from by decide, show cubeVertex 2 (face12HiMap 1) = 7 from by decide,
      show cubeVertex 2 (face12HiMap 2) = 10 from by decide, show cubeVertex 2 (face12HiMap 3) = 13 from by decide,
      show cubeVertex 3 (face12HiMap 0) = 4 from by decide, show cubeVertex 3 (face12HiMap 1) = 9 from by decide,
      show cubeVertex 3 (face12HiMap 2) = 10 from by decide, show cubeVertex 3 (face12HiMap 3) = 14 from by decide] at hI4
    have halg : ∀ (c' d' j4 j7 j9 j10 j12 j13 j14 j15 jp4 jp12 jp13 jp14 jp15 : RatF (Fin 11) K),
        j4 + c' * j7 + d' ≠ 0 → j4 + c' * j9 + d' ≠ 0 → j4 + c' * j10 + d' ≠ 0 →
        j7 + c' * j12 + d' ≠ 0 → j7 + c' * j13 + d' ≠ 0 → j9 + c' * j12 + d' ≠ 0 → j9 + c' * j14 + d' ≠ 0 →
        jp4 ≠ 0 → jp12 ≠ 0 → jp13 ≠ 0 → jp14 ≠ 0 → jp15 ≠ 0 →
        (-((j13 + c' * j15 + d') / (j7 + c' * j12 + d')) * (jp12 / jp15) -
          -((j14 + c' * j15 + d') / (j9 + c' * j12 + d')) * (jp12 / jp15)) *
          ((j7 + c' * j12 + d') * (j9 + c' * j12 + d') / ((j4 + c' * j7 + d') * (j4 + c' * j9 + d')) * (jp4 / jp12)) +
        -((j12 + c' * j15 + d') / (j7 + c' * j13 + d')) * (jp13 / jp15) *
          ((j7 + c' * j13 + d') * (j10 + c' * j13 + d') / ((j4 + c' * j7 + d') * (j4 + c' * j10 + d')) * (jp4 / jp13)) -
        -((j12 + c' * j15 + d') / (j9 + c' * j14 + d')) * (jp14 / jp15) *
          ((j9 + c' * j14 + d') * (j10 + c' * j14 + d') / ((j4 + c' * j9 + d') * (j4 + c' * j10 + d')) * (jp4 / jp14)) = 0 →
        (c' * (2 * j10 * j7 * c' - 2 * j10 * j9 * c' - j13 * j4 * c' - j13 * j9 * c' ^ 2 - j13 * c' * d' +
          j14 * j4 * c' + j14 * j7 * c' ^ 2 + j14 * c' * d' + j4 * j7 - j4 * j9 + j7 * c' * d' + j7 * d' - j9 * c' * d' - j9 * d')) * j15 +
        (c' * (-j10 * j13 * c' + j10 * j14 * c' + j10 * j7 - j10 * j9 - 2 * j13 * j4 - j13 * j9 * c' - 2 * j13 * d' +
          2 * j14 * j4 + j14 * j7 * c' + 2 * j14 * d' + j7 * d' - j9 * d')) * j12 +
        (-j10 * j13 * j9 * c' - j10 * j13 * c' * d' + j10 * j14 * j7 * c' + j10 * j14 * c' * d' +
          2 * j10 * j7 * c' * d' - 2 * j10 * j9 * c' * d' - j13 * j4 * j9 - j13 * j4 * c' * d' -
          j13 * j4 * d' - j13 * j9 * c' ^ 2 * d' - j13 * j9 * d' - j13 * c' * d' ^ 2 - j13 * d' ^ 2 +
          j14 * j4 * j7 + j14 * j4 * c' * d' + j14 * j4 * d' + j14 * j7 * c' ^ 2 * d' +
          j14 * j7 * d' + j14 * c' * d' ^ 2 + j14 * d' ^ 2 + j4 * j7 * d' - j4 * j9 * d' +
          j7 * c' * d' ^ 2 + j7 * d' ^ 2 - j9 * c' * d' ^ 2 - j9 * d' ^ 2) = 0 := by
      intro c' d' j4 j7 j9 j10 j12 j13 j14 j15 jp4 jp12 jp13 jp14 jp15 h1 h2 h3 h4 h5 h6 h7 hp4 hp12 hp13 hp14 hp15 h
      have hsimp : (-(j13 + c' * j15 + d') * (j9 + c' * j12 + d') + (j14 + c' * j15 + d') * (j7 + c' * j12 + d')) /
            ((j4 + c' * j7 + d') * (j4 + c' * j9 + d')) +
          (-(j12 + c' * j15 + d') * (j10 + c' * j13 + d')) / ((j4 + c' * j7 + d') * (j4 + c' * j10 + d')) -
          (-(j12 + c' * j15 + d') * (j10 + c' * j14 + d')) / ((j4 + c' * j9 + d') * (j4 + c' * j10 + d')) = 0 := by
        have hmul : (jp4 / jp15) *
            ((-(j13 + c' * j15 + d') * (j9 + c' * j12 + d') + (j14 + c' * j15 + d') * (j7 + c' * j12 + d')) /
              ((j4 + c' * j7 + d') * (j4 + c' * j9 + d')) +
            (-(j12 + c' * j15 + d') * (j10 + c' * j13 + d')) / ((j4 + c' * j7 + d') * (j4 + c' * j10 + d')) -
            (-(j12 + c' * j15 + d') * (j10 + c' * j14 + d')) / ((j4 + c' * j9 + d') * (j4 + c' * j10 + d'))) = 0 := by
          rw [← h]
          have ht1 : (-((j13 + c' * j15 + d') / (j7 + c' * j12 + d')) * (jp12 / jp15) -
              -((j14 + c' * j15 + d') / (j9 + c' * j12 + d')) * (jp12 / jp15)) *
              ((j7 + c' * j12 + d') * (j9 + c' * j12 + d') / ((j4 + c' * j7 + d') * (j4 + c' * j9 + d')) * (jp4 / jp12)) =
              (jp4 / jp15) * ((-(j13 + c' * j15 + d') * (j9 + c' * j12 + d') + (j14 + c' * j15 + d') * (j7 + c' * j12 + d')) /
                ((j4 + c' * j7 + d') * (j4 + c' * j9 + d'))) := by
            field_simp [h1, h2, h4, h6, hp12, hp15]; ring
          have ht2 : -((j12 + c' * j15 + d') / (j7 + c' * j13 + d')) * (jp13 / jp15) *
              ((j7 + c' * j13 + d') * (j10 + c' * j13 + d') / ((j4 + c' * j7 + d') * (j4 + c' * j10 + d')) * (jp4 / jp13)) =
              (jp4 / jp15) * ((-(j12 + c' * j15 + d') * (j10 + c' * j13 + d')) / ((j4 + c' * j7 + d') * (j4 + c' * j10 + d'))) := by
            field_simp [h1, h3, h5, hp13, hp15]
          have ht3 : -((j12 + c' * j15 + d') / (j9 + c' * j14 + d')) * (jp14 / jp15) *
              ((j9 + c' * j14 + d') * (j10 + c' * j14 + d') / ((j4 + c' * j9 + d') * (j4 + c' * j10 + d')) * (jp4 / jp14)) =
              (jp4 / jp15) * ((-(j12 + c' * j15 + d') * (j10 + c' * j14 + d')) / ((j4 + c' * j9 + d') * (j4 + c' * j10 + d'))) := by
            field_simp [h2, h3, h7, hp14, hp15]
          rw [ht1, ht2, ht3]; ring
        exact (mul_eq_zero.mp hmul).resolve_left (div_ne_zero hp4 hp15)
      field_simp [h1, h2, h3] at hsimp
      linear_combination hsimp
    exact halg cr dr (Jv 4) (Jv 7) (Jv 9) (Jv 10) (Jv 12) (Jv 13) (Jv 14) (Jv 15)
      (Jpv 4) (Jpv 12) (Jpv 13) (Jpv 14) (Jpv 15)
      h47 h49 h410 h712 h713 h912 h914 (hJp_ne11 4) (hJp_ne11 12) (hJp_ne11 13) (hJp_ne11 14) (hJp_ne11 15) hI4
  -- Check `A15 ≠ 0` (differentiate wrt `u = 1`, which moves ONLY `Jv 13`!) and `u = 5` kills `A15, B12, C0_14`!
  have h5_J : ∀ v ∈ ({4, 7, 9, 10, 13, 14} : Finset (Fin 16)), pderivFrac 5 (Jv v) = 0 := fun v hv ↦ by
    dsimp only [Jv]; rw [pderivFrac_evalUnivar]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have h13 : pderivFrac 5 (solCoord P 13) = 0 := pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by intro s hs; revert s hs; decide)
    have h14 : pderivFrac 5 (solCoord P 14) = 0 := pderivFrac_solCoord_lower_eq_zero hreg 5 3 (by intro s hs; revert s hs; decide)
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(face12_pderiv_init 5 4 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face12_pderiv_init 5 7 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face12_pderiv_init 5 9 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face12_pderiv_init 5 10 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [h13, mul_zero]
    · rw [h14, mul_zero]
  have hA15_ne : A15 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (pderivFrac 1) h0
    have h1_J : ∀ v ∈ ({4, 7, 9, 10, 14} : Finset (Fin 16)), pderivFrac 1 (Jv v) = 0 := fun v hv ↦ by
      dsimp only [Jv]; rw [pderivFrac_evalUnivar]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have h14 : pderivFrac 1 (solCoord P 14) = 0 := pderivFrac_solCoord_lower_eq_zero hreg 1 3 (by intro s hs; revert s hs; decide)
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · rw [(face12_pderiv_init 1 4 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face12_pderiv_init 1 7 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face12_pderiv_init 1 9 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face12_pderiv_init 1 10 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [h14, mul_zero]
    have hpd2 : ∀ u : Fin 11, pderivFrac u (2 : RatF (Fin 11) K) = 0 := fun u ↦ by
      rw [← one_add_one_eq_two, pderivFrac_add, pderivFrac_one, add_zero]
    dsimp only [A15] at h1
    simp only [pderivFrac_zero, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_sq_12,
      pderivFrac_C, hpd2, hpd_cr, hpd_dr, h1_J 4 (by decide), h1_J 7 (by decide), h1_J 9 (by decide),
      h1_J 10 (by decide), h1_J 14 (by decide)] at h1
    have hfac : -(cr ^ 2) * (Jv 4 + cr * Jv 9 + dr) * pderivFrac 1 (Jv 13) = 0 := by linear_combination h1
    have h1_13_ne : pderivFrac 1 (Jv 13) ≠ 0 := by
      dsimp only [Jv]; rw [pderivFrac_evalUnivar]
      exact mul_ne_zero (hJp_ne11 13) (pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 1) (by decide))
    have h49_ne : Jv 4 + cr * Jv 9 + dr ≠ 0 := fun hz ↦ hlin02_ne (liftEval4to11_injective _ (hinj_hi 1) (by
      dsimp only [J, evalJ4', cr4, dr4]; simp only [map_add, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, map_zero]; exact hz))
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hcr_ne)) h49_ne) h1_13_ne hfac
  let α : RatF (Fin 11) K := -B12 / A15
  let β : RatF (Fin 11) K := -C0_14 / A15
  have hJ15_aff : Jv 15 = α * Jv 12 + β := by
    dsimp only [α, β]
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hA15_ne]
    linear_combination hI4_aff
  have hpd2_11 : ∀ u : Fin 11, pderivFrac u (2 : RatF (Fin 11) K) = 0 := fun u ↦ by
    rw [← one_add_one_eq_two, pderivFrac_add, pderivFrac_one, add_zero]
  have h5_A15 : pderivFrac 5 A15 = 0 := by
    dsimp only [A15]
    simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_sq_12,
      hpd2_11, hpd_cr, hpd_dr, h5_J 4 (by decide), h5_J 7 (by decide),
      h5_J 9 (by decide), h5_J 10 (by decide), h5_J 13 (by decide), h5_J 14 (by decide)]; ring
  have h5_B12 : pderivFrac 5 B12 = 0 := by
    dsimp only [B12]
    simp only [pderivFrac_neg, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_sq_12,
      hpd2_11, hpd_cr, hpd_dr, h5_J 4 (by decide), h5_J 7 (by decide),
      h5_J 9 (by decide), h5_J 10 (by decide), h5_J 13 (by decide), h5_J 14 (by decide)]; ring
  have h5_C0 : pderivFrac 5 C0_14 = 0 := by
    dsimp only [C0_14]
    simp only [pderivFrac_neg, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_sq_12,
      hpd2_11, hpd_cr, hpd_dr, h5_J 4 (by decide), h5_J 7 (by decide),
      h5_J 9 (by decide), h5_J 10 (by decide), h5_J 13 (by decide), h5_J 14 (by decide)]; ring
  have h5_α : pderivFrac 5 α = 0 := by
    dsimp only [α]; rw [pderivFrac_div, pderivFrac_neg, h5_B12, h5_A15]; ring
  have h5_β : pderivFrac 5 β = 0 := by
    dsimp only [β]; rw [pderivFrac_div, pderivFrac_neg, h5_C0, h5_A15]; ring
  have h5_12_ne : pderivFrac 5 (Jv 12) ≠ 0 := by
    dsimp only [Jv]; rw [pderivFrac_evalUnivar]
    exact mul_ne_zero (hJp_ne11 12) (pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 1 (s := 4) (by decide))
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have h5_15 : pderivFrac 5 (Jv 15) = 0 := by rw [hJ15_aff, h0, zero_mul, zero_add, h5_β]
    dsimp only [Jv] at h5_15; rw [pderivFrac_evalUnivar] at h5_15
    have h5_y15 := (mul_eq_zero.mp h5_15).resolve_left (hJp_ne11 15)
    -- Contradicts `cube 7`!
    have h0 := congrArg (pderivFrac 5) (aeval_cubeRestrict_eq_zero hMA hGA 7)
    rw [pderivFrac_zero, pderivFrac_aeval, Fin.sum_univ_eight] at h0
    rw [show cubeRestrict P 7 0 = solCoord P 4 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 7 1 = solCoord P 7 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 7 2 = solCoord P 9 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 7 3 = solCoord P 10 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 7 4 = solCoord P 12 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 7 5 = solCoord P 13 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 7 6 = solCoord P 14 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 7 7 = solCoord P 15 from congrArg (solCoord P) (by decide)] at h0
    have h13 : pderivFrac 5 (solCoord P 13) = 0 := pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by intro s hs; revert s hs; decide)
    have h14 : pderivFrac 5 (solCoord P 14) = 0 := pderivFrac_solCoord_lower_eq_zero hreg 5 3 (by intro s hs; revert s hs; decide)
    rw [(face12_pderiv_init 5 4 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 5 7 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 5 9 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 5 10 (by decide)).trans (if_neg (by decide)), h13, h14, h5_y15] at h0
    simp only [mul_zero, zero_add, add_zero] at h0
    exact mul_ne_zero (gradP_ne_zero hirr hMA hvars hGA 7 4)
      (pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 1 (s := 4) (by decide)) h0
  -- Step 2: Plug `hΦ_W` into `cube 7`: `(r' * M_lo + s' * N_lo) * M_hi = (p' * M_lo + q' * N_lo) * N_hi`!
  -- Conjugate Möbius matrix `M' := T⁻¹ * M_P * T` has `p' * s' - q' * r' = (A0*D0 - B0*C0)^2 * (p*s - q*r) ≠ 0`!
  let p' : K := D0 * (p * A0 + q * C0) - B0 * (r * A0 + s * C0)
  let q' : K := D0 * (p * B0 + q * D0) - B0 * (r * B0 + s * D0)
  let r' : K := -C0 * (p * A0 + q * C0) + A0 * (r * A0 + s * C0)
  let s' : K := -C0 * (p * B0 + q * D0) + A0 * (r * B0 + s * D0)
  have hdet' : p' * s' - q' * r' ≠ 0 := by
    have hfac : p' * s' - q' * r' = (A0 * D0 - B0 * C0) ^ 2 * (p * s - q * r) := by dsimp only [p', q', r', s']; ring
    rw [hfac]; exact mul_ne_zero (pow_ne_zero 2 hdet0) hdet
  let Mlo : RatF (Fin 11) K := -(cr ^ 2) * Jv 4 * Jv 12 + cr ^ 2 * Jv 7 * Jv 9 + (1 - cr) * dr * Jv 4 + cr * dr * (Jv 7 + Jv 9) + dr ^ 2
  let Nlo : RatF (Fin 11) K := cr ^ 2 * Jv 12 + cr * (Jv 7 + Jv 9) + Jv 4 + (cr + 1) * dr
  let Mhi : RatF (Fin 11) K := -(cr ^ 2) * Jv 10 * Jv 15 + cr ^ 2 * Jv 13 * Jv 14 + (1 - cr) * dr * Jv 10 + cr * dr * (Jv 13 + Jv 14) + dr ^ 2
  let Nhi : RatF (Fin 11) K := cr ^ 2 * Jv 15 + cr * (Jv 13 + Jv 14) + Jv 10 + (cr + 1) * dr
  have hcube7_W : (algebraMap K _ r' * Mlo + algebraMap K _ s' * Nlo) * Mhi -
      (algebraMap K _ p' * Mlo + algebraMap K _ q' * Nlo) * Nhi = 0 := by
    have hprops7 := face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 7
    have hinjL7 := aeval_cube_lo_injective hirr hMA hvars hreg 7 (emb := face12LoMap) (by decide) (by decide)
    have hΦ_lo : aeval (fun j ↦ cubeRestrict P 7 (face12LoMap j)) a /
        aeval (fun j ↦ cubeRestrict P 7 (face12LoMap j)) b =
        (algebraMap K _ A0 * Mlo + algebraMap K _ B0 * Nlo) /
        (algebraMap K _ C0 * Mlo + algebraMap K _ D0 * Nlo) := by
      have h := congrArg (liftEval4to11 (fun j ↦ cubeRestrict P 7 (face12LoMap j)) hinjL7) hΦ_W
      rw [map_div₀, liftEval4to11_toRat, liftEval4to11_toRat] at h
      simp only [map_div₀, map_add, map_mul, map_sub, map_neg, map_pow, map_one, AlgHom.commutes,
        evalJ4', liftEval4to11_evalUnivar] at h
      rw [show cubeRestrict P 7 (face12LoMap 0) = solCoord P 4 from congrArg (solCoord P) (by decide),
        show cubeRestrict P 7 (face12LoMap 1) = solCoord P 7 from congrArg (solCoord P) (by decide),
        show cubeRestrict P 7 (face12LoMap 2) = solCoord P 9 from congrArg (solCoord P) (by decide),
        show cubeRestrict P 7 (face12LoMap 3) = solCoord P 12 from congrArg (solCoord P) (by decide)] at h
      have hNlo_ne : Nlo ≠ 0 := fun hz ↦ hN0_ne (liftEval4to11_injective _ hinjL7 (by
        dsimp only [N0, J, evalJ4', cr4, dr4]
        simp only [map_add, map_mul, map_pow, map_one, AlgHom.commutes, liftEval4to11_evalUnivar, map_zero]
        rw [show cubeRestrict P 7 (face12LoMap 0) = solCoord P 4 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12LoMap 1) = solCoord P 7 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12LoMap 2) = solCoord P 9 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12LoMap 3) = solCoord P 12 from congrArg (solCoord P) (by decide)]; exact hz))
      rw [h]; exact mob_div_eq_12 _ _ _ _ Mlo Nlo hNlo_ne
    have hΦ_hi : aeval (fun j ↦ cubeRestrict P 7 (face12HiMap j)) a /
        aeval (fun j ↦ cubeRestrict P 7 (face12HiMap j)) b =
        (algebraMap K _ A0 * Mhi + algebraMap K _ B0 * Nhi) /
        (algebraMap K _ C0 * Mhi + algebraMap K _ D0 * Nhi) := by
      have h := congrArg (liftEval4to11 (fun j ↦ cubeRestrict P 7 (face12HiMap j)) (hinj_hi 7)) hΦ_W
      rw [map_div₀, liftEval4to11_toRat, liftEval4to11_toRat] at h
      simp only [map_div₀, map_add, map_mul, map_sub, map_neg, map_pow, map_one, AlgHom.commutes,
        evalJ4', liftEval4to11_evalUnivar] at h
      rw [show cubeRestrict P 7 (face12HiMap 0) = solCoord P 10 from congrArg (solCoord P) (by decide),
        show cubeRestrict P 7 (face12HiMap 1) = solCoord P 13 from congrArg (solCoord P) (by decide),
        show cubeRestrict P 7 (face12HiMap 2) = solCoord P 14 from congrArg (solCoord P) (by decide),
        show cubeRestrict P 7 (face12HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide)] at h
      have hNhi_ne : Nhi ≠ 0 := fun hz ↦ hN0_ne (liftEval4to11_injective _ (hinj_hi 7) (by
        dsimp only [N0, J, evalJ4', cr4, dr4]
        simp only [map_add, map_mul, map_pow, map_one, AlgHom.commutes, liftEval4to11_evalUnivar, map_zero]
        rw [show cubeRestrict P 7 (face12HiMap 0) = solCoord P 10 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12HiMap 1) = solCoord P 13 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12HiMap 2) = solCoord P 14 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide)]; exact hz))
      rw [h]; exact mob_div_eq_12 _ _ _ _ Mhi Nhi hNhi_ne
    have hmob := hprops7.2.2.2.2
    rw [hΦ_hi, hΦ_lo] at hmob
    have hden_lo : algebraMap K (RatF (Fin 11) K) C0 * Mlo + algebraMap K _ D0 * Nlo ≠ 0 := fun hz ↦ hden0
      (liftEval4to11_injective _ hinjL7 (by
        have hNlo_ne : Nlo ≠ 0 := fun h0 ↦ hN0_ne (liftEval4to11_injective _ hinjL7 (by
          dsimp only [N0, J, evalJ4', cr4, dr4]
          simp only [map_add, map_mul, map_pow, map_one, AlgHom.commutes, liftEval4to11_evalUnivar, map_zero]
          rw [show cubeRestrict P 7 (face12LoMap 0) = solCoord P 4 from congrArg (solCoord P) (by decide),
            show cubeRestrict P 7 (face12LoMap 1) = solCoord P 7 from congrArg (solCoord P) (by decide),
            show cubeRestrict P 7 (face12LoMap 2) = solCoord P 9 from congrArg (solCoord P) (by decide),
            show cubeRestrict P 7 (face12LoMap 3) = solCoord P 12 from congrArg (solCoord P) (by decide)]; exact h0))
        simp only [map_add, map_mul, map_div₀, map_sub, map_neg, map_pow, map_one, AlgHom.commutes,
          evalJ4', liftEval4to11_evalUnivar, map_zero]
        rw [show cubeRestrict P 7 (face12LoMap 0) = solCoord P 4 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12LoMap 1) = solCoord P 7 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12LoMap 2) = solCoord P 9 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12LoMap 3) = solCoord P 12 from congrArg (solCoord P) (by decide)]
        exact mob_den_eq_zero_12 _ _ Mlo Nlo hNlo_ne hz))
    have hden_hi : algebraMap K (RatF (Fin 11) K) C0 * Mhi + algebraMap K _ D0 * Nhi ≠ 0 := fun hz ↦ hden0
      (liftEval4to11_injective _ (hinj_hi 7) (by
        have hNhi_ne : Nhi ≠ 0 := fun h0 ↦ hN0_ne (liftEval4to11_injective _ (hinj_hi 7) (by
          dsimp only [N0, J, evalJ4', cr4, dr4]
          simp only [map_add, map_mul, map_pow, map_one, AlgHom.commutes, liftEval4to11_evalUnivar, map_zero]
          rw [show cubeRestrict P 7 (face12HiMap 0) = solCoord P 10 from congrArg (solCoord P) (by decide),
            show cubeRestrict P 7 (face12HiMap 1) = solCoord P 13 from congrArg (solCoord P) (by decide),
            show cubeRestrict P 7 (face12HiMap 2) = solCoord P 14 from congrArg (solCoord P) (by decide),
            show cubeRestrict P 7 (face12HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide)]; exact h0))
        simp only [map_add, map_mul, map_div₀, map_sub, map_neg, map_pow, map_one, AlgHom.commutes,
          evalJ4', liftEval4to11_evalUnivar, map_zero]
        rw [show cubeRestrict P 7 (face12HiMap 0) = solCoord P 10 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12HiMap 1) = solCoord P 13 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12HiMap 2) = solCoord P 14 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 7 (face12HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide)]
        exact mob_den_eq_zero_12 _ _ Mhi Nhi hNhi_ne hz))
    have hden_mob : algebraMap K (RatF (Fin 11) K) r *
        ((algebraMap K _ A0 * Mlo + algebraMap K _ B0 * Nlo) / (algebraMap K _ C0 * Mlo + algebraMap K _ D0 * Nlo)) +
        algebraMap K _ s ≠ 0 := by rw [← hΦ_lo]; exact hprops7.2.2.2.1
    have halg : ∀ (a0 b0 c0 d0 p0 q0 r0 s0 ml nl mh nh : RatF (Fin 11) K),
        a0 * d0 - b0 * c0 ≠ 0 → c0 * ml + d0 * nl ≠ 0 → c0 * mh + d0 * nh ≠ 0 →
        r0 * ((a0 * ml + b0 * nl) / (c0 * ml + d0 * nl)) + s0 ≠ 0 →
        (a0 * mh + b0 * nh) / (c0 * mh + d0 * nh) =
          (p0 * ((a0 * ml + b0 * nl) / (c0 * ml + d0 * nl)) + q0) /
          (r0 * ((a0 * ml + b0 * nl) / (c0 * ml + d0 * nl)) + s0) →
        ((-c0 * (p0 * a0 + q0 * c0) + a0 * (r0 * a0 + s0 * c0)) * ml +
         (-c0 * (p0 * b0 + q0 * d0) + a0 * (r0 * b0 + s0 * d0)) * nl) * mh -
        ((d0 * (p0 * a0 + q0 * c0) - b0 * (r0 * a0 + s0 * c0)) * ml +
         (d0 * (p0 * b0 + q0 * d0) - b0 * (r0 * b0 + s0 * d0)) * nl) * nh = 0 := by
      intro a0 b0 c0 d0 p0 q0 r0 s0 ml nl mh nh _ hdl hdh hdm h
      have hdm' : r0 * (a0 * ml + b0 * nl) + s0 * (c0 * ml + d0 * nl) ≠ 0 := fun hz ↦
        hdm (mob_den_eq_zero_12 r0 s0 (a0 * ml + b0 * nl) (c0 * ml + d0 * nl) hdl hz)
      rw [mob_div_eq_12 p0 q0 r0 s0 (a0 * ml + b0 * nl) (c0 * ml + d0 * nl) hdl,
        div_eq_div_iff hdh hdm'] at h
      linear_combination h
    have hdet0' : algebraMap K (RatF (Fin 11) K) A0 * algebraMap K _ D0 -
        algebraMap K _ B0 * algebraMap K _ C0 ≠ 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]; exact (map_ne_zero _).mpr hdet0
    have hres := halg (algebraMap K _ A0) (algebraMap K _ B0) (algebraMap K _ C0) (algebraMap K _ D0)
      (algebraMap K _ p) (algebraMap K _ q) (algebraMap K _ r) (algebraMap K _ s)
      Mlo Nlo Mhi Nhi hdet0' hden_lo hden_hi hden_mob hmob
    dsimp only [p', q', r', s']
    simp only [map_sub, map_add, map_mul, map_neg]
    exact hres
  -- Step 3: Substitute `Jv 15 = α * Jv 12 + β` into `hcube7_W` and differentiate TWICE wrt `u = 5`!
  -- Coeff of `(Jv 12)^2` is `α * cr^4 * (r' * Jv 4 * Jv 10 - s' * Jv 10 + p' * Jv 4 - q') = 0`!
  set x := Jv 12
  let Mlo0 : RatF (Fin 11) K := cr ^ 2 * Jv 7 * Jv 9 + (1 - cr) * dr * Jv 4 + cr * dr * (Jv 7 + Jv 9) + dr ^ 2
  let Nlo0 : RatF (Fin 11) K := cr * (Jv 7 + Jv 9) + Jv 4 + (cr + 1) * dr
  let Mhi0 : RatF (Fin 11) K := -(cr ^ 2) * Jv 10 * β + cr ^ 2 * Jv 13 * Jv 14 + (1 - cr) * dr * Jv 10 + cr * dr * (Jv 13 + Jv 14) + dr ^ 2
  let Nhi0 : RatF (Fin 11) K := cr ^ 2 * β + cr * (Jv 13 + Jv 14) + Jv 10 + (cr + 1) * dr
  let Q2 : RatF (Fin 11) K := α * cr ^ 4 *
    (algebraMap K _ r' * Jv 4 * Jv 10 - algebraMap K _ s' * Jv 10 + algebraMap K _ p' * Jv 4 - algebraMap K _ q')
  let Q1 : RatF (Fin 11) K :=
    (algebraMap K _ r' * (-(cr ^ 2) * Jv 4) + algebraMap K _ s' * cr ^ 2) * Mhi0 +
    (algebraMap K _ r' * Mlo0 + algebraMap K _ s' * Nlo0) * (-(cr ^ 2) * Jv 10 * α) -
    (algebraMap K _ p' * (-(cr ^ 2) * Jv 4) + algebraMap K _ q' * cr ^ 2) * Nhi0 -
    (algebraMap K _ p' * Mlo0 + algebraMap K _ q' * Nlo0) * (cr ^ 2 * α)
  let Q0 : RatF (Fin 11) K :=
    (algebraMap K _ r' * Mlo0 + algebraMap K _ s' * Nlo0) * Mhi0 -
    (algebraMap K _ p' * Mlo0 + algebraMap K _ q' * Nlo0) * Nhi0
  have hquad : Q2 * x ^ 2 + Q1 * x + Q0 = 0 := by
    have hMlo : Mlo = -(cr ^ 2) * Jv 4 * x + Mlo0 := by dsimp only [Mlo, Mlo0, x]; ring
    have hNlo : Nlo = cr ^ 2 * x + Nlo0 := by dsimp only [Nlo, Nlo0, x]; ring
    have hMhi : Mhi = -(cr ^ 2) * Jv 10 * α * x + Mhi0 := by dsimp only [Mhi, Mhi0, x]; rw [hJ15_aff]; ring
    have hNhi : Nhi = cr ^ 2 * α * x + Nhi0 := by dsimp only [Nhi, Nhi0, x]; rw [hJ15_aff]; ring
    rw [hMlo, hNlo, hMhi, hNhi] at hcube7_W
    exact quad_expand_12 cr (Jv 4) (Jv 10) α (algebraMap K _ r') (algebraMap K _ s')
      (algebraMap K _ p') (algebraMap K _ q') Mlo0 Nlo0 Mhi0 Nhi0 x hcube7_W
  have h5_Mlo0 : pderivFrac 5 Mlo0 = 0 := by
    dsimp only [Mlo0]; simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_sq_12,
      pderivFrac_one, hpd_cr, hpd_dr, h5_J 4 (by decide), h5_J 7 (by decide), h5_J 9 (by decide)]; ring
  have h5_Nlo0 : pderivFrac 5 Nlo0 = 0 := by
    dsimp only [Nlo0]; simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_one, hpd_cr, hpd_dr,
      h5_J 4 (by decide), h5_J 7 (by decide), h5_J 9 (by decide)]; ring
  have h5_Mhi0 : pderivFrac 5 Mhi0 = 0 := by
    dsimp only [Mhi0]; simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg, pderivFrac_sq_12,
      pderivFrac_one, hpd_cr, hpd_dr, h5_β, h5_J 10 (by decide), h5_J 13 (by decide), h5_J 14 (by decide)]; ring
  have h5_Nhi0 : pderivFrac 5 Nhi0 = 0 := by
    dsimp only [Nhi0]; simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_sq_12, pderivFrac_one,
      hpd_cr, hpd_dr, h5_β, h5_J 10 (by decide), h5_J 13 (by decide), h5_J 14 (by decide)]; ring
  have h5_Q2 : pderivFrac 5 Q2 = 0 := by
    dsimp only [Q2]; simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_pow4_12 5 cr (hpd_cr 5),
      pderivFrac_C, hpd_cr, h5_α, h5_J 4 (by decide), h5_J 10 (by decide)]; ring
  have h5_Q1 : pderivFrac 5 Q1 = 0 := by
    dsimp only [Q1]; simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg, pderivFrac_sq_12,
      pderivFrac_C, hpd_cr, h5_α, h5_Mlo0, h5_Nlo0, h5_Mhi0, h5_Nhi0, h5_J 4 (by decide), h5_J 10 (by decide)]; ring
  have h5_Q0 : pderivFrac 5 Q0 = 0 := by
    dsimp only [Q0]; simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_C,
      h5_Mlo0, h5_Nlo0, h5_Mhi0, h5_Nhi0]; ring
  have hQ2_zero : Q2 = 0 := quad_coeff_zero_12 5 Q2 Q1 Q0 x h5_Q2 h5_Q1 h5_Q0 h5_12_ne hquad
  -- Cancel `α * cr ^ 4 ≠ 0` → `r' * Jv 4 * Jv 10 - s' * Jv 10 + p' * Jv 4 - q' = 0` → `r' = s' = 0`!
  have hbilin : algebraMap K (RatF (Fin 11) K) r' * Jv 4 * Jv 10 - algebraMap K _ s' * Jv 10 +
      algebraMap K _ p' * Jv 4 - algebraMap K _ q' = 0 :=
    (mul_eq_zero.mp hQ2_zero).resolve_left (mul_ne_zero hα_ne (pow_ne_zero 4 hcr_ne))
  have h10_J4 : pderivFrac 10 (Jv 4) = 0 := by
    dsimp only [Jv]; rw [pderivFrac_evalUnivar, (face12_pderiv_init 10 4 (by decide)).trans (if_neg (by decide)), mul_zero]
  have h10_J10 : pderivFrac 10 (Jv 10) = Jpv 10 := by
    dsimp only [Jv, Jpv]; rw [pderivFrac_evalUnivar, (face12_pderiv_init 10 10 (by decide)).trans (if_pos rfl), mul_one]
  have h4_J4 : pderivFrac 4 (Jv 4) = Jpv 4 := by
    dsimp only [Jv, Jpv]; rw [pderivFrac_evalUnivar, (face12_pderiv_init 4 4 (by decide)).trans (if_pos rfl), mul_one]
  exact bilin_kill_12 4 10 r' s' p' q' (Jv 4) (Jv 10) (Jpv 4) (Jpv 10) hdet'
    (hJp_ne11 4) (hJp_ne11 10) h10_J4 h10_J10 h4_J4 hbilin

/-! ## §4. Main Theorem: `Face12RankLE2 P → O2TriRankLE2 P` -/

/-- **Main Theorem of `FaceRank2_12`**: every irreducible, full-support, multi-affine,
generically agreeing 3D cube rule `P` with `Face12RankLE2 P` satisfies **`O2TriRankLE2 P`**! -/
theorem o2TriRankLE2_of_face12RankLE2 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hF12 : Face12RankLE2 P) :
    O2TriRankLE2 P := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨a, b, p, q, r, s, κ, ha, hb, ha0, hb0, hrel, hpd_all, hdet, hκ0, hP⟩ :=
    face12_const_mobius_coupling hirr hMA hvars hGA hF12
  rcases face12_slope_dichotomy hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP with
    ⟨hpq2, hpq3, hr0, hr1⟩ | ⟨k, F, hk0, hF0, hF2, hF3, hq_eq⟩
  · -- Case 1: all three slopes univariate → `ZeroFirstOrderType P` → `O2TriRankLE2 P`!
    obtain ⟨pn, qn, cq, cr, hpn0, hqn0, hcq0, hcr0, hp_eq, hq_eq', hr_eq⟩ :=
      face12_case1_slopes_univar hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP hpq2 hpq3 hr0 hr1
    refine o2TriRankLE2_of_zeroFirstOrderType hirr hMA hvars hGA ?_
    refine zeroFirstOrderType_of_univar_slopes_and_R3_eq_R4 hirr hMA hvars hGA
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ha hb ha0 hb0 hpd_all hdet hκ0 hP hpn0 hqn0 hp_eq hq_eq' hr_eq ?_ 5 1 0 (by decide)
      (fun j ↦ by
        fin_cases j
        · exact (face12_pderiv_init 5 0 (by decide)).trans (if_neg (by decide))
        · exact (face12_pderiv_init 5 2 (by decide)).trans (if_neg (by decide))
        · exact (face12_pderiv_init 5 3 (by decide)).trans (if_neg (by decide))
        · exact (face12_pderiv_init 5 8 (by decide)).trans (if_neg (by decide)))
      ((face12_pderiv_init 5 5 (by decide)).trans (if_pos rfl))
      (fun j hj1 hj3 ↦ by
        fin_cases j
        · exact (face12_pderiv_init 5 1 (by decide)).trans (if_neg (by decide))
        · exact absurd rfl hj1
        · exact (face12_pderiv_init 5 6 (by decide)).trans (if_neg (by decide))
        · exact absurd rfl hj3)
      rfl rfl rfl (by decide)
    -- Prove `R 3 = R 4` from `u = 8` on cubes `0, 3, 4, 5`!
    intro R4 hRc
    have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
      (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
    have hf_ne : ∀ v : Fin 16, evalUnivar pn qn (solCoord P v) ≠ 0 := fun v ↦
      evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec hpn0 hqn0
    let R : Fin 8 → RatF (Fin 11) K := fun c ↦
      liftEval4to11 (fun k ↦ cubeRestrict P c (face12LoMap k))
        (aeval_cube_lo_injective hirr hMA hvars hreg c (by decide) (by decide)) R4
    let cj : Fin 4 → K := ![cq * cr, cq, cr, 1]
    have hW3_ne : wronsk4 3 a b ≠ 0 := wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all 3)
    have hslope_eq : ∀ (v : Fin 4 → RatF (Fin 11) K)
        (hinj : Function.Injective (aeval (R := K) v).toRingHom)
        (hv3 : evalUnivar pn qn (v 3) ≠ 0) (j : Fin 4),
        aeval v (wronsk4 j a b) / aeval v (wronsk4 3 a b) =
          algebraMap K (RatF (Fin 11) K) (cj j) * evalUnivar pn qn (v j) / evalUnivar pn qn (v 3) := by
      intro v hinj hv3 j
      rw [← liftEval4to11_slope4 v hinj]
      match j with
      | 0 => rw [hp_eq, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
      | 1 => rw [hq_eq', map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
      | 2 => rw [hr_eq, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
      | 3 =>
        have hW3 : aeval v (wronsk4 3 a b) ≠ 0 := fun h0 ↦ hW3_ne (hinj (h0.trans (map_zero _).symm))
        rw [liftEval4to11_slope4, div_self hW3]
        change 1 = algebraMap K (RatF (Fin 11) K) 1 * evalUnivar pn qn (v 3) / evalUnivar pn qn (v 3)
        rw [map_one, one_mul, div_self hv3]
    have hcube_eq : ∀ (c : Fin 8) (u : Fin 11),
        (∑ j : Fin 4, algebraMap K (RatF (Fin 11) K) (cj j) *
            evalUnivar pn qn (cubeRestrict P c (face12HiMap j)) *
            pderivFrac u (cubeRestrict P c (face12HiMap j))) +
        R c * (∑ j : Fin 4, algebraMap K (RatF (Fin 11) K) (cj j) *
            evalUnivar pn qn (cubeRestrict P c (face12LoMap j)) *
            pderivFrac u (cubeRestrict P c (face12LoMap j))) = 0 := by
      intro c u
      have h0 := congrArg (pderivFrac u) (aeval_cubeRestrict_eq_zero hMA hGA c)
      rw [pderivFrac_zero, pderivFrac_aeval] at h0
      have hpart : ∑ t : Fin 8, gradP P c t * pderivFrac u (cubeRestrict P c t) =
          (∑ j : Fin 4, gradP P c (face12HiMap j) * pderivFrac u (cubeRestrict P c (face12HiMap j))) +
          (∑ j : Fin 4, gradP P c (face12LoMap j) * pderivFrac u (cubeRestrict P c (face12LoMap j))) := by
        rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
        change gradP P c 0 * pderivFrac u (cubeRestrict P c 0) +
            gradP P c 1 * pderivFrac u (cubeRestrict P c 1) +
            gradP P c 2 * pderivFrac u (cubeRestrict P c 2) +
            gradP P c 3 * pderivFrac u (cubeRestrict P c 3) +
            gradP P c 4 * pderivFrac u (cubeRestrict P c 4) +
            gradP P c 5 * pderivFrac u (cubeRestrict P c 5) +
            gradP P c 6 * pderivFrac u (cubeRestrict P c 6) +
            gradP P c 7 * pderivFrac u (cubeRestrict P c 7) =
          (gradP P c 3 * pderivFrac u (cubeRestrict P c 3) +
            gradP P c 5 * pderivFrac u (cubeRestrict P c 5) +
            gradP P c 6 * pderivFrac u (cubeRestrict P c 6) +
            gradP P c 7 * pderivFrac u (cubeRestrict P c 7)) +
          (gradP P c 0 * pderivFrac u (cubeRestrict P c 0) +
            gradP P c 1 * pderivFrac u (cubeRestrict P c 1) +
            gradP P c 2 * pderivFrac u (cubeRestrict P c 2) +
            gradP P c 4 * pderivFrac u (cubeRestrict P c 4))
        ring
      change ∑ t : Fin 8, gradP P c t * pderivFrac u (cubeRestrict P c t) = 0 at h0
      rw [hpart] at h0
      have hg7 : gradP P c 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA c 7
      have hf7 : evalUnivar pn qn (cubeRestrict P c 7) ≠ 0 := hf_ne _
      have hfl3 : evalUnivar pn qn (cubeRestrict P c (face12LoMap 3)) ≠ 0 := hf_ne _
      have hinjH := aeval_cube_hi_injective hirr hMA hvars hGA (emb := face12HiMap) (by decide) (by decide) (by decide) (by decide) hy7_0 c
      have hinjL := aeval_cube_lo_injective hirr hMA hvars hreg c (emb := face12LoMap) (by decide) (by decide)
      have hhi_grad : ∀ j : Fin 4, gradP P c (face12HiMap j) * evalUnivar pn qn (cubeRestrict P c 7) =
          gradP P c 7 * algebraMap K _ (cj j) * evalUnivar pn qn (cubeRestrict P c (face12HiMap j)) := fun j ↦ by
        have hrat := (face_coupled_gradP_ratios hirr hMA hvars hGA (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP c j).1
        have hsl := hslope_eq (fun k ↦ cubeRestrict P c (face12HiMap k)) hinjH hf7 j
        have hW3 : aeval (fun k ↦ cubeRestrict P c (face12HiMap k)) (wronsk4 3 a b) ≠ 0 := fun h ↦
          hW3_ne (hinjH (h.trans (map_zero _).symm))
        change gradP P c (face12HiMap j) * aeval (fun k ↦ cubeRestrict P c (face12HiMap k)) (wronsk4 3 a b) =
          gradP P c 7 * aeval (fun k ↦ cubeRestrict P c (face12HiMap k)) (wronsk4 j a b) at hrat
        change aeval (fun k ↦ cubeRestrict P c (face12HiMap k)) (wronsk4 j a b) /
            aeval (fun k ↦ cubeRestrict P c (face12HiMap k)) (wronsk4 3 a b) =
          algebraMap K _ (cj j) * evalUnivar pn qn (cubeRestrict P c (face12HiMap j)) /
            evalUnivar pn qn (cubeRestrict P c 7) at hsl
        field_simp [hf7, hW3] at hsl
        refine mul_right_cancel₀ hW3 ?_
        linear_combination evalUnivar pn qn (cubeRestrict P c 7) * hrat + gradP P c 7 * hsl
      have hlo_grad : ∀ j : Fin 4, gradP P c (face12LoMap j) * evalUnivar pn qn (cubeRestrict P c 7) =
          gradP P c 7 * R c * algebraMap K _ (cj j) * evalUnivar pn qn (cubeRestrict P c (face12LoMap j)) := fun j ↦ by
        have hrat := (face_coupled_gradP_ratios hirr hMA hvars hGA (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP c j).2
        have hsl := hslope_eq (fun k ↦ cubeRestrict P c (face12LoMap k)) hinjL hfl3 j
        have hW3 : aeval (fun k ↦ cubeRestrict P c (face12LoMap k)) (wronsk4 3 a b) ≠ 0 :=
          aeval_cube_lo_ne_zero hirr hMA hvars hreg c (by decide) (by decide) hW3_ne
        have hRc' : gradP P c (face12LoMap 3) * evalUnivar pn qn (cubeRestrict P c 7) =
            R c * gradP P c 7 * evalUnivar pn qn (cubeRestrict P c (face12LoMap 3)) := hRc c
        field_simp [hfl3, hW3] at hsl
        refine mul_right_cancel₀ hfl3 (mul_right_cancel₀ hW3 ?_)
        linear_combination evalUnivar pn qn (cubeRestrict P c 7) * evalUnivar pn qn (cubeRestrict P c (face12LoMap 3)) * hrat +
          aeval (fun k ↦ cubeRestrict P c (face12LoMap k)) (wronsk4 j a b) * evalUnivar pn qn (cubeRestrict P c (face12LoMap 3)) * hRc' +
          gradP P c 7 * R c * evalUnivar pn qn (cubeRestrict P c (face12LoMap 3)) * hsl
      have hmul : gradP P c 7 *
          ((∑ j : Fin 4, algebraMap K (RatF (Fin 11) K) (cj j) *
              evalUnivar pn qn (cubeRestrict P c (face12HiMap j)) *
              pderivFrac u (cubeRestrict P c (face12HiMap j))) +
          R c * (∑ j : Fin 4, algebraMap K (RatF (Fin 11) K) (cj j) *
              evalUnivar pn qn (cubeRestrict P c (face12LoMap j)) *
              pderivFrac u (cubeRestrict P c (face12LoMap j)))) = 0 := by
        have h1 : (∑ j : Fin 4, gradP P c (face12HiMap j) * pderivFrac u (cubeRestrict P c (face12HiMap j))) *
            evalUnivar pn qn (cubeRestrict P c 7) =
            gradP P c 7 * ∑ j : Fin 4, algebraMap K _ (cj j) *
              evalUnivar pn qn (cubeRestrict P c (face12HiMap j)) * pderivFrac u (cubeRestrict P c (face12HiMap j)) := by
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          linear_combination pderivFrac u (cubeRestrict P c (face12HiMap j)) * hhi_grad j
        have h2 : (∑ j : Fin 4, gradP P c (face12LoMap j) * pderivFrac u (cubeRestrict P c (face12LoMap j))) *
            evalUnivar pn qn (cubeRestrict P c 7) =
            gradP P c 7 * (R c * ∑ j : Fin 4, algebraMap K _ (cj j) *
              evalUnivar pn qn (cubeRestrict P c (face12LoMap j)) * pderivFrac u (cubeRestrict P c (face12LoMap j))) := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          linear_combination pderivFrac u (cubeRestrict P c (face12LoMap j)) * hlo_grad j
        linear_combination evalUnivar pn qn (cubeRestrict P c 7) * h0 - h1 - h2
      exact (mul_eq_zero.mp hmul).resolve_left hg7
    have h0 := hcube_eq 0 8; have h3 := hcube_eq 3 8; have h4 := hcube_eq 4 8; have h5 := hcube_eq 5 8
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at h0 h3 h4 h5
    have h8_init : ∀ v : Fin 16, v.val < 11 → pderivFrac 8 (solCoord P v) = if v.val = 8 then 1 else 0 :=
      fun v hv ↦ face12_pderiv_init 8 v hv
    have h8_12 : pderivFrac 8 (solCoord P 12) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 8 1 (by intro s hs; revert s hs; decide)
    have h8_13 : pderivFrac 8 (solCoord P 13) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 8 2 (by intro s hs; revert s hs; decide)
    rw [show cubeRestrict P 0 (face12HiMap 0) = solCoord P 3 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 0 (face12HiMap 1) = solCoord P 6 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 0 (face12HiMap 2) = solCoord P 8 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 0 (face12HiMap 3) = solCoord P 11 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 0 (face12LoMap 0) = solCoord P 0 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 0 (face12LoMap 1) = solCoord P 1 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 0 (face12LoMap 2) = solCoord P 2 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 0 (face12LoMap 3) = solCoord P 5 from congrArg (solCoord P) (by decide)] at h0
    rw [show cubeRestrict P 3 (face12HiMap 0) = solCoord P 4 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 3 (face12HiMap 1) = solCoord P 9 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 3 (face12HiMap 2) = solCoord P 10 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 3 (face12HiMap 3) = solCoord P 14 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 3 (face12LoMap 0) = solCoord P 0 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 3 (face12LoMap 1) = solCoord P 2 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 3 (face12LoMap 2) = solCoord P 3 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 3 (face12LoMap 3) = solCoord P 8 from congrArg (solCoord P) (by decide)] at h3
    rw [show cubeRestrict P 4 (face12HiMap 0) = solCoord P 7 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face12HiMap 1) = solCoord P 12 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face12HiMap 2) = solCoord P 13 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face12HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face12LoMap 0) = solCoord P 1 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face12LoMap 1) = solCoord P 5 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face12LoMap 2) = solCoord P 6 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face12LoMap 3) = solCoord P 11 from congrArg (solCoord P) (by decide)] at h4
    rw [show cubeRestrict P 5 (face12HiMap 0) = solCoord P 9 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 5 (face12HiMap 1) = solCoord P 12 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 5 (face12HiMap 2) = solCoord P 14 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 5 (face12HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 5 (face12LoMap 0) = solCoord P 2 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 5 (face12LoMap 1) = solCoord P 5 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 5 (face12LoMap 2) = solCoord P 8 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 5 (face12LoMap 3) = solCoord P 11 from congrArg (solCoord P) (by decide)] at h5
    rw [(h8_init 0 (by decide)).trans (if_neg (by decide)), (h8_init 1 (by decide)).trans (if_neg (by decide)),
      (h8_init 2 (by decide)).trans (if_neg (by decide)), (h8_init 3 (by decide)).trans (if_neg (by decide)),
      (h8_init 5 (by decide)).trans (if_neg (by decide)), (h8_init 6 (by decide)).trans (if_neg (by decide)),
      (h8_init 8 (by decide)).trans (if_pos rfl)] at h0
    rw [(h8_init 0 (by decide)).trans (if_neg (by decide)), (h8_init 2 (by decide)).trans (if_neg (by decide)),
      (h8_init 3 (by decide)).trans (if_neg (by decide)), (h8_init 4 (by decide)).trans (if_neg (by decide)),
      (h8_init 8 (by decide)).trans (if_pos rfl), (h8_init 9 (by decide)).trans (if_neg (by decide)),
      (h8_init 10 (by decide)).trans (if_neg (by decide))] at h3
    rw [(h8_init 1 (by decide)).trans (if_neg (by decide)), (h8_init 5 (by decide)).trans (if_neg (by decide)),
      (h8_init 6 (by decide)).trans (if_neg (by decide)), (h8_init 7 (by decide)).trans (if_neg (by decide)),
      h8_12, h8_13] at h4
    rw [(h8_init 2 (by decide)).trans (if_neg (by decide)), (h8_init 5 (by decide)).trans (if_neg (by decide)),
      (h8_init 8 (by decide)).trans (if_pos rfl), (h8_init 9 (by decide)).trans (if_neg (by decide)), h8_12] at h5
    have hcj2 : cj 2 = cr := rfl
    have hcj3 : cj 3 = 1 := rfl
    rw [hcj2, hcj3, map_one] at h0 h3 h4 h5
    have hfac : algebraMap K (RatF (Fin 11) K) cr * evalUnivar pn qn (solCoord P 8) * (R 3 - R 4) = 0 := by
      linear_combination h4 - h5 - R 4 * h0 + R 5 * h0 + algebraMap K _ cr * h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ((map_ne_zero _).mpr hcr0) (hf_ne 8)))
  · -- Case 2: `q4 = k * F / σ0123 F`
    by_cases hF0_z : pderivFrac 0 F = 0
    · -- Case 2a (`∂_0 F = 0`): `Edge2PairRankLE2 P` → `O2TriRankLE2 P`!
      exact Or.inr (Or.inl (face12_case2a_edge2 hirr hMA hvars hGA ha hb ha0 hb0 hrel hpd_all hdet hκ0 hP
        hk0 hF0 hF0_z hF2 hF3 hq_eq))
    · -- Case 2b (`∂_0 F ≠ 0`): impossible!
      obtain ⟨jp, jq, c, d, hjp0, hjq0, hjp_d, hc_k, -, -, hqJ, hrJ⟩ :=
        face12_case2b_frobenius hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP hk0 hF0 hF2 hF3 hq_eq hF0_z
      by_cases hc0 : c = 0
      · subst hc0
        exact False.elim (face12_case2b_kill_c0 hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP
          hk0 hjp0 hjq0 hjp_d hqJ hrJ)
      · have hk_m1 : k = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hc_k).resolve_left hc0)
        subst hk_m1
        exact False.elim (face12_case2b_kill_km1 hirr hMA hvars hGA ha hb ha0 hb0 hrel hpd_all hdet hκ0 hP
          hc0 hjp0 hjq0 hjp_d hqJ hrJ)

end

end IntegrableSystems.CubeType.O2DirectPhase3
