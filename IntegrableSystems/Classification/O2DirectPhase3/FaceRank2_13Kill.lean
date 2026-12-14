module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2Util

/-!
# Phase 3 (`FaceRank2_13Kill`): Non-Univariate Case Kills for `Face13RankLE2`
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-! ## §3. Killing Non-Univariate Cases of `face13_slope_sep` -/

/-- Shared 4-cube helper: partial derivative of any initial coordinate `solCoord P v` (`v < 11`). -/
theorem face13_pderiv_init (u : Fin 11) (v : Fin 16) (hv : v.val < 11) :
    pderivFrac u (solCoord (K := K) P v) = if v.val = u.val then 1 else 0 := by
  have heq : v = ⟨(⟨v.val, hv⟩ : Fin 11).val, by omega⟩ := Fin.ext rfl
  rw [heq, solCoord_init, pderivFrac_toRat, pderiv_X, Pi.single_apply]
  by_cases h : (⟨v.val, hv⟩ : Fin 11) = u
  · have h' : v.val = u.val := congrArg Fin.val h
    simp [h, h', toRat_one]
  · have h' : v.val ≠ u.val := fun hv' ↦ h (Fin.ext hv')
    simp [h, h', toRat_zero]

set_option maxHeartbeats 600000 in
/-- On `Face13RankLE2`, if `q4 = k * f(u₁)/f(u₃)` (i.e. `∂₀ F = 0`) and `r4 = m * A / σ0213 A`,
then `∂₀ A = 0` (killing the cross-case `∂₀ F = 0 ∧ ∂₀ A ≠ 0`)! -/
theorem face13_kill_F0_zero_A0_ne [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b)))
    {k m : K} {F A : RatF (Fin 4) K}
    (hk0 : k ≠ 0) (hm0 : m ≠ 0) (hF0 : F ≠ 0) (hA0 : A ≠ 0)
    (hF2 : pderivFrac 2 F = 0) (hF3 : pderivFrac 3 F = 0)
    (hA1 : pderivFrac 1 A = 0) (hA3 : pderivFrac 3 A = 0)
    (hq_eq : slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * F / rat4Swap σ0123 F)
    (hr_eq : slope4 2 a b = algebraMap K (RatF (Fin 4) K) m * A / rat4Swap σ0213 A)
    (hF0_z : pderivFrac 0 F = 0) (hA0_ne : pderivFrac 0 A ≠ 0) : False := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨pn, qn, hpn0, hqn0, hFeq⟩ := exists_univar_rat4 1 hF0 (fun t ht ↦ by
    fin_cases t
    · exact hF0_z
    · exact absurd rfl ht
    · exact hF2
    · exact hF3)
  have hf_ne4 : ∀ j : Fin 4, evalUnivar pn qn (toRat (X j : MvPolynomial (Fin 4) K)) ≠ 0 := fun j ↦
    evalUnivar_ne_zero_of_pderivFrac (u := j)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero) hpn0 hqn0
  have hf_ne11 : ∀ v : Fin 16, evalUnivar pn qn (solCoord P v) ≠ 0 := fun v ↦
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec hpn0 hqn0
  have hq_univar : slope4 1 a b = algebraMap K (RatF (Fin 4) K) k *
      evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) := by
    rw [hq_eq, hFeq, rat4Swap_evalUnivar]; rfl
  let B : RatF (Fin 4) K := A / evalUnivar pn qn (toRat (X 2))
  let B13 : RatF (Fin 4) K := rat4Swap σ0213 B
  have hB0 : B ≠ 0 := div_ne_zero hA0 (hf_ne4 2)
  have hB13_0 : B13 ≠ 0 := fun h0 ↦ hB0 (rat4Swap_injective σ0213 (h0.trans (map_zero _).symm))
  have hB1 : pderivFrac 1 B = 0 := by
    dsimp only [B]; rw [pderivFrac_div, hA1, pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X,
      Pi.single_eq_of_ne (by decide), toRat_zero]; ring
  have hB3 : pderivFrac 3 B = 0 := by
    dsimp only [B]; rw [pderivFrac_div, hA3, pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X,
      Pi.single_eq_of_ne (by decide), toRat_zero]; ring
  have hB0_ne : pderivFrac 0 B ≠ 0 := by
    intro h0; apply hA0_ne
    have hAB : A = B * evalUnivar pn qn (toRat (X 2)) := (div_mul_cancel₀ A (hf_ne4 2)).symm
    rw [hAB, pderivFrac_mul, h0, pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X,
      Pi.single_eq_of_ne (by decide), toRat_zero]; ring
  have hB13_0_free : pderivFrac 0 B13 = 0 := by
    dsimp only [B13]; rw [pderivFrac_rat4Swap]; change rat4Swap σ0213 (pderivFrac 1 B) = 0; rw [hB1, map_zero]
  have hB13_2_free : pderivFrac 2 B13 = 0 := by
    dsimp only [B13]; rw [pderivFrac_rat4Swap]; change rat4Swap σ0213 (pderivFrac 3 B) = 0; rw [hB3, map_zero]
  have hB13_1_ne : pderivFrac 1 B13 ≠ 0 := by
    intro h0; apply hB0_ne
    dsimp only [B13] at h0; rw [pderivFrac_rat4Swap] at h0
    exact rat4Swap_injective σ0213 (h0.trans (map_zero _).symm)
  have hr_B : slope4 2 a b = algebraMap K (RatF (Fin 4) K) m * B *
      evalUnivar pn qn (toRat (X 2)) / (B13 * evalUnivar pn qn (toRat (X 3))) := by
    have hA_eq : A = B * evalUnivar pn qn (toRat (X 2)) := (div_mul_cancel₀ A (hf_ne4 2)).symm
    rw [hr_eq, hA_eq, map_mul, rat4Swap_evalUnivar]
    have hσ2 : σ0213 2 = 3 := by decide
    rw [hσ2]; change _ = algebraMap K _ m * B * _ / (B13 * evalUnivar pn qn (toRat (X 3)))
    ring
  -- Step 1: Frobenius `frobenius_4var 1 2` gives `∂_1 B13 = q4 * ∂_3 B13` (hence `∂_3 B13 ≠ 0`)!
  have hB13_frob : pderivFrac 1 B13 = slope4 1 a b * pderivFrac 3 B13 := by
    have hfrob := frobenius_4var (a := a) (b := b) hb0 (hpd_all 3) 1 2
    have hq2 : pderivFrac 2 (slope4 1 a b) = 0 := by
      rw [hq_univar, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar,
        pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]; ring
    have hq3 : pderivFrac 3 (slope4 1 a b) = -slope4 1 a b *
        (pderivFrac 3 (evalUnivar pn qn (toRat (X 3))) / evalUnivar pn qn (toRat (X 3))) := by
      rw [hq_univar, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar 3 pn qn (toRat (X 1)),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]
      have hf3 := hf_ne4 3
      field_simp [hf3]; ring
    have hr1 : pderivFrac 1 (slope4 2 a b) = -slope4 2 a b * (pderivFrac 1 B13 / B13) := by
      rw [hr_B, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, hB1,
        pderivFrac_evalUnivar 1 pn qn (toRat (X 2)), pderivFrac_evalUnivar 1 pn qn (toRat (X 3)),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]
      have hf3 := hf_ne4 3
      field_simp [hB13_0, hf3]; ring
    have hr3 : pderivFrac 3 (slope4 2 a b) = -slope4 2 a b *
        (pderivFrac 3 B13 / B13 + pderivFrac 3 (evalUnivar pn qn (toRat (X 3))) / evalUnivar pn qn (toRat (X 3))) := by
      rw [hr_B, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, hB3,
        pderivFrac_evalUnivar 3 pn qn (toRat (X 2)), pderivFrac_toRat, pderiv_X,
        Pi.single_eq_of_ne (by decide), toRat_zero]
      have hf3 := hf_ne4 3
      field_simp [hB13_0, hf3]; ring
    have hr0 : slope4 2 a b ≠ 0 := by
      rw [slope4_eq_pderivFrac_div hb0 2]; exact div_ne_zero (hpd_all 2) (hpd_all 3)
    rw [hq2, hq3, hr1, hr3] at hfrob
    have hfac : slope4 2 a b / B13 * (pderivFrac 1 B13 - slope4 1 a b * pderivFrac 3 B13) = 0 := by
      field_simp [hB13_0] at hfrob ⊢; linear_combination hfrob
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (div_ne_zero hr0 hB13_0))
  have hB13_3_ne : pderivFrac 3 B13 ≠ 0 := fun h0 ↦ hB13_1_ne (by rw [hB13_frob, h0, mul_zero])
  -- Step 2: `(I2')` cancels all `f` factors, giving `B(2,8) * B(12,15) = B(5,11) * B(9,14)`!
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinj_hi : ∀ c : Fin 8, Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (face13HiMap j))).toRingHom :=
    fun c ↦ aeval_cube_hi_injective hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) hy7_0 c
  let evH : Fin 8 → (RatF (Fin 4) K →ₐ[K] RatF (Fin 11) K) :=
    fun c ↦ liftEval4to11 (fun j ↦ cubeRestrict P c (face13HiMap j)) (hinj_hi c)
  have hI2 := (face13_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP).2.1
  have hev_q : ∀ c : Fin 8, slopeQ a b (fun j ↦ cubeRestrict P c (face13HiMap j)) =
      algebraMap K _ k * evalUnivar pn qn (cubeRestrict P c (face13HiMap 1)) /
        evalUnivar pn qn (cubeRestrict P c (face13HiMap 3)) := fun c ↦ by
    dsimp only [slopeQ]; rw [← liftEval4to11_slope4 _ (hinj_hi c)]
    rw [hq_univar, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
  have hev_r : ∀ c : Fin 8, slopeR a b (fun j ↦ cubeRestrict P c (face13HiMap j)) =
      algebraMap K _ m * evH c B * evalUnivar pn qn (cubeRestrict P c (face13HiMap 2)) /
        (evH c B13 * evalUnivar pn qn (cubeRestrict P c (face13HiMap 3))) := fun c ↦ by
    dsimp only [slopeR, evH]; rw [← liftEval4to11_slope4 _ (hinj_hi c)]
    rw [hr_B, map_div₀, map_mul, map_mul, map_mul, AlgHom.commutes,
      liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
  dsimp only at hI2
  rw [hev_q 4, hev_r 0, hev_r 7, hev_q 3] at hI2
  have hkm : algebraMap K (RatF (Fin 11) K) k * algebraMap K _ m ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hk0) ((map_ne_zero _).mpr hm0)
  have hB13_0_ev : evH 0 B13 ≠ 0 := fun h0 ↦ hB13_0 (liftEval4to11_injective _ (hinj_hi 0) (h0.trans (map_zero _).symm))
  have hB13_7_ev : evH 7 B13 ≠ 0 := fun h0 ↦ hB13_0 (liftEval4to11_injective _ (hinj_hi 7) (h0.trans (map_zero _).symm))
  have hB_rel : evH 0 B * evH 7 B13 = evH 0 B13 * evH 7 B := by
    have hf8 := hf_ne11 8; have hf11 := hf_ne11 11; have hf14 := hf_ne11 14; have hf15 := hf_ne11 15
    change algebraMap K _ k * evalUnivar pn qn (solCoord P 11) / evalUnivar pn qn (solCoord P 15) *
        (algebraMap K _ m * evH 0 B * evalUnivar pn qn (solCoord P 8) /
          (evH 0 B13 * evalUnivar pn qn (solCoord P 11))) =
      algebraMap K _ m * evH 7 B * evalUnivar pn qn (solCoord P 14) /
        (evH 7 B13 * evalUnivar pn qn (solCoord P 15)) *
      (algebraMap K _ k * evalUnivar pn qn (solCoord P 8) / evalUnivar pn qn (solCoord P 14)) at hI2
    have hEq : (algebraMap K _ k * algebraMap K _ m * evalUnivar pn qn (solCoord P 8) / evalUnivar pn qn (solCoord P 15)) *
        (evH 0 B / evH 0 B13) =
        (algebraMap K _ k * algebraMap K _ m * evalUnivar pn qn (solCoord P 8) / evalUnivar pn qn (solCoord P 15)) *
        (evH 7 B / evH 7 B13) := by
      calc _ = algebraMap K _ k * evalUnivar pn qn (solCoord P 11) / evalUnivar pn qn (solCoord P 15) *
            (algebraMap K _ m * evH 0 B * evalUnivar pn qn (solCoord P 8) /
              (evH 0 B13 * evalUnivar pn qn (solCoord P 11))) := by field_simp [hf11, hf15, hB13_0_ev]
        _ = algebraMap K _ m * evH 7 B * evalUnivar pn qn (solCoord P 14) /
            (evH 7 B13 * evalUnivar pn qn (solCoord P 15)) *
            (algebraMap K _ k * evalUnivar pn qn (solCoord P 8) / evalUnivar pn qn (solCoord P 14)) := hI2
        _ = _ := by field_simp [hf14, hf15, hB13_7_ev]
    have hdiv := mul_left_cancel₀ (div_ne_zero (mul_ne_zero hkm hf8) hf15) hEq
    exact ((div_eq_div_iff hB13_0_ev hB13_7_ev).mp hdiv).trans (mul_comm _ _)
  -- Step 3: Differentiate `hB_rel` wrt `u = 7`! Only `evH 7 B13` depends on `u = 7`!
  have h7_free : ∀ v ∈ ({2, 5, 8, 9, 11, 14} : Finset (Fin 16)), pderivFrac 7 (solCoord P v) = 0 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (face13_pderiv_init 7 2 (by decide)).trans (if_neg (by decide))
    · exact (face13_pderiv_init 7 5 (by decide)).trans (if_neg (by decide))
    · exact (face13_pderiv_init 7 8 (by decide)).trans (if_neg (by decide))
    · exact (face13_pderiv_init 7 9 (by decide)).trans (if_neg (by decide))
    · exact pderivFrac_solCoord_lower_eq_zero hreg 7 0 (by intro s hs; revert s hs; decide)
    · exact pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
  have h7_B0 : pderivFrac 7 (evH 0 B) = 0 := by
    dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four]
    change _ * pderivFrac 7 (solCoord P 2) + _ * pderivFrac 7 (solCoord P 5) +
      _ * pderivFrac 7 (solCoord P 8) + _ * pderivFrac 7 (solCoord P 11) = 0
    rw [h7_free 2 (by decide), h7_free 5 (by decide), h7_free 8 (by decide), h7_free 11 (by decide)]; ring
  have h7_B13_0 : pderivFrac 7 (evH 0 B13) = 0 := by
    dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four]
    change _ * pderivFrac 7 (solCoord P 2) + _ * pderivFrac 7 (solCoord P 5) +
      _ * pderivFrac 7 (solCoord P 8) + _ * pderivFrac 7 (solCoord P 11) = 0
    rw [h7_free 2 (by decide), h7_free 5 (by decide), h7_free 8 (by decide), h7_free 11 (by decide)]; ring
  have h7_B7 : pderivFrac 7 (evH 7 B) = 0 := by
    dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four, hB1, hB3]
    change _ * pderivFrac 7 (solCoord P 9) + _ * _ + _ * pderivFrac 7 (solCoord P 14) + _ * _ = 0
    rw [h7_free 9 (by decide), h7_free 14 (by decide)]; simp
  have h7_B13_7 : pderivFrac 7 (evH 7 B13) = 0 := by
    have hpd := congrArg (pderivFrac 7) hB_rel
    rw [pderivFrac_mul, pderivFrac_mul, h7_B0, h7_B13_0, h7_B7] at hpd
    simp only [zero_mul, mul_zero, zero_add] at hpd
    have hB0_ev : evH 0 B ≠ 0 := fun h0 ↦ hB0 (liftEval4to11_injective _ (hinj_hi 0) (h0.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hpd).resolve_left hB0_ev
  -- Expand `pderivFrac 7 (evH 7 B13) = 0` using `∂_1 B13 = q4 * ∂_3 B13`!
  have h7_hi7_zero : slopeQ a b (fun j ↦ cubeRestrict P 7 (face13HiMap j)) *
      pderivFrac 7 (solCoord P 12) + pderivFrac 7 (solCoord P 15) = 0 := by
    dsimp only [evH] at h7_B13_7
    rw [pderivFrac_liftEval4to11, Fin.sum_univ_four, hB13_0_free, hB13_2_free, hB13_frob, map_zero, map_mul] at h7_B13_7
    simp only [zero_mul, zero_add] at h7_B13_7
    have hfac : evH 7 (pderivFrac 3 B13) * (evH 7 (slope4 1 a b) * pderivFrac 7 (solCoord P 12) +
        pderivFrac 7 (solCoord P 15)) = 0 := by
      dsimp only [evH]
      have h12 : cubeRestrict P 7 (face13HiMap 1) = solCoord P 12 := rfl
      have h15 : cubeRestrict P 7 (face13HiMap 3) = solCoord P 15 := rfl
      rw [h12, h15] at h7_B13_7
      linear_combination h7_B13_7
    have h3ne : evH 7 (pderivFrac 3 B13) ≠ 0 := fun h0 ↦
      hB13_3_ne (liftEval4to11_injective _ (hinj_hi 7) (h0.trans (map_zero _).symm))
    have hres := (mul_eq_zero.mp hfac).resolve_left h3ne
    dsimp only [evH] at hres; rw [liftEval4to11_slope4] at hres; exact hres
  -- Hence on `cube 7`, `∂_7 (Φ(hi 7)) = 0` → `∂_7 (Φ(lo 7)) = 0` → `∂_7 y_13 = -k * f(7)/f(13)`!
  have hy13_7 : pderivFrac 7 (solCoord P 13) =
      -algebraMap K _ k * evalUnivar pn qn (solCoord P 7) / evalUnivar pn qn (solCoord P 13) := by
    have hprops7 := face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 7
    have hPhi_hi : pderivFrac 7 (aeval (fun j ↦ cubeRestrict P 7 (face13HiMap j)) a /
        aeval (fun j ↦ cubeRestrict P 7 (face13HiMap j)) b) = 0 := by
      rw [pderivFrac_aeval_div 7 _ a b hprops7.2.1, Fin.sum_univ_four]
      change (aeval _ (wronsk4 0 a b) * pderivFrac 7 (solCoord P 9) +
        aeval _ (wronsk4 1 a b) * pderivFrac 7 (solCoord P 12) +
        aeval _ (wronsk4 2 a b) * pderivFrac 7 (solCoord P 14) +
        aeval _ (wronsk4 3 a b) * pderivFrac 7 (solCoord P 15)) / _ = 0
      rw [h7_free 9 (by decide), h7_free 14 (by decide), mul_zero, mul_zero, zero_add, add_zero]
      have hW3 : aeval (fun j ↦ cubeRestrict P 7 (face13HiMap j)) (wronsk4 3 a b) ≠ 0 := hprops7.2.2.1
      have hnum : aeval (fun j ↦ cubeRestrict P 7 (face13HiMap j)) (wronsk4 1 a b) * pderivFrac 7 (solCoord P 12) +
          aeval (fun j ↦ cubeRestrict P 7 (face13HiMap j)) (wronsk4 3 a b) * pderivFrac 7 (solCoord P 15) = 0 := by
        dsimp only [slopeQ] at h7_hi7_zero; field_simp [hW3] at h7_hi7_zero; linear_combination h7_hi7_zero
      rw [hnum, zero_div]
    have hPhi_lo : pderivFrac 7 (aeval (fun j ↦ cubeRestrict P 7 (face13LoMap j)) a /
        aeval (fun j ↦ cubeRestrict P 7 (face13LoMap j)) b) = 0 := by
      have hmob := congrArg (pderivFrac 7) hprops7.2.2.2.2
      rw [hPhi_hi, pderivFrac_div, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
        pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_C] at hmob
      have hden_ne : (algebraMap K (RatF (Fin 11) K) r *
          (aeval (fun j ↦ cubeRestrict P 7 (face13LoMap j)) a /
            aeval (fun j ↦ cubeRestrict P 7 (face13LoMap j)) b) + algebraMap K _ s) ^ 2 ≠ 0 :=
        pow_ne_zero 2 hprops7.2.2.2.1
      have hnum : algebraMap K (RatF (Fin 11) K) (p * s - q * r) *
          pderivFrac 7 (aeval (fun j ↦ cubeRestrict P 7 (face13LoMap j)) a /
            aeval (fun j ↦ cubeRestrict P 7 (face13LoMap j)) b) = 0 := by
        have h0 := (div_eq_zero_iff.mp hmob.symm).resolve_right hden_ne
        rw [map_sub, map_mul, map_mul]; linear_combination h0
      exact (mul_eq_zero.mp hnum).resolve_left ((map_ne_zero _).mpr hdet)
    have hB_lo7 : aeval (fun j ↦ cubeRestrict P 7 (face13LoMap j)) b ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg 7 (by decide) (by decide) hb0
    rw [pderivFrac_aeval_div 7 _ a b hB_lo7, Fin.sum_univ_four] at hPhi_lo
    have hnum0 := (div_eq_zero_iff.mp hPhi_lo).resolve_right (pow_ne_zero 2 hB_lo7)
    change aeval _ (wronsk4 0 a b) * pderivFrac 7 (solCoord P 4) +
      aeval _ (wronsk4 1 a b) * pderivFrac 7 (solCoord P 7) +
      aeval _ (wronsk4 2 a b) * pderivFrac 7 (solCoord P 10) +
      aeval _ (wronsk4 3 a b) * pderivFrac 7 (solCoord P 13) = 0 at hnum0
    rw [(face13_pderiv_init 7 4 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 7 (by decide)).trans (if_pos rfl),
      (face13_pderiv_init 7 10 (by decide)).trans (if_neg (by decide))] at hnum0
    have hinjL7 := aeval_cube_lo_injective hirr hMA hvars hreg 7 (emb := face13LoMap) (by decide) (by decide)
    have hq_lo7 : aeval (fun j ↦ cubeRestrict P 7 (face13LoMap j)) (wronsk4 1 a b) /
        aeval (fun j ↦ cubeRestrict P 7 (face13LoMap j)) (wronsk4 3 a b) =
        algebraMap K _ k * evalUnivar pn qn (solCoord P 7) / evalUnivar pn qn (solCoord P 13) := by
      rw [← liftEval4to11_slope4 _ hinjL7, hq_univar, map_div₀, map_mul, AlgHom.commutes,
        liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
    have hW3 : aeval (fun j ↦ cubeRestrict P 7 (face13LoMap j)) (wronsk4 3 a b) ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg 7 (by decide) (by decide) (wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all 3))
    have hf13 := hf_ne11 13
    field_simp [hW3, hf13] at hq_lo7 ⊢
    refine mul_left_cancel₀ hW3 ?_
    linear_combination evalUnivar pn qn (solCoord P 13) * hnum0 - hq_lo7
  -- Step 4: Mixed partial `pderivFrac_comm 10 7 (solCoord P 13)` kills `∂_3 B13 = 0`!
  have hy13_10 : pderivFrac 10 (solCoord P 13) = -evH 2 (slope4 2 a b) := by
    have hhi0 := face_coupled_hi_deriv_zero hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 2 10 (fun j ↦ by
        fin_cases j
        · exact (face13_pderiv_init 10 0 (by decide)).trans (if_neg (by decide))
        · exact (face13_pderiv_init 10 1 (by decide)).trans (if_neg (by decide))
        · exact (face13_pderiv_init 10 4 (by decide)).trans (if_neg (by decide))
        · exact (face13_pderiv_init 10 7 (by decide)).trans (if_neg (by decide)))
    rw [Fin.sum_univ_four] at hhi0
    change aeval _ (wronsk4 0 a b) * pderivFrac 10 (solCoord P 3) +
      aeval _ (wronsk4 1 a b) * pderivFrac 10 (solCoord P 6) +
      aeval _ (wronsk4 2 a b) * pderivFrac 10 (solCoord P 10) +
      aeval _ (wronsk4 3 a b) * pderivFrac 10 (solCoord P 13) = 0 at hhi0
    rw [(face13_pderiv_init 10 3 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 10 6 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 10 10 (by decide)).trans (if_pos rfl)] at hhi0
    have hW3 : aeval (fun j ↦ cubeRestrict P 2 (face13HiMap j)) (wronsk4 3 a b) ≠ 0 :=
      (face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
        (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 2).2.2.1
    dsimp only [evH]; rw [liftEval4to11_slope4]
    field_simp [hW3]; linear_combination hhi0
  have hcomm := pderivFrac_comm 10 7 (solCoord P 13)
  rw [hy13_7, hy13_10] at hcomm
  have h10_7 : pderivFrac 10 (evalUnivar pn qn (solCoord P 7)) = 0 := by
    rw [pderivFrac_evalUnivar, (face13_pderiv_init 10 7 (by decide)).trans (if_neg (by decide)), mul_zero]
  have h7_ev2 : pderivFrac 7 (-evH 2 (slope4 2 a b)) =
      -evH 2 (pderivFrac 3 (slope4 2 a b)) * pderivFrac 7 (solCoord P 13) := by
    rw [pderivFrac_neg, pderivFrac_liftEval4to11, Fin.sum_univ_four]
    change -(evH 2 (pderivFrac 0 (slope4 2 a b)) * pderivFrac 7 (solCoord P 3) +
      evH 2 (pderivFrac 1 (slope4 2 a b)) * pderivFrac 7 (solCoord P 6) +
      evH 2 (pderivFrac 2 (slope4 2 a b)) * pderivFrac 7 (solCoord P 10) +
      evH 2 (pderivFrac 3 (slope4 2 a b)) * pderivFrac 7 (solCoord P 13)) = _
    rw [(face13_pderiv_init 7 3 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 6 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 10 (by decide)).trans (if_neg (by decide))]; ring
  rw [h7_ev2, pderivFrac_div, pderivFrac_mul, pderivFrac_neg, pderivFrac_C, h10_7,
    pderivFrac_evalUnivar 10, hy13_10, hy13_7] at hcomm
  have hf7 := hf_ne11 7; have hf13 := hf_ne11 13
  have hk_ne : algebraMap K (RatF (Fin 11) K) k ≠ 0 := (map_ne_zero _).mpr hk0
  -- Note `evalUnivar (pn' * qn - pn * qn') (qn^2) (solCoord P 13) = evH 2 (pderivFrac 3 (f(X 3)))`!
  have hfp_eq : evalUnivar (pn.derivative * qn - pn * qn.derivative) (qn ^ 2) (solCoord P 13) =
      evH 2 (pderivFrac 3 (evalUnivar pn qn (toRat (X 3)))) := by
    rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one]
    exact (liftEval4to11_evalUnivar _ (hinj_hi 2) 3 _ _).symm
  have hf13_eq : evalUnivar pn qn (solCoord P 13) = evH 2 (evalUnivar pn qn (toRat (X 3))) :=
    (liftEval4to11_evalUnivar _ (hinj_hi 2) 3 pn qn).symm
  field_simp [hf13] at hcomm
  have hfac : algebraMap K _ k * evalUnivar pn qn (solCoord P 7) *
      (evH 2 (pderivFrac 3 (slope4 2 a b)) * evalUnivar pn qn (solCoord P 13) +
        evH 2 (slope4 2 a b) * evalUnivar (pn.derivative * qn - pn * qn.derivative) (qn ^ 2) (solCoord P 13)) = 0 := by
    linear_combination -hcomm
  have hrf3 : evH 2 (pderivFrac 3 (slope4 2 a b * evalUnivar pn qn (toRat (X 3)))) = 0 := by
    rw [pderivFrac_mul, map_add, map_mul, map_mul, ← hf13_eq, ← hfp_eq]
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hk_ne hf7)
  have h3_zero : pderivFrac 3 (slope4 2 a b * evalUnivar pn qn (toRat (X 3))) = 0 :=
    liftEval4to11_injective _ (hinj_hi 2) (hrf3.trans (map_zero _).symm)
  have hrf_simp : slope4 2 a b * evalUnivar pn qn (toRat (X 3)) =
      algebraMap K _ m * B * evalUnivar pn qn (toRat (X 2)) / B13 := by
    rw [hr_B]; have hf3 := hf_ne4 3; field_simp [hB13_0, hf3]
  rw [hrf_simp, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, hB3,
    pderivFrac_evalUnivar 3 pn qn (toRat (X 2)), pderivFrac_toRat, pderiv_X,
    Pi.single_eq_of_ne (by decide), toRat_zero] at h3_zero
  simp only [zero_mul, mul_zero, add_zero, zero_sub] at h3_zero
  have hnum0 := neg_eq_zero.mp ((div_eq_zero_iff.mp h3_zero).resolve_right (pow_ne_zero 2 hB13_0))
  exact hB13_3_ne ((mul_eq_zero.mp hnum0).resolve_left
    (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hm0) hB0) (hf_ne4 2)))

/-- Symmetric kill: on `Face13RankLE2`, if `r4 = m * g(u₂)/g(u₃)` (i.e. `∂₀ A = 0`) and
`q4 = k * F / σ0123 F`, then `∂₀ F = 0`! -/
theorem face13_kill_A0_zero_F0_ne [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b)))
    {k m : K} {F A : RatF (Fin 4) K}
    (hk0 : k ≠ 0) (hm0 : m ≠ 0) (hF0 : F ≠ 0) (hA0 : A ≠ 0)
    (hF2 : pderivFrac 2 F = 0) (hF3 : pderivFrac 3 F = 0)
    (hA1 : pderivFrac 1 A = 0) (hA3 : pderivFrac 3 A = 0)
    (hq_eq : slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * F / rat4Swap σ0123 F)
    (hr_eq : slope4 2 a b = algebraMap K (RatF (Fin 4) K) m * A / rat4Swap σ0213 A)
    (hA0_z : pderivFrac 0 A = 0) (hF0_ne : pderivFrac 0 F ≠ 0) : False := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨pn, qn, hpn0, hqn0, hAeq⟩ := exists_univar_rat4 2 hA0 (fun t ht ↦ by
    fin_cases t
    · exact hA0_z
    · exact hA1
    · exact absurd rfl ht
    · exact hA3)
  have hg_ne4 : ∀ j : Fin 4, evalUnivar pn qn (toRat (X j : MvPolynomial (Fin 4) K)) ≠ 0 := fun j ↦
    evalUnivar_ne_zero_of_pderivFrac (u := j)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero) hpn0 hqn0
  have hg_ne11 : ∀ v : Fin 16, evalUnivar pn qn (solCoord P v) ≠ 0 := fun v ↦
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec hpn0 hqn0
  have hr_univar : slope4 2 a b = algebraMap K (RatF (Fin 4) K) m *
      evalUnivar pn qn (toRat (X 2)) / evalUnivar pn qn (toRat (X 3)) := by
    rw [hr_eq, hAeq, rat4Swap_evalUnivar]; rfl
  let B : RatF (Fin 4) K := F / evalUnivar pn qn (toRat (X 1))
  let B23 : RatF (Fin 4) K := rat4Swap σ0123 B
  have hB0 : B ≠ 0 := div_ne_zero hF0 (hg_ne4 1)
  have hB23_0 : B23 ≠ 0 := fun h0 ↦ hB0 (rat4Swap_injective σ0123 (h0.trans (map_zero _).symm))
  have hB2 : pderivFrac 2 B = 0 := by
    dsimp only [B]; rw [pderivFrac_div, hF2, pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X,
      Pi.single_eq_of_ne (by decide), toRat_zero]; ring
  have hB3 : pderivFrac 3 B = 0 := by
    dsimp only [B]; rw [pderivFrac_div, hF3, pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X,
      Pi.single_eq_of_ne (by decide), toRat_zero]; ring
  have hB0_ne : pderivFrac 0 B ≠ 0 := by
    intro h0; apply hF0_ne
    have hFB : F = B * evalUnivar pn qn (toRat (X 1)) := (div_mul_cancel₀ F (hg_ne4 1)).symm
    rw [hFB, pderivFrac_mul, h0, pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X,
      Pi.single_eq_of_ne (by decide), toRat_zero]; ring
  have hB23_0_free : pderivFrac 0 B23 = 0 := by
    dsimp only [B23]; rw [pderivFrac_rat4Swap]; change rat4Swap σ0123 (pderivFrac 2 B) = 0; rw [hB2, map_zero]
  have hB23_1_free : pderivFrac 1 B23 = 0 := by
    dsimp only [B23]; rw [pderivFrac_rat4Swap]; change rat4Swap σ0123 (pderivFrac 3 B) = 0; rw [hB3, map_zero]
  have hB23_2_ne : pderivFrac 2 B23 ≠ 0 := by
    intro h0; apply hB0_ne
    dsimp only [B23] at h0; rw [pderivFrac_rat4Swap] at h0
    exact rat4Swap_injective σ0123 (h0.trans (map_zero _).symm)
  have hq_B : slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * B *
      evalUnivar pn qn (toRat (X 1)) / (B23 * evalUnivar pn qn (toRat (X 3))) := by
    have hF_eq : F = B * evalUnivar pn qn (toRat (X 1)) := (div_mul_cancel₀ F (hg_ne4 1)).symm
    rw [hq_eq, hF_eq, map_mul, rat4Swap_evalUnivar]
    have hσ1 : σ0123 1 = 3 := by decide
    rw [hσ1]; change _ = algebraMap K _ k * B * _ / (B23 * evalUnivar pn qn (toRat (X 3)))
    ring
  -- Step 1: Frobenius `frobenius_4var 1 2` gives `∂_2 B23 = r4 * ∂_3 B23` (hence `∂_3 B23 ≠ 0`)!
  have hB23_frob : pderivFrac 2 B23 = slope4 2 a b * pderivFrac 3 B23 := by
    have hfrob := frobenius_4var (a := a) (b := b) hb0 (hpd_all 3) 1 2
    have hr1 : pderivFrac 1 (slope4 2 a b) = 0 := by
      rw [hr_univar, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar,
        pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]; ring
    have hr3 : pderivFrac 3 (slope4 2 a b) = -slope4 2 a b *
        (pderivFrac 3 (evalUnivar pn qn (toRat (X 3))) / evalUnivar pn qn (toRat (X 3))) := by
      rw [hr_univar, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar 3 pn qn (toRat (X 2)),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]
      have hg3 := hg_ne4 3
      field_simp [hg3]; ring
    have hq2 : pderivFrac 2 (slope4 1 a b) = -slope4 1 a b * (pderivFrac 2 B23 / B23) := by
      rw [hq_B, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, hB2,
        pderivFrac_evalUnivar 2 pn qn (toRat (X 1)), pderivFrac_evalUnivar 2 pn qn (toRat (X 3)),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]
      have hg3 := hg_ne4 3
      field_simp [hB23_0, hg3]; ring
    have hq3 : pderivFrac 3 (slope4 1 a b) = -slope4 1 a b *
        (pderivFrac 3 B23 / B23 + pderivFrac 3 (evalUnivar pn qn (toRat (X 3))) / evalUnivar pn qn (toRat (X 3))) := by
      rw [hq_B, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, hB3,
        pderivFrac_evalUnivar 3 pn qn (toRat (X 1)), pderivFrac_toRat, pderiv_X,
        Pi.single_eq_of_ne (by decide), toRat_zero]
      have hg3 := hg_ne4 3
      field_simp [hB23_0, hg3]; ring
    have hq0 : slope4 1 a b ≠ 0 := by
      rw [slope4_eq_pderivFrac_div hb0 1]; exact div_ne_zero (hpd_all 1) (hpd_all 3)
    rw [hr1, hr3, hq2, hq3] at hfrob
    have hfac : slope4 1 a b / B23 * (pderivFrac 2 B23 - slope4 2 a b * pderivFrac 3 B23) = 0 := by
      field_simp [hB23_0] at hfrob ⊢; linear_combination -hfrob
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (div_ne_zero hq0 hB23_0))
  have hB23_3_ne : pderivFrac 3 B23 ≠ 0 := fun h0 ↦ hB23_2_ne (by rw [hB23_frob, h0, mul_zero])
  -- Step 2: `(I2')` gives `B(6,11) * B(10,14) = B(3,8) * B(13,15)`!
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinj_hi : ∀ c : Fin 8, Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (face13HiMap j))).toRingHom :=
    fun c ↦ aeval_cube_hi_injective hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) hy7_0 c
  let evH : Fin 8 → (RatF (Fin 4) K →ₐ[K] RatF (Fin 11) K) :=
    fun c ↦ liftEval4to11 (fun j ↦ cubeRestrict P c (face13HiMap j)) (hinj_hi c)
  have hI2 := (face13_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP).2.1
  have hev_r : ∀ c : Fin 8, slopeR a b (fun j ↦ cubeRestrict P c (face13HiMap j)) =
      algebraMap K _ m * evalUnivar pn qn (cubeRestrict P c (face13HiMap 2)) /
        evalUnivar pn qn (cubeRestrict P c (face13HiMap 3)) := fun c ↦ by
    dsimp only [slopeR, evH]; rw [← liftEval4to11_slope4 _ (hinj_hi c)]
    rw [hr_univar, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
  have hev_q : ∀ c : Fin 8, slopeQ a b (fun j ↦ cubeRestrict P c (face13HiMap j)) =
      algebraMap K _ k * evH c B * evalUnivar pn qn (cubeRestrict P c (face13HiMap 1)) /
        (evH c B23 * evalUnivar pn qn (cubeRestrict P c (face13HiMap 3))) := fun c ↦ by
    dsimp only [slopeQ, evH]; rw [← liftEval4to11_slope4 _ (hinj_hi c)]
    rw [hq_B, map_div₀, map_mul, map_mul, map_mul, AlgHom.commutes,
      liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
  dsimp only at hI2
  rw [hev_q 4, hev_r 0, hev_r 7, hev_q 3] at hI2
  have hkm : algebraMap K (RatF (Fin 11) K) k * algebraMap K _ m ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hk0) ((map_ne_zero _).mpr hm0)
  have hB23_4_ev : evH 4 B23 ≠ 0 := fun h0 ↦ hB23_0 (liftEval4to11_injective _ (hinj_hi 4) (h0.trans (map_zero _).symm))
  have hB23_3_ev : evH 3 B23 ≠ 0 := fun h0 ↦ hB23_0 (liftEval4to11_injective _ (hinj_hi 3) (h0.trans (map_zero _).symm))
  have hB_rel : evH 4 B * evH 3 B23 = evH 3 B * evH 4 B23 := by
    have hg8 := hg_ne11 8; have hg11 := hg_ne11 11; have hg14 := hg_ne11 14; have hg15 := hg_ne11 15
    change algebraMap K _ k * evH 4 B * evalUnivar pn qn (solCoord P 11) /
        (evH 4 B23 * evalUnivar pn qn (solCoord P 15)) *
      (algebraMap K _ m * evalUnivar pn qn (solCoord P 8) / evalUnivar pn qn (solCoord P 11)) =
      algebraMap K _ m * evalUnivar pn qn (solCoord P 14) / evalUnivar pn qn (solCoord P 15) *
      (algebraMap K _ k * evH 3 B * evalUnivar pn qn (solCoord P 8) /
        (evH 3 B23 * evalUnivar pn qn (solCoord P 14))) at hI2
    have hEq : (algebraMap K _ k * algebraMap K _ m * evalUnivar pn qn (solCoord P 8) / evalUnivar pn qn (solCoord P 15)) *
        (evH 4 B / evH 4 B23) =
        (algebraMap K _ k * algebraMap K _ m * evalUnivar pn qn (solCoord P 8) / evalUnivar pn qn (solCoord P 15)) *
        (evH 3 B / evH 3 B23) := by
      calc _ = algebraMap K _ k * evH 4 B * evalUnivar pn qn (solCoord P 11) /
            (evH 4 B23 * evalUnivar pn qn (solCoord P 15)) *
            (algebraMap K _ m * evalUnivar pn qn (solCoord P 8) / evalUnivar pn qn (solCoord P 11)) := by
              field_simp [hg11, hg15, hB23_4_ev]
        _ = algebraMap K _ m * evalUnivar pn qn (solCoord P 14) / evalUnivar pn qn (solCoord P 15) *
            (algebraMap K _ k * evH 3 B * evalUnivar pn qn (solCoord P 8) /
              (evH 3 B23 * evalUnivar pn qn (solCoord P 14))) := hI2
        _ = _ := by field_simp [hg14, hg15, hB23_3_ev]
    have hdiv := mul_left_cancel₀ (div_ne_zero (mul_ne_zero hkm hg8) hg15) hEq
    exact (div_eq_div_iff hB23_4_ev hB23_3_ev).mp hdiv
  -- Step 3: Differentiate `hB_rel` wrt `u = 7`! Only `evH 4 B23` depends on `u = 7`!
  have h7_free : ∀ v ∈ ({3, 6, 8, 10, 11, 14} : Finset (Fin 16)), pderivFrac 7 (solCoord P v) = 0 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (face13_pderiv_init 7 3 (by decide)).trans (if_neg (by decide))
    · exact (face13_pderiv_init 7 6 (by decide)).trans (if_neg (by decide))
    · exact (face13_pderiv_init 7 8 (by decide)).trans (if_neg (by decide))
    · exact (face13_pderiv_init 7 10 (by decide)).trans (if_neg (by decide))
    · exact pderivFrac_solCoord_lower_eq_zero hreg 7 0 (by intro s hs; revert s hs; decide)
    · exact pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
  have h7_B4 : pderivFrac 7 (evH 4 B) = 0 := by
    dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four, hB2, hB3]
    change _ * pderivFrac 7 (solCoord P 6) + _ * pderivFrac 7 (solCoord P 11) + _ * _ + _ * _ = 0
    rw [h7_free 6 (by decide), h7_free 11 (by decide)]; simp
  have h7_B3 : pderivFrac 7 (evH 3 B) = 0 := by
    dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four]
    change _ * pderivFrac 7 (solCoord P 3) + _ * pderivFrac 7 (solCoord P 8) +
      _ * pderivFrac 7 (solCoord P 10) + _ * pderivFrac 7 (solCoord P 14) = 0
    rw [h7_free 3 (by decide), h7_free 8 (by decide), h7_free 10 (by decide), h7_free 14 (by decide)]; ring
  have h7_B23_3 : pderivFrac 7 (evH 3 B23) = 0 := by
    dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four]
    change _ * pderivFrac 7 (solCoord P 3) + _ * pderivFrac 7 (solCoord P 8) +
      _ * pderivFrac 7 (solCoord P 10) + _ * pderivFrac 7 (solCoord P 14) = 0
    rw [h7_free 3 (by decide), h7_free 8 (by decide), h7_free 10 (by decide), h7_free 14 (by decide)]; ring
  have h7_B23_4 : pderivFrac 7 (evH 4 B23) = 0 := by
    have hpd := congrArg (pderivFrac 7) hB_rel
    rw [pderivFrac_mul, pderivFrac_mul, h7_B4, h7_B3, h7_B23_3] at hpd
    simp only [zero_mul, mul_zero, zero_add] at hpd
    have hB3_ev : evH 3 B ≠ 0 := fun h0 ↦ hB0 (liftEval4to11_injective _ (hinj_hi 3) (h0.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hpd.symm).resolve_left hB3_ev
  have h7_hi4_zero : slopeR a b (fun j ↦ cubeRestrict P 4 (face13HiMap j)) *
      pderivFrac 7 (solCoord P 13) + pderivFrac 7 (solCoord P 15) = 0 := by
    dsimp only [evH] at h7_B23_4
    rw [pderivFrac_liftEval4to11, Fin.sum_univ_four, hB23_0_free, hB23_1_free, hB23_frob, map_zero, map_mul] at h7_B23_4
    simp only [zero_mul, zero_add] at h7_B23_4
    change evH 4 (slope4 2 a b) * evH 4 (pderivFrac 3 B23) * pderivFrac 7 (solCoord P 13) +
      evH 4 (pderivFrac 3 B23) * pderivFrac 7 (solCoord P 15) = 0 at h7_B23_4
    have hfac : evH 4 (pderivFrac 3 B23) * (evH 4 (slope4 2 a b) * pderivFrac 7 (solCoord P 13) +
        pderivFrac 7 (solCoord P 15)) = 0 := by linear_combination h7_B23_4
    have h3ne : evH 4 (pderivFrac 3 B23) ≠ 0 := fun h0 ↦
      hB23_3_ne (liftEval4to11_injective _ (hinj_hi 4) (h0.trans (map_zero _).symm))
    have hres := (mul_eq_zero.mp hfac).resolve_left h3ne
    dsimp only [evH] at hres; rw [liftEval4to11_slope4] at hres; exact hres
  -- On `cube 4`, `∂_7 (Φ(hi 4)) = 0` → `∂_7 (Φ(lo 4)) = 0` → `∂_7 y_12 = -m * g(7)/g(12)`!
  have hy12_7 : pderivFrac 7 (solCoord P 12) =
      -algebraMap K _ m * evalUnivar pn qn (solCoord P 7) / evalUnivar pn qn (solCoord P 12) := by
    have hprops4 := face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 4
    have hPhi_hi : pderivFrac 7 (aeval (fun j ↦ cubeRestrict P 4 (face13HiMap j)) a /
        aeval (fun j ↦ cubeRestrict P 4 (face13HiMap j)) b) = 0 := by
      rw [pderivFrac_aeval_div 7 _ a b hprops4.2.1, Fin.sum_univ_four]
      change (aeval _ (wronsk4 0 a b) * pderivFrac 7 (solCoord P 6) +
        aeval _ (wronsk4 1 a b) * pderivFrac 7 (solCoord P 11) +
        aeval _ (wronsk4 2 a b) * pderivFrac 7 (solCoord P 13) +
        aeval _ (wronsk4 3 a b) * pderivFrac 7 (solCoord P 15)) / _ = 0
      rw [h7_free 6 (by decide), h7_free 11 (by decide), mul_zero, mul_zero, zero_add, zero_add]
      have hW3 : aeval (fun j ↦ cubeRestrict P 4 (face13HiMap j)) (wronsk4 3 a b) ≠ 0 := hprops4.2.2.1
      have hnum : aeval (fun j ↦ cubeRestrict P 4 (face13HiMap j)) (wronsk4 2 a b) * pderivFrac 7 (solCoord P 13) +
          aeval (fun j ↦ cubeRestrict P 4 (face13HiMap j)) (wronsk4 3 a b) * pderivFrac 7 (solCoord P 15) = 0 := by
        dsimp only [slopeR] at h7_hi4_zero; field_simp [hW3] at h7_hi4_zero; linear_combination h7_hi4_zero
      rw [hnum, zero_div]
    have hPhi_lo : pderivFrac 7 (aeval (fun j ↦ cubeRestrict P 4 (face13LoMap j)) a /
        aeval (fun j ↦ cubeRestrict P 4 (face13LoMap j)) b) = 0 := by
      have hmob := congrArg (pderivFrac 7) hprops4.2.2.2.2
      rw [hPhi_hi, pderivFrac_div, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
        pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_C] at hmob
      have hden_ne : (algebraMap K (RatF (Fin 11) K) r *
          (aeval (fun j ↦ cubeRestrict P 4 (face13LoMap j)) a /
            aeval (fun j ↦ cubeRestrict P 4 (face13LoMap j)) b) + algebraMap K _ s) ^ 2 ≠ 0 :=
        pow_ne_zero 2 hprops4.2.2.2.1
      have hnum : algebraMap K (RatF (Fin 11) K) (p * s - q * r) *
          pderivFrac 7 (aeval (fun j ↦ cubeRestrict P 4 (face13LoMap j)) a /
            aeval (fun j ↦ cubeRestrict P 4 (face13LoMap j)) b) = 0 := by
        have h0 := (div_eq_zero_iff.mp hmob.symm).resolve_right hden_ne
        rw [map_sub, map_mul, map_mul]; linear_combination h0
      exact (mul_eq_zero.mp hnum).resolve_left ((map_ne_zero _).mpr hdet)
    have hB_lo4 : aeval (fun j ↦ cubeRestrict P 4 (face13LoMap j)) b ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg 4 (by decide) (by decide) hb0
    rw [pderivFrac_aeval_div 7 _ a b hB_lo4, Fin.sum_univ_four] at hPhi_lo
    have hnum0 := (div_eq_zero_iff.mp hPhi_lo).resolve_right (pow_ne_zero 2 hB_lo4)
    change aeval _ (wronsk4 0 a b) * pderivFrac 7 (solCoord P 1) +
      aeval _ (wronsk4 1 a b) * pderivFrac 7 (solCoord P 5) +
      aeval _ (wronsk4 2 a b) * pderivFrac 7 (solCoord P 7) +
      aeval _ (wronsk4 3 a b) * pderivFrac 7 (solCoord P 12) = 0 at hnum0
    rw [(face13_pderiv_init 7 1 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 5 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 7 (by decide)).trans (if_pos rfl)] at hnum0
    have hinjL4 := aeval_cube_lo_injective hirr hMA hvars hreg 4 (emb := face13LoMap) (by decide) (by decide)
    have hr_lo4 : aeval (fun j ↦ cubeRestrict P 4 (face13LoMap j)) (wronsk4 2 a b) /
        aeval (fun j ↦ cubeRestrict P 4 (face13LoMap j)) (wronsk4 3 a b) =
        algebraMap K _ m * evalUnivar pn qn (solCoord P 7) / evalUnivar pn qn (solCoord P 12) := by
      rw [← liftEval4to11_slope4 _ hinjL4, hr_univar, map_div₀, map_mul, AlgHom.commutes,
        liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
    have hW3 : aeval (fun j ↦ cubeRestrict P 4 (face13LoMap j)) (wronsk4 3 a b) ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg 4 (by decide) (by decide) (wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all 3))
    have hg12 := hg_ne11 12
    field_simp [hW3, hg12] at hr_lo4 ⊢
    refine mul_left_cancel₀ hW3 ?_
    linear_combination evalUnivar pn qn (solCoord P 12) * hnum0 - hr_lo4
  -- Step 4: Mixed partial `pderivFrac_comm 5 7 (solCoord P 12)` kills `∂_3 B23 = 0`!
  have hy12_5 : pderivFrac 5 (solCoord P 12) = -evH 1 (slope4 1 a b) := by
    have hhi0 := face_coupled_hi_deriv_zero hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 1 5 (fun j ↦ by
        fin_cases j
        · exact (face13_pderiv_init 5 0 (by decide)).trans (if_neg (by decide))
        · exact (face13_pderiv_init 5 1 (by decide)).trans (if_neg (by decide))
        · exact (face13_pderiv_init 5 4 (by decide)).trans (if_neg (by decide))
        · exact (face13_pderiv_init 5 7 (by decide)).trans (if_neg (by decide)))
    rw [Fin.sum_univ_four] at hhi0
    change aeval _ (wronsk4 0 a b) * pderivFrac 5 (solCoord P 2) +
      aeval _ (wronsk4 1 a b) * pderivFrac 5 (solCoord P 5) +
      aeval _ (wronsk4 2 a b) * pderivFrac 5 (solCoord P 9) +
      aeval _ (wronsk4 3 a b) * pderivFrac 5 (solCoord P 12) = 0 at hhi0
    rw [(face13_pderiv_init 5 2 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 5 5 (by decide)).trans (if_pos rfl),
      (face13_pderiv_init 5 9 (by decide)).trans (if_neg (by decide))] at hhi0
    have hW3 : aeval (fun j ↦ cubeRestrict P 1 (face13HiMap j)) (wronsk4 3 a b) ≠ 0 :=
      (face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
        (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 1).2.2.1
    dsimp only [evH]; rw [liftEval4to11_slope4]
    field_simp [hW3]; linear_combination hhi0
  have hcomm := pderivFrac_comm 5 7 (solCoord P 12)
  rw [hy12_7, hy12_5] at hcomm
  have h5_7 : pderivFrac 5 (evalUnivar pn qn (solCoord P 7)) = 0 := by
    rw [pderivFrac_evalUnivar, (face13_pderiv_init 5 7 (by decide)).trans (if_neg (by decide)), mul_zero]
  have h7_ev1 : pderivFrac 7 (-evH 1 (slope4 1 a b)) =
      -evH 1 (pderivFrac 3 (slope4 1 a b)) * pderivFrac 7 (solCoord P 12) := by
    rw [pderivFrac_neg, pderivFrac_liftEval4to11, Fin.sum_univ_four]
    change -(evH 1 (pderivFrac 0 (slope4 1 a b)) * pderivFrac 7 (solCoord P 2) +
      evH 1 (pderivFrac 1 (slope4 1 a b)) * pderivFrac 7 (solCoord P 5) +
      evH 1 (pderivFrac 2 (slope4 1 a b)) * pderivFrac 7 (solCoord P 9) +
      evH 1 (pderivFrac 3 (slope4 1 a b)) * pderivFrac 7 (solCoord P 12)) = _
    rw [(face13_pderiv_init 7 2 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 5 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 9 (by decide)).trans (if_neg (by decide))]; ring
  rw [h7_ev1, pderivFrac_div, pderivFrac_mul, pderivFrac_neg, pderivFrac_C, h5_7,
    pderivFrac_evalUnivar 5, hy12_5, hy12_7] at hcomm
  have hg7 := hg_ne11 7; have hg12 := hg_ne11 12
  have hm_ne : algebraMap K (RatF (Fin 11) K) m ≠ 0 := (map_ne_zero _).mpr hm0
  have hgp_eq : evalUnivar (pn.derivative * qn - pn * qn.derivative) (qn ^ 2) (solCoord P 12) =
      evH 1 (pderivFrac 3 (evalUnivar pn qn (toRat (X 3)))) := by
    rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one]
    exact (liftEval4to11_evalUnivar _ (hinj_hi 1) 3 _ _).symm
  have hg12_eq : evalUnivar pn qn (solCoord P 12) = evH 1 (evalUnivar pn qn (toRat (X 3))) :=
    (liftEval4to11_evalUnivar _ (hinj_hi 1) 3 pn qn).symm
  field_simp [hg12] at hcomm
  have hfac : algebraMap K _ m * evalUnivar pn qn (solCoord P 7) *
      (evH 1 (pderivFrac 3 (slope4 1 a b)) * evalUnivar pn qn (solCoord P 12) +
        evH 1 (slope4 1 a b) * evalUnivar (pn.derivative * qn - pn * qn.derivative) (qn ^ 2) (solCoord P 12)) = 0 := by
    linear_combination -hcomm
  have hqg3 : evH 1 (pderivFrac 3 (slope4 1 a b * evalUnivar pn qn (toRat (X 3)))) = 0 := by
    rw [pderivFrac_mul, map_add, map_mul, map_mul, ← hg12_eq, ← hgp_eq]
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hm_ne hg7)
  have h3_zero : pderivFrac 3 (slope4 1 a b * evalUnivar pn qn (toRat (X 3))) = 0 :=
    liftEval4to11_injective _ (hinj_hi 1) (hqg3.trans (map_zero _).symm)
  have hqg_simp : slope4 1 a b * evalUnivar pn qn (toRat (X 3)) =
      algebraMap K _ k * B * evalUnivar pn qn (toRat (X 1)) / B23 := by
    rw [hq_B]; have hg3 := hg_ne4 3; field_simp [hB23_0, hg3]
  rw [hqg_simp, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, hB3,
    pderivFrac_evalUnivar 3 pn qn (toRat (X 1)), pderivFrac_toRat, pderiv_X,
    Pi.single_eq_of_ne (by decide), toRat_zero] at h3_zero
  simp only [zero_mul, mul_zero, add_zero, zero_sub] at h3_zero
  have hnum0 := neg_eq_zero.mp ((div_eq_zero_iff.mp h3_zero).resolve_right (pow_ne_zero 2 hB23_0))
  exact hB23_3_ne ((mul_eq_zero.mp hnum0).resolve_left
    (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hk0) hB0) (hg_ne4 1)))

/-- Shorthand for evaluating a univariate rational function `jp / jq` at `X t : RatF (Fin 4) K`. -/
private def evalJ4 (jp jq : Polynomial K) (t : Fin 4) : RatF (Fin 4) K :=
  evalUnivar jp jq (toRat (X t : MvPolynomial (Fin 4) K))

/-- Shorthand for evaluating `(jp' * jq - jp * jq') / jq^2` at `X t : RatF (Fin 4) K`. -/
private def evalJp4 (jp jq : Polynomial K) (t : Fin 4) : RatF (Fin 4) K :=
  evalUnivar (jp.derivative * jq - jp * jq.derivative) (jq ^ 2)
    (toRat (X t : MvPolynomial (Fin 4) K))

set_option maxHeartbeats 600000 in
/-- **Pure 4-Variable Frobenius Solution when `∂₀ F ≠ 0 ∧ ∂₀ A ≠ 0`**:
forces `m = k` and extracts a non-constant univariate rational function `J = evalUnivar jp jq`
and constants `cK, dK, cM, dM : K` with `cK * (k + 1) = 0`, `cM * (k + 1) = 0`,
`dK * (cM + 1) = dM * (cK + 1)`, giving explicit rational formulas for `slope4 1` and `slope4 2`! -/
theorem face13_frobenius_both_ne [CharZero K]
    {a b : MvPolynomial (Fin 4) K} (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {k m : K} {F A : RatF (Fin 4) K}
    (hk0 : k ≠ 0) (hm0 : m ≠ 0) (hF0 : F ≠ 0) (hA0 : A ≠ 0)
    (hF2 : pderivFrac 2 F = 0) (hF3 : pderivFrac 3 F = 0)
    (hA1 : pderivFrac 1 A = 0) (hA3 : pderivFrac 3 A = 0)
    (hq_eq : slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * F / rat4Swap σ0123 F)
    (hr_eq : slope4 2 a b = algebraMap K (RatF (Fin 4) K) m * A / rat4Swap σ0213 A)
    (hF0_ne : pderivFrac 0 F ≠ 0) (hA0_ne : pderivFrac 0 A ≠ 0) :
    m = k ∧ ∃ (jp jq : Polynomial K) (cK dK cM dM : K),
      jp ≠ 0 ∧ jq ≠ 0 ∧ jp.derivative * jq - jp * jq.derivative ≠ 0 ∧
      cK * (k + 1) = 0 ∧ cM * (k + 1) = 0 ∧ dK * (cM + 1) = dM * (cK + 1) ∧
      (evalJ4 jp jq 0 + algebraMap K _ cK * evalJ4 jp jq 1 + algebraMap K _ dK) ≠ 0 ∧
      (evalJ4 jp jq 0 + algebraMap K _ cM * evalJ4 jp jq 2 + algebraMap K _ dM) ≠ 0 ∧
      slope4 1 a b = algebraMap K _ k *
        ((evalJ4 jp jq 2 + algebraMap K _ cK * evalJ4 jp jq 3 + algebraMap K _ dK) /
         (evalJ4 jp jq 0 + algebraMap K _ cK * evalJ4 jp jq 1 + algebraMap K _ dK)) *
        (evalJp4 jp jq 1 / evalJp4 jp jq 3) ∧
      slope4 2 a b = algebraMap K _ k *
        ((evalJ4 jp jq 1 + algebraMap K _ cM * evalJ4 jp jq 3 + algebraMap K _ dM) /
         (evalJ4 jp jq 0 + algebraMap K _ cM * evalJ4 jp jq 2 + algebraMap K _ dM)) *
        (evalJp4 jp jq 2 / evalJp4 jp jq 3) := by
  let G : RatF (Fin 4) K := 1 / F
  let H : RatF (Fin 4) K := 1 / A
  let G23 : RatF (Fin 4) K := rat4Swap σ0123 G
  let H13 : RatF (Fin 4) K := rat4Swap σ0213 H
  have hG0 : G ≠ 0 := div_ne_zero one_ne_zero hF0
  have hH0 : H ≠ 0 := div_ne_zero one_ne_zero hA0
  have hG23_0 : G23 ≠ 0 := fun h0 ↦ hG0 (rat4Swap_injective σ0123 (h0.trans (map_zero _).symm))
  have hH13_0 : H13 ≠ 0 := fun h0 ↦ hH0 (rat4Swap_injective σ0213 (h0.trans (map_zero _).symm))
  have hG2 : pderivFrac 2 G = 0 := by dsimp only [G]; rw [pderivFrac_div, pderivFrac_one, hF2]; ring
  have hG3 : pderivFrac 3 G = 0 := by dsimp only [G]; rw [pderivFrac_div, pderivFrac_one, hF3]; ring
  have hH1 : pderivFrac 1 H = 0 := by dsimp only [H]; rw [pderivFrac_div, pderivFrac_one, hA1]; ring
  have hH3 : pderivFrac 3 H = 0 := by dsimp only [H]; rw [pderivFrac_div, pderivFrac_one, hA3]; ring
  have hG0_ne : pderivFrac 0 G ≠ 0 := by
    dsimp only [G]; rw [pderivFrac_div, pderivFrac_one, zero_mul, one_mul, zero_sub]
    exact div_ne_zero (neg_ne_zero.mpr hF0_ne) (pow_ne_zero 2 hF0)
  have hH0_ne : pderivFrac 0 H ≠ 0 := by
    dsimp only [H]; rw [pderivFrac_div, pderivFrac_one, zero_mul, one_mul, zero_sub]
    exact div_ne_zero (neg_ne_zero.mpr hA0_ne) (pow_ne_zero 2 hA0)
  have hG23_0f : pderivFrac 0 G23 = 0 := by
    dsimp only [G23]; rw [pderivFrac_rat4Swap]; change rat4Swap σ0123 (pderivFrac 2 G) = 0; rw [hG2, map_zero]
  have hG23_1f : pderivFrac 1 G23 = 0 := by
    dsimp only [G23]; rw [pderivFrac_rat4Swap]; change rat4Swap σ0123 (pderivFrac 3 G) = 0; rw [hG3, map_zero]
  have hH13_0f : pderivFrac 0 H13 = 0 := by
    dsimp only [H13]; rw [pderivFrac_rat4Swap]; change rat4Swap σ0213 (pderivFrac 1 H) = 0; rw [hH1, map_zero]
  have hH13_2f : pderivFrac 2 H13 = 0 := by
    dsimp only [H13]; rw [pderivFrac_rat4Swap]; change rat4Swap σ0213 (pderivFrac 3 H) = 0; rw [hH3, map_zero]
  have hqG : slope4 1 a b = algebraMap K _ k * G23 / G := by
    dsimp only [G, G23]; rw [hq_eq, map_div₀, map_one]; field_simp [hF0]
  have hrH : slope4 2 a b = algebraMap K _ m * H13 / H := by
    dsimp only [H, H13]; rw [hr_eq, map_div₀, map_one]; field_simp [hA0]
  -- Step 1: `frobenius_4var 1 2 / (q4 * r4) = 0`!
  have hfrob_div : algebraMap K _ k * pderivFrac 2 G23 * H - algebraMap K _ m * pderivFrac 1 H13 * G +
      algebraMap K _ k * algebraMap K _ m * (pderivFrac 3 H13 * G23 - H13 * pderivFrac 3 G23) = 0 := by
    have hf := frobenius_4var (a := a) (b := b) hb0 (hpd_all 3) 1 2
    rw [hqG, hrH] at hf
    have hq2 : pderivFrac 2 (algebraMap K _ k * G23 / G) = algebraMap K _ k * pderivFrac 2 G23 / G := by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hG2]; field_simp [hG0]; ring
    have hr1 : pderivFrac 1 (algebraMap K _ m * H13 / H) = algebraMap K _ m * pderivFrac 1 H13 / H := by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hH1]; field_simp [hH0]; ring
    have hq3 : pderivFrac 3 (algebraMap K _ k * G23 / G) = algebraMap K _ k * pderivFrac 3 G23 / G := by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hG3]; field_simp [hG0]; ring
    have hr3 : pderivFrac 3 (algebraMap K _ m * H13 / H) = algebraMap K _ m * pderivFrac 3 H13 / H := by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hH3]; field_simp [hH0]; ring
    rw [hq2, hr1, hq3, hr3] at hf
    field_simp [hG0, hH0] at hf
    linear_combination hf
  -- Step 2: Differentiate `hfrob_div` wrt `u_0` → `k * ∂_2 G23 * ∂_0 H = m * ∂_1 H13 * ∂_0 G`!
  have hstar : algebraMap K _ k * pderivFrac 2 G23 * pderivFrac 0 H =
      algebraMap K _ m * pderivFrac 1 H13 * pderivFrac 0 G := by
    have h0 := congrArg (pderivFrac 0) hfrob_div
    have h20 : pderivFrac 0 (pderivFrac 2 G23) = 0 := by rw [pderivFrac_comm, hG23_0f, pderivFrac_zero]
    have h10 : pderivFrac 0 (pderivFrac 1 H13) = 0 := by rw [pderivFrac_comm, hH13_0f, pderivFrac_zero]
    have h3H0 : pderivFrac 0 (pderivFrac 3 H13) = 0 := by rw [pderivFrac_comm, hH13_0f, pderivFrac_zero]
    have h3G0 : pderivFrac 0 (pderivFrac 3 G23) = 0 := by rw [pderivFrac_comm, hG23_0f, pderivFrac_zero]
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_sub,
      pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C,
      h20, h10, h3H0, h3G0, hG23_0f, hH13_0f] at h0
    linear_combination h0
  -- Step 3: Multiplicatively separate `∂_0 G` and `∂_0 H` via `sep_mul_2var_of_log_deriv_free`!
  have hG23_2_ne : pderivFrac 2 G23 ≠ 0 := by
    intro h0; apply hG0_ne; dsimp only [G23] at h0; rw [pderivFrac_rat4Swap] at h0
    exact rat4Swap_injective σ0123 (h0.trans (map_zero _).symm)
  have hH13_1_ne : pderivFrac 1 H13 ≠ 0 := by
    intro h0; apply hH0_ne; dsimp only [H13] at h0; rw [pderivFrac_rat4Swap] at h0
    exact rat4Swap_injective σ0213 (h0.trans (map_zero _).symm)
  have h0_GH_rat : pderivFrac 0 (pderivFrac 0 G / pderivFrac 0 H) = 0 := by
    have hrat : pderivFrac 0 G / pderivFrac 0 H =
        algebraMap K _ k * pderivFrac 2 G23 / (algebraMap K _ m * pderivFrac 1 H13) := by
      field_simp [hH0_ne, hH13_1_ne, (map_ne_zero _).mpr hm0]; linear_combination -hstar
    have h20 : pderivFrac 0 (pderivFrac 2 G23) = 0 := by rw [pderivFrac_comm, hG23_0f, pderivFrac_zero]
    have h10 : pderivFrac 0 (pderivFrac 1 H13) = 0 := by rw [pderivFrac_comm, hH13_0f, pderivFrac_zero]
    rw [hrat, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C, h20, h10]; ring
  have hlogG : pderivFrac 1 (pderivFrac 0 (pderivFrac 0 G) / pderivFrac 0 G) = 0 := by
    have hlog_eq : pderivFrac 0 (pderivFrac 0 G) / pderivFrac 0 G =
        pderivFrac 0 (pderivFrac 0 H) / pderivFrac 0 H := by
      rw [pderivFrac_div] at h0_GH_rat
      have hnum := (div_eq_zero_iff.mp h0_GH_rat).resolve_right (pow_ne_zero 2 hH0_ne)
      field_simp [hG0_ne, hH0_ne]; linear_combination hnum
    have h1H : pderivFrac 1 (pderivFrac 0 H) = 0 := by rw [pderivFrac_comm, hH1, pderivFrac_zero]
    have h10H : pderivFrac 1 (pderivFrac 0 (pderivFrac 0 H)) = 0 := by rw [pderivFrac_comm, h1H, pderivFrac_zero]
    rw [hlog_eq, pderivFrac_div, h1H, h10H]; ring
  have hlogH : pderivFrac 2 (pderivFrac 0 (pderivFrac 0 H) / pderivFrac 0 H) = 0 := by
    have hlog_eq : pderivFrac 0 (pderivFrac 0 H) / pderivFrac 0 H =
        pderivFrac 0 (pderivFrac 0 G) / pderivFrac 0 G := by
      rw [pderivFrac_div] at h0_GH_rat
      have hnum := (div_eq_zero_iff.mp h0_GH_rat).resolve_right (pow_ne_zero 2 hH0_ne)
      field_simp [hG0_ne, hH0_ne]; linear_combination -hnum
    have h2G : pderivFrac 2 (pderivFrac 0 G) = 0 := by rw [pderivFrac_comm, hG2, pderivFrac_zero]
    have h20G : pderivFrac 2 (pderivFrac 0 (pderivFrac 0 G)) = 0 := by rw [pderivFrac_comm, h2G, pderivFrac_zero]
    rw [hlog_eq, pderivFrac_div, h2G, h20G]; ring
  obtain ⟨φG, χ, hφG0, hχ0, hφG_f, hχ_f, hG_sep⟩ := sep_mul_2var_of_log_deriv_free 2 3 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hG0_ne
    (by rw [pderivFrac_comm, hG2, pderivFrac_zero]) (by rw [pderivFrac_comm, hG3, pderivFrac_zero]) hlogG
  obtain ⟨ψH, φH, hψH0, hφH0, hψH_f, hφH_f, hH_sep⟩ := sep_mul_2var_of_log_deriv_free 1 3 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hH0_ne
    (by rw [pderivFrac_comm, hH1, pderivFrac_zero]) (by rw [pderivFrac_comm, hH3, pderivFrac_zero]) hlogH
  have hχ_φH : ∃ cφ : K, cφ ≠ 0 ∧ χ = algebraMap K _ cφ * φH := by
    have hpd : ∀ t : Fin 4, pderivFrac t (χ / φH) = 0 := fun t ↦ by
      by_cases ht0 : t = 0
      · subst ht0
        have h0_eq := h0_GH_rat
        rw [hG_sep, hH_sep, pderivFrac_div, pderivFrac_mul, pderivFrac_mul,
          hφG_f 0 (by decide), hψH_f 0 (by decide)] at h0_eq
        have hnum := (div_eq_zero_iff.mp h0_eq).resolve_right (pow_ne_zero 2 (mul_ne_zero hψH0 hφH0))
        rw [pderivFrac_div]
        have hnum2 : pderivFrac 0 χ * φH - χ * pderivFrac 0 φH = 0 :=
          (mul_eq_zero.mp (show φG * ψH * (pderivFrac 0 χ * φH - χ * pderivFrac 0 φH) = 0 by
            linear_combination hnum)).resolve_left (mul_ne_zero hφG0 hψH0)
        rw [hnum2, zero_div]
      · rw [pderivFrac_div, hχ_f t ht0, hφH_f t ht0]; ring
    obtain ⟨cφ, hcφ⟩ := exists_const_of_pderivFrac_eq_zero hpd
    have hcφ0 : cφ ≠ 0 := fun h0 ↦ hχ0 (by rw [h0, map_zero] at hcφ; exact (div_eq_zero_iff.mp hcφ).resolve_right hφH0)
    exact ⟨cφ, hcφ0, by rw [← hcφ, div_mul_cancel₀ _ hφH0]⟩
  obtain ⟨cφ, hcφ0, hχ_eq⟩ := hχ_φH
  obtain ⟨pφ, qφ, hpφ0, hqφ0, hφH_univar⟩ := exists_univar_rat4 0 hφH0 hφH_f
  let φ := fun t : Fin 4 ↦ evalUnivar pφ qφ (toRat (X t : MvPolynomial (Fin 4) K))
  have hφ_ne : ∀ t : Fin 4, φ t ≠ 0 := fun t ↦
    evalUnivar_ne_zero_of_pderivFrac (u := t)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero) hpφ0 hqφ0
  have hφ_free : ∀ s t : Fin 4, s ≠ t → pderivFrac s (φ t) = 0 := fun s t hst ↦ by
    dsimp only [φ]; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X,
      Pi.single_eq_of_ne hst.symm, toRat_zero]; ring
  have hG_sep' : pderivFrac 0 G = (algebraMap K _ cφ * φG) * φ 0 := by
    rw [hG_sep, hχ_eq, hφH_univar]; ring
  have hH_sep' : pderivFrac 0 H = ψH * φ 0 := by rw [hH_sep, hφH_univar]
  have hG23_sep : pderivFrac 2 G23 = (algebraMap K _ cφ * rat4Swap σ0123 φG) * φ 2 := by
    dsimp only [G23]; rw [pderivFrac_rat4Swap]
    change rat4Swap σ0123 (pderivFrac 0 G) = _
    rw [hG_sep', map_mul, map_mul, AlgHom.commutes, rat4Swap_evalUnivar]; rfl
  have hH13_sep : pderivFrac 1 H13 = rat4Swap σ0213 ψH * φ 1 := by
    dsimp only [H13]; rw [pderivFrac_rat4Swap]
    change rat4Swap σ0213 (pderivFrac 0 H) = _
    rw [hH_sep', map_mul, rat4Swap_evalUnivar]; rfl
  rw [hG_sep', hH_sep', hG23_sep, hH13_sep] at hstar
  have hstar2 : algebraMap K _ k * (algebraMap K _ cφ * rat4Swap σ0123 φG) * (ψH * φ 2) =
      algebraMap K _ m * (rat4Swap σ0213 ψH) * ((algebraMap K _ cφ * φG) * φ 1) := by
    exact mul_right_cancel₀ (hφ_ne 0) (by linear_combination hstar :
      (algebraMap K _ k * (algebraMap K _ cφ * rat4Swap σ0123 φG) * (ψH * φ 2)) * φ 0 =
      (algebraMap K _ m * (rat4Swap σ0213 ψH) * ((algebraMap K _ cφ * φG) * φ 1)) * φ 0)
  have hψφ_const : ∃ a2 : K, a2 ≠ 0 ∧ ψH * φ 2 = algebraMap K _ a2 := by
    have hpd : ∀ t : Fin 4, pderivFrac t (ψH * φ 2) = 0 := fun t ↦ by
      by_cases ht2 : t = 2
      · subst ht2
        have h2 := congrArg (pderivFrac 2) hstar2
        have h2_2 : pderivFrac 2 (rat4Swap σ0123 φG) = 0 := by
          rw [pderivFrac_rat4Swap]; change rat4Swap σ0123 (pderivFrac 0 φG) = 0; rw [hφG_f 0 (by decide), map_zero]
        have h3_2 : pderivFrac 2 (rat4Swap σ0213 ψH) = 0 := by
          rw [pderivFrac_rat4Swap]; change rat4Swap σ0213 (pderivFrac 3 ψH) = 0; rw [hψH_f 3 (by decide), map_zero]
        rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C, h2_2,
          pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
          pderivFrac_C, pderivFrac_C, h3_2, hφG_f 2 (by decide), hφ_free 2 1 (by decide)] at h2
        simp only [zero_mul, mul_zero, zero_add, add_zero] at h2
        have hne_pre : algebraMap K _ k * (algebraMap K _ cφ * rat4Swap σ0123 φG) ≠ 0 :=
          mul_ne_zero ((map_ne_zero _).mpr hk0) (mul_ne_zero ((map_ne_zero _).mpr hcφ0)
            (fun h0 ↦ hφG0 (rat4Swap_injective σ0123 (h0.trans (map_zero _).symm))))
        rw [pderivFrac_mul]; exact (mul_eq_zero.mp h2).resolve_left hne_pre
      · rw [pderivFrac_mul, hψH_f t ht2, hφ_free t 2 ht2]; ring
    obtain ⟨a2, ha2⟩ := exists_const_of_pderivFrac_eq_zero hpd
    have ha2_0 : a2 ≠ 0 := fun h0 ↦ mul_ne_zero hψH0 (hφ_ne 2) (by rw [ha2, h0, map_zero])
    exact ⟨a2, ha2_0, ha2⟩
  have hφGφ_const : ∃ a1 : K, a1 ≠ 0 ∧ (algebraMap K _ cφ * φG) * φ 1 = algebraMap K _ a1 := by
    have hpd : ∀ t : Fin 4, pderivFrac t ((algebraMap K _ cφ * φG) * φ 1) = 0 := fun t ↦ by
      by_cases ht1 : t = 1
      · subst ht1
        have h1 := congrArg (pderivFrac 1) hstar2
        have h1_1 : pderivFrac 1 (rat4Swap σ0123 φG) = 0 := by
          rw [pderivFrac_rat4Swap]; change rat4Swap σ0123 (pderivFrac 3 φG) = 0; rw [hφG_f 3 (by decide), map_zero]
        have h2_1 : pderivFrac 1 (rat4Swap σ0213 ψH) = 0 := by
          rw [pderivFrac_rat4Swap]; change rat4Swap σ0213 (pderivFrac 0 ψH) = 0; rw [hψH_f 0 (by decide), map_zero]
        have h3_1 : pderivFrac 1 (ψH * φ 2) = 0 := by
          rw [pderivFrac_mul, hψH_f 1 (by decide), hφ_free 1 2 (by decide)]; ring
        rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_C, h1_1, h3_1,
          pderivFrac_mul, pderivFrac_mul, pderivFrac_C, h2_1] at h1
        simp only [zero_mul, mul_zero, zero_add, add_zero] at h1
        have hne_pre : algebraMap K _ m * rat4Swap σ0213 ψH ≠ 0 :=
          mul_ne_zero ((map_ne_zero _).mpr hm0)
            (fun h0 ↦ hψH0 (rat4Swap_injective σ0213 (h0.trans (map_zero _).symm)))
        exact (mul_eq_zero.mp h1.symm).resolve_left hne_pre
      · rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_C, hφG_f t ht1, hφ_free t 1 ht1]; ring
    obtain ⟨a1, ha1⟩ := exists_const_of_pderivFrac_eq_zero hpd
    have ha1_0 : a1 ≠ 0 := fun h0 ↦ mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hcφ0) hφG0) (hφ_ne 1)
      (by rw [ha1, h0, map_zero])
    exact ⟨a1, ha1_0, ha1⟩
  obtain ⟨a2, ha2_0, ha2_eq⟩ := hψφ_const
  obtain ⟨a1, ha1_0, ha1_eq⟩ := hφGφ_const
  have hm_eq_k : m = k := by
    have h1_s : algebraMap K _ cφ * rat4Swap σ0123 φG = algebraMap K _ a1 / φ 3 := by
      have h := congrArg (rat4Swap σ0123) ha1_eq
      rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, rat4Swap_evalUnivar] at h
      have hσ1 : σ0123 1 = 3 := by decide
      rw [hσ1] at h; exact eq_div_of_mul_eq (hφ_ne 3) h
    have h2_s : rat4Swap σ0213 ψH = algebraMap K _ a2 / φ 3 := by
      have h := congrArg (rat4Swap σ0213) ha2_eq
      rw [map_mul, AlgHom.commutes, rat4Swap_evalUnivar] at h
      have hσ2 : σ0213 2 = 3 := by decide
      rw [hσ2] at h; exact eq_div_of_mul_eq (hφ_ne 3) h
    rw [ha2_eq, ha1_eq, h1_s, h2_s] at hstar2
    have hnum : algebraMap K (RatF (Fin 4) K) (k - m) *
        (algebraMap K _ a1 * algebraMap K _ a2 / φ 3) = 0 := by
      rw [map_sub]; linear_combination hstar2
    have h0 := (mul_eq_zero.mp hnum).resolve_right
      (div_ne_zero (mul_ne_zero ((map_ne_zero _).mpr ha1_0) ((map_ne_zero _).mpr ha2_0)) (hφ_ne 3))
    exact (sub_eq_zero.mp ((algebraMap K (RatF (Fin 4) K)).injective (h0.trans (map_zero _).symm))).symm
  -- Step 4: Extract `J(u_0)` via specialization of `φ(1) * G / a1` at `(u_1, u_2) = (c1, c2_0)`!
  let PG : RatF (Fin 4) K := φ 1 * G / algebraMap K _ a1
  have hPG0 : pderivFrac 0 PG = φ 0 := by
    dsimp only [PG]; rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hG_sep', hφ_free 0 1 (by decide)]
    have ha1' : algebraMap K (RatF (Fin 4) K) a1 ≠ 0 := (map_ne_zero _).mpr ha1_0
    field_simp [ha1']
    linear_combination φ 0 * algebraMap K _ a1 * ha1_eq
  have hPG_2 : pderivFrac 2 PG = 0 := by
    dsimp only [PG]; rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hG2, hφ_free 2 1 (by decide)]; ring
  have hPG_3 : pderivFrac 3 PG = 0 := by
    dsimp only [PG]; rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hG3, hφ_free 3 1 (by decide)]; ring
  obtain ⟨nP, dP, hdP_ne, -, hnP_v, hdP_v, hPG_nd⟩ :=
    exists_vars_subset_of_pderivFrac_eq_zero (S := ({0, 1} : Finset (Fin 4))) (f := PG) (fun t ht ↦ by
      fin_cases t <;> simp at ht
      · exact hPG_2
      · exact hPG_3)
  obtain ⟨c1, c2_0, hc1⟩ := exists_specTwo_ne_zero 1 2 (by decide) hdP_ne
  let J0 : RatF (Fin 4) K := toRat (specTwo 1 2 c1 c2_0 nP) / toRat (specTwo 1 2 c1 c2_0 dP)
  have hJ0_free : ∀ t : Fin 4, t ≠ 0 → pderivFrac t J0 = 0 := fun t ht0 ↦ by
    dsimp only [J0]; rw [pderivFrac_div_toRat t _ _ hc1]
    have hnot' : ∀ r : MvPolynomial (Fin 4) K, r.vars ⊆ {0, 1} → t ∉ (specTwo 1 2 c1 c2_0 r).vars := fun r hrv hmem ↦ by
      by_cases ht1 : t = 1
      · subst ht1; exact (notMem_vars_specTwo 1 2 c1 c2_0 r).1 hmem
      · by_cases ht2 : t = 2
        · subst ht2; exact (notMem_vars_specTwo 1 2 c1 c2_0 r).2 hmem
        · have ht3 : t = 3 := by fin_cases t <;> simp_all
          subst ht3
          have h3not : (3 : Fin 4) ∉ r.vars := fun h ↦ by have := hrv h; simp at this
          have hsp_v : (specTwo 1 2 c1 c2_0 r).vars ⊆ r.vars := by
            intro w hw
            by_contra hwnot
            have hpd := pderiv_eq_zero_of_notMem_vars hwnot
            have h0 := congrArg (specTwo 1 2 c1 c2_0) hpd
            rw [map_zero, ← pderiv_specTwo (show w ≠ 1 from fun h ↦ (notMem_vars_specTwo 1 2 c1 c2_0 r).1 (h ▸ hw))
              (show w ≠ 2 from fun h ↦ (notMem_vars_specTwo 1 2 c1 c2_0 r).2 (h ▸ hw)) c1 c2_0] at h0
            obtain ⟨m0, hm0, hm0w⟩ := (mem_vars_iff_mem_support w).mp hw
            have hm0w_pos : 0 < m0 w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm0w)
            let m' : Fin 4 →₀ ℕ := m0 - Finsupp.single w 1
            have hc0 : (pderiv w (specTwo 1 2 c1 c2_0 r)).coeff m' = 0 := by rw [h0]; simp
            rw [coeff_pderiv] at hc0
            have hadd : m' + Finsupp.single w 1 = m0 := by
              ext x; by_cases hx : x = w
              · subst hx; simp [m']; omega
              · simp [m', Finsupp.single_eq_of_ne hx]
            rw [hadd] at hc0
            exact (mem_support_iff.mp hm0) ((mul_eq_zero.mp hc0).resolve_right (by exact_mod_cast Nat.succ_ne_zero (m' w)))
          exact h3not (hsp_v hmem)
    rw [pderiv_eq_zero_of_notMem_vars (hnot' nP hnP_v), pderiv_eq_zero_of_notMem_vars (hnot' dP hdP_v),
      toRat_zero]; ring
  have hJ0_deriv : pderivFrac 0 J0 = φ 0 := by
    have hae_toRat : ∀ p0 : Polynomial K,
        Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 4) K)) p0 =
          toRat (Polynomial.aeval (X 0 : MvPolynomial (Fin 4) K) p0) := fun p0 ↦ by
      induction p0 using Polynomial.induction_on' with
      | add x y hx hy => rw [map_add, map_add, hx, hy, toRat_add]
      | monomial n c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, toRat_mul]
        have hpow : toRat ((X 0 : MvPolynomial (Fin 4) K) ^ n) = toRat (X 0) ^ n :=
          map_pow (algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K)) (X 0) n
        rw [hpow]; rfl
    have hpoly_eq : toRat (pderiv 0 nP * dP - nP * pderiv 0 dP) / toRat (dP ^ 2) =
        toRat (Polynomial.aeval (X 0 : MvPolynomial (Fin 4) K) pφ) /
          toRat (Polynomial.aeval (X 0 : MvPolynomial (Fin 4) K) qφ) := by
      have h1 := hPG0
      rw [hPG_nd, pderivFrac_div_toRat 0 nP dP hdP_ne, ← toRat_mul, ← toRat_mul, ← toRat_sub, ← map_pow] at h1
      rw [h1]; unfold φ evalUnivar; rw [hae_toRat, hae_toRat]
    have hqφ_ne : Polynomial.aeval (X 0 : MvPolynomial (Fin 4) K) qφ ≠ 0 := fun h0 ↦ by
      have hae : Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 4) K)) qφ = 0 := by
        rw [hae_toRat, h0, toRat_zero]
      exact poly_aeval_ne_zero_of_pderivFrac (u := 0)
        (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero) hqφ0 hae
    have hcross : (pderiv 0 nP * dP - nP * pderiv 0 dP) * Polynomial.aeval (X 0) qφ =
        Polynomial.aeval (X 0) pφ * dP ^ 2 := by
      rw [div_eq_div_iff (toRat_ne_zero_iff.mpr (pow_ne_zero 2 hdP_ne)) (toRat_ne_zero_iff.mpr hqφ_ne),
        ← toRat_mul, ← toRat_mul] at hpoly_eq
      exact toRat_injective hpoly_eq
    have hsp := congrArg (specTwo 1 2 c1 c2_0) hcross
    have hsp_poly : ∀ p0 : Polynomial K,
        specTwo 1 2 c1 c2_0 (Polynomial.aeval (X 0 : MvPolynomial (Fin 4) K) p0) =
          Polynomial.aeval (X 0 : MvPolynomial (Fin 4) K) p0 := fun p0 ↦ by
      induction p0 using Polynomial.induction_on' with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | monomial n c =>
        rw [Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow]
        simp [specTwo]
    simp only [map_mul, map_sub, map_pow, hsp_poly,
      ← pderiv_specTwo (j0 := 1) (j1 := 2) (i := 0) (by decide) (by decide) c1 c2_0] at hsp
    dsimp only [J0]
    rw [pderivFrac_div_toRat 0 _ _ hc1, ← toRat_mul, ← toRat_mul, ← toRat_sub, ← map_pow]
    unfold φ evalUnivar; rw [hae_toRat, hae_toRat]
    rw [div_eq_div_iff (toRat_ne_zero_iff.mpr (pow_ne_zero 2 hc1)) (toRat_ne_zero_iff.mpr hqφ_ne),
      ← toRat_mul, ← toRat_mul, hsp]
  have hJ0_ne : J0 ≠ 0 := fun h0 ↦ hφ_ne 0 (by rw [← hJ0_deriv, h0, pderivFrac_zero])
  obtain ⟨jp, jq, hjp0, hjq0, hJ0_univar⟩ := exists_univar_rat4 0 hJ0_ne hJ0_free
  let J := fun t : Fin 4 ↦ evalUnivar jp jq (toRat (X t : MvPolynomial (Fin 4) K))
  let Jp := fun t : Fin 4 ↦ evalUnivar (jp.derivative * jq - jp * jq.derivative) (jq ^ 2)
    (toRat (X t : MvPolynomial (Fin 4) K))
  have hJp_eq_φ : ∀ t : Fin 4, Jp t = φ t := fun t ↦ by
    have h0 : Jp 0 = φ 0 := by
      rw [← hJ0_deriv, hJ0_univar, pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X,
        Pi.single_eq_same, toRat_one, mul_one]
    have h := congrArg (rat4Swap (Equiv.swap 0 t)) h0
    dsimp only [Jp, φ] at h ⊢
    rw [rat4Swap_evalUnivar, rat4Swap_evalUnivar, Equiv.swap_apply_left] at h
    exact h
  have hjp_deriv_ne : jp.derivative * jq - jp * jq.derivative ≠ 0 := fun h0 ↦ by
    have : Jp 0 = 0 := by dsimp only [Jp, evalUnivar]; rw [h0, map_zero, zero_div]
    rw [hJp_eq_φ 0] at this; exact hφ_ne 0 this
  -- Now `α := PG - J 0` depends ONLY on `u_1`, and `β := φ 2 * H / a2 - J 0` depends ONLY on `u_2`!
  let α1 : RatF (Fin 4) K := PG - J 0
  let β2 : RatF (Fin 4) K := φ 2 * H / algebraMap K _ a2 - J 0
  have hα1_f : ∀ t : Fin 4, t ≠ 1 → pderivFrac t α1 = 0 := fun t ht1 ↦ by
    dsimp only [α1, J]; rw [pderivFrac_sub]
    match t with
    | 0 => rw [hPG0, ← hJ0_univar, hJ0_deriv, sub_self]
    | 1 => exact absurd rfl ht1
    | 2 => rw [hPG_2, ← hJ0_univar, hJ0_free 2 (by decide), sub_self]
    | 3 => rw [hPG_3, ← hJ0_univar, hJ0_free 3 (by decide), sub_self]
  have hβ2_f : ∀ t : Fin 4, t ≠ 2 → pderivFrac t β2 = 0 := fun t ht2 ↦ by
    dsimp only [β2, J]; rw [pderivFrac_sub]
    have hPH0 : pderivFrac 0 (φ 2 * H / algebraMap K _ a2) = φ 0 := by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hH_sep', hφ_free 0 2 (by decide)]
      have ha2' : algebraMap K (RatF (Fin 4) K) a2 ≠ 0 := (map_ne_zero _).mpr ha2_0
      field_simp [ha2']
      linear_combination φ 0 * algebraMap K _ a2 * ha2_eq
    match t with
    | 0 => rw [hPH0, ← hJ0_univar, hJ0_deriv, sub_self]
    | 1 => rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hH1, hφ_free 1 2 (by decide),
        ← hJ0_univar, hJ0_free 1 (by decide)]; ring
    | 2 => exact absurd rfl ht2
    | 3 => rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hH3, hφ_free 3 2 (by decide),
        ← hJ0_univar, hJ0_free 3 (by decide)]; ring
  -- Express `G, G23, H, H13` via `J, α1, β2` and plug into `hfrob_div`!
  let α3 : RatF (Fin 4) K := rat4Swap σ0123 α1
  let β3 : RatF (Fin 4) K := rat4Swap σ0213 β2
  have hG_expr : G = algebraMap K _ a1 * (J 0 + α1) / φ 1 := by
    have h1 : J 0 + α1 = PG := by dsimp only [α1]; ring
    rw [h1]; dsimp only [PG]
    have ha1' : algebraMap K (RatF (Fin 4) K) a1 ≠ 0 := (map_ne_zero _).mpr ha1_0
    field_simp [ha1', hφ_ne 1]
  have hH_expr : H = algebraMap K _ a2 * (J 0 + β2) / φ 2 := by
    have h1 : J 0 + β2 = φ 2 * H / algebraMap K _ a2 := by dsimp only [β2]; ring
    rw [h1]
    have ha2' : algebraMap K (RatF (Fin 4) K) a2 ≠ 0 := (map_ne_zero _).mpr ha2_0
    field_simp [ha2', hφ_ne 2]
  have hG23_expr : G23 = algebraMap K _ a1 * (J 2 + α3) / φ 3 := by
    dsimp only [G23, α3]; rw [hG_expr, map_div₀, map_mul, map_add, AlgHom.commutes,
      rat4Swap_evalUnivar, rat4Swap_evalUnivar]; rfl
  have hH13_expr : H13 = algebraMap K _ a2 * (J 1 + β3) / φ 3 := by
    dsimp only [H13, β3]; rw [hH_expr, map_div₀, map_mul, map_add, AlgHom.commutes,
      rat4Swap_evalUnivar, rat4Swap_evalUnivar]; rfl
  have hα3_f : ∀ t : Fin 4, t ≠ 3 → pderivFrac t α3 = 0 := fun t ht3 ↦ by
    dsimp only [α3]; rw [pderivFrac_rat4Swap]
    have hne : σ0123.symm t ≠ 1 := fun h ↦ ht3 (by
      have := congrArg σ0123 h; rw [Equiv.apply_symm_apply] at this; exact this)
    rw [hα1_f _ hne, map_zero]
  have hβ3_f : ∀ t : Fin 4, t ≠ 3 → pderivFrac t β3 = 0 := fun t ht3 ↦ by
    dsimp only [β3]; rw [pderivFrac_rat4Swap]
    have hne : σ0213.symm t ≠ 2 := fun h ↦ ht3 (by
      have := congrArg σ0213 h; rw [Equiv.apply_symm_apply] at this; exact this)
    rw [hβ2_f _ hne, map_zero]
  -- Plug into `hfrob_div`: cancels `a1 * a2 * k / φ(3)` to give the exact 6-term miracle equation!
  have hJ_pd : ∀ t : Fin 4, pderivFrac t (J t) = φ t := fun t ↦ by
    dsimp only [J]; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one]
    exact hJp_eq_φ t
  have hJ_pd_ne : ∀ (s t : Fin 4), s ≠ t → pderivFrac s (J t) = 0 := fun s t hst ↦ by
    dsimp only [J]; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hst.symm, toRat_zero, mul_zero]
  have hmiracle : -algebraMap K _ k * J 1 * pderivFrac 3 α3 + algebraMap K _ k * J 2 * pderivFrac 3 β3 +
      algebraMap K _ k * (α3 * pderivFrac 3 β3 - β3 * pderivFrac 3 α3) - α1 * φ 3 + β2 * φ 3 = 0 := by
    rw [hm_eq_k, hG_expr, hH_expr, hG23_expr, hH13_expr] at hfrob_div
    have h2G : pderivFrac 2 (algebraMap K _ a1 * (J 2 + α3) / φ 3) = algebraMap K _ a1 * φ 2 / φ 3 := by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd 2, hα3_f 2 (by decide), hφ_free 2 3 (by decide)]
      have h3 := hφ_ne 3; field_simp [h3]; ring
    have h1H : pderivFrac 1 (algebraMap K _ a2 * (J 1 + β3) / φ 3) = algebraMap K _ a2 * φ 1 / φ 3 := by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd 1, hβ3_f 1 (by decide), hφ_free 1 3 (by decide)]
      have h3 := hφ_ne 3; field_simp [h3]; ring
    have h3G : pderivFrac 3 (algebraMap K _ a1 * (J 2 + α3) / φ 3) =
        algebraMap K _ a1 * (pderivFrac 3 α3 * φ 3 - (J 2 + α3) * pderivFrac 3 (φ 3)) / φ 3 ^ 2 := by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd_ne 3 2 (by decide)]; ring
    have h3H : pderivFrac 3 (algebraMap K _ a2 * (J 1 + β3) / φ 3) =
        algebraMap K _ a2 * (pderivFrac 3 β3 * φ 3 - (J 1 + β3) * pderivFrac 3 (φ 3)) / φ 3 ^ 2 := by
      rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd_ne 3 1 (by decide)]; ring
    rw [h2G, h1H, h3G, h3H] at hfrob_div
    have h1 := hφ_ne 1; have h2 := hφ_ne 2; have h3 := hφ_ne 3
    have hka : algebraMap K (RatF (Fin 4) K) k * algebraMap K _ a1 * algebraMap K _ a2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hk0) ((map_ne_zero _).mpr ha1_0)) ((map_ne_zero _).mpr ha2_0)
    field_simp [h1, h2, h3] at hfrob_div
    have hfac : algebraMap K _ k * algebraMap K _ a1 * algebraMap K _ a2 * φ 3 *
        (-algebraMap K _ k * J 1 * pderivFrac 3 α3 + algebraMap K _ k * J 2 * pderivFrac 3 β3 +
          algebraMap K _ k * (α3 * pderivFrac 3 β3 - β3 * pderivFrac 3 α3) - α1 * φ 3 + β2 * φ 3) = 0 := by
      linear_combination hfrob_div
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hka h3)
  -- Step 5: Read off `α(x) = cK * J(x) + dK`, `β(x) = cM * J(x) + dM`, `cK*(k+1) = 0`, `cM*(k+1) = 0`,
  -- and `dK*(cM + 1) = dM*(cK + 1)` from `hmiracle`!
  have h1_mir := congrArg (pderivFrac 1) hmiracle
  rw [pderivFrac_zero, pderivFrac_add, pderivFrac_sub, pderivFrac_add, pderivFrac_add,
    pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
    pderivFrac_mul, pderivFrac_C, pderivFrac_neg, pderivFrac_C,
    hJ_pd 1, hJ_pd_ne 1 2 (by decide), hβ2_f 1 (by decide),
    show pderivFrac 1 (pderivFrac 3 α3) = 0 by rw [pderivFrac_comm, hα3_f 1 (by decide), pderivFrac_zero],
    show pderivFrac 1 (pderivFrac 3 β3) = 0 by rw [pderivFrac_comm, hβ3_f 1 (by decide), pderivFrac_zero],
    show pderivFrac 1 (α3 * pderivFrac 3 β3 - β3 * pderivFrac 3 α3) = 0 by
      rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, hα3_f 1 (by decide), hβ3_f 1 (by decide),
        pderivFrac_comm 1 3 β3, hβ3_f 1 (by decide), pderivFrac_comm 1 3 α3, hα3_f 1 (by decide), pderivFrac_zero]; ring,
    hφ_free 1 3 (by decide)] at h1_mir
  have hα_rel : pderivFrac 1 α1 / φ 1 = -algebraMap K _ k * (pderivFrac 3 α3 / φ 3) := by
    have h1 := hφ_ne 1; have h3 := hφ_ne 3
    field_simp [h1, h3]; linear_combination -h1_mir
  have hα_const : ∃ cK : K, pderivFrac 1 α1 / φ 1 = algebraMap K _ cK := by
    refine exists_const_of_pderivFrac_eq_zero fun t ↦ ?_
    by_cases ht1 : t = 1
    · subst ht1
      rw [hα_rel, pderivFrac_mul, pderivFrac_neg, pderivFrac_C, pderivFrac_div,
        pderivFrac_comm 1 3 α3, hα3_f 1 (by decide), pderivFrac_zero, hφ_free 1 3 (by decide)]; ring
    · rw [pderivFrac_div, pderivFrac_comm t 1 α1, hα1_f t ht1, pderivFrac_zero, hφ_free t 1 ht1]; ring
  obtain ⟨cK, hcK_eq⟩ := hα_const
  have hcK_eq3 : pderivFrac 3 α3 / φ 3 = algebraMap K _ cK := by
    have h := congrArg (rat4Swap σ0123) hcK_eq
    rw [map_div₀, AlgHom.commutes, rat4Swap_evalUnivar] at h
    have hσ1 : σ0123 1 = 3 := by decide
    have hpd3 : rat4Swap σ0123 (pderivFrac 1 α1) = pderivFrac 3 α3 := by
      dsimp only [α3]; rw [pderivFrac_rat4Swap]; rfl
    rw [hσ1, hpd3] at h; exact h
  have hcK_k : cK * (k + 1) = 0 := by
    rw [hcK_eq, hcK_eq3] at hα_rel
    have h0 : algebraMap K (RatF (Fin 4) K) (cK * (k + 1)) = 0 := by
      rw [map_mul, map_add, map_one]; linear_combination hα_rel
    exact (algebraMap K (RatF (Fin 4) K)).injective (h0.trans (map_zero _).symm)
  have hα_lin : ∃ dK : K, α1 = algebraMap K _ cK * J 1 + algebraMap K _ dK := by
    obtain ⟨dK, hdK⟩ := exists_const_of_pderivFrac_eq_zero (f := α1 - algebraMap K _ cK * J 1) (fun t ↦ by
      rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C]
      by_cases ht1 : t = 1
      · subst ht1; rw [hJ_pd 1]
        have h1 := (div_eq_iff (hφ_ne 1)).mp hcK_eq; linear_combination h1
      · rw [hα1_f t ht1, hJ_pd_ne t 1 ht1]; ring)
    exact ⟨dK, by linear_combination hdK⟩
  obtain ⟨dK, hα1_eq⟩ := hα_lin
  have h2_mir := congrArg (pderivFrac 2) hmiracle
  rw [pderivFrac_zero, pderivFrac_add, pderivFrac_sub, pderivFrac_add, pderivFrac_add,
    pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
    pderivFrac_mul, pderivFrac_C, pderivFrac_neg, pderivFrac_C,
    hJ_pd 2, hJ_pd_ne 2 1 (by decide), hα1_f 2 (by decide),
    show pderivFrac 2 (pderivFrac 3 α3) = 0 by rw [pderivFrac_comm, hα3_f 2 (by decide), pderivFrac_zero],
    show pderivFrac 2 (pderivFrac 3 β3) = 0 by rw [pderivFrac_comm, hβ3_f 2 (by decide), pderivFrac_zero],
    show pderivFrac 2 (α3 * pderivFrac 3 β3 - β3 * pderivFrac 3 α3) = 0 by
      rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, hα3_f 2 (by decide), hβ3_f 2 (by decide),
        pderivFrac_comm 2 3 β3, hβ3_f 2 (by decide), pderivFrac_comm 2 3 α3, hα3_f 2 (by decide), pderivFrac_zero]; ring,
    hφ_free 2 3 (by decide)] at h2_mir
  have hβ_rel : pderivFrac 2 β2 / φ 2 = -algebraMap K _ k * (pderivFrac 3 β3 / φ 3) := by
    have h2 := hφ_ne 2; have h3 := hφ_ne 3
    field_simp [h2, h3]; linear_combination h2_mir
  have hβ_const : ∃ cM : K, pderivFrac 2 β2 / φ 2 = algebraMap K _ cM := by
    refine exists_const_of_pderivFrac_eq_zero fun t ↦ ?_
    by_cases ht2 : t = 2
    · subst ht2
      rw [hβ_rel, pderivFrac_mul, pderivFrac_neg, pderivFrac_C, pderivFrac_div,
        pderivFrac_comm 2 3 β3, hβ3_f 2 (by decide), pderivFrac_zero, hφ_free 2 3 (by decide)]; ring
    · rw [pderivFrac_div, pderivFrac_comm t 2 β2, hβ2_f t ht2, pderivFrac_zero, hφ_free t 2 ht2]; ring
  obtain ⟨cM, hcM_eq⟩ := hβ_const
  have hcM_eq3 : pderivFrac 3 β3 / φ 3 = algebraMap K _ cM := by
    have h := congrArg (rat4Swap σ0213) hcM_eq
    rw [map_div₀, AlgHom.commutes, rat4Swap_evalUnivar] at h
    have hσ2 : σ0213 2 = 3 := by decide
    have hpd3 : rat4Swap σ0213 (pderivFrac 2 β2) = pderivFrac 3 β3 := by
      dsimp only [β3]; rw [pderivFrac_rat4Swap]; rfl
    rw [hσ2, hpd3] at h; exact h
  have hcM_k : cM * (k + 1) = 0 := by
    rw [hcM_eq, hcM_eq3] at hβ_rel
    have h0 : algebraMap K (RatF (Fin 4) K) (cM * (k + 1)) = 0 := by
      rw [map_mul, map_add, map_one]; linear_combination hβ_rel
    exact (algebraMap K (RatF (Fin 4) K)).injective (h0.trans (map_zero _).symm)
  have hβ_lin : ∃ dM : K, β2 = algebraMap K _ cM * J 2 + algebraMap K _ dM := by
    obtain ⟨dM, hdM⟩ := exists_const_of_pderivFrac_eq_zero (f := β2 - algebraMap K _ cM * J 2) (fun t ↦ by
      rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C]
      by_cases ht2 : t = 2
      · subst ht2; rw [hJ_pd 2]
        have h2 := (div_eq_iff (hφ_ne 2)).mp hcM_eq; linear_combination h2
      · rw [hβ2_f t ht2, hJ_pd_ne t 2 ht2]; ring)
    exact ⟨dM, by linear_combination hdM⟩
  obtain ⟨dM, hβ2_eq⟩ := hβ_lin
  have hα3_eq : α3 = algebraMap K _ cK * J 3 + algebraMap K _ dK := by
    dsimp only [α3]; rw [hα1_eq, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, rat4Swap_evalUnivar]; rfl
  have hβ3_eq : β3 = algebraMap K _ cM * J 3 + algebraMap K _ dM := by
    dsimp only [β3]; rw [hβ2_eq, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, rat4Swap_evalUnivar]; rfl
  have hd_rel : dK * (cM + 1) = dM * (cK + 1) := by
    have hpd3α : pderivFrac 3 α3 = algebraMap K _ cK * φ 3 :=
      (div_eq_iff (hφ_ne 3)).mp hcK_eq3
    have hpd3β : pderivFrac 3 β3 = algebraMap K _ cM * φ 3 :=
      (div_eq_iff (hφ_ne 3)).mp hcM_eq3
    rw [hpd3α, hpd3β, hα1_eq, hβ2_eq, hα3_eq, hβ3_eq] at hmiracle
    have hkcK : algebraMap K (RatF (Fin 4) K) k * algebraMap K _ cK = -algebraMap K _ cK := by
      have := congrArg (algebraMap K (RatF (Fin 4) K)) hcK_k
      rw [map_mul, map_add, map_one, map_zero] at this; linear_combination this
    have hkcM : algebraMap K (RatF (Fin 4) K) k * algebraMap K _ cM = -algebraMap K _ cM := by
      have := congrArg (algebraMap K (RatF (Fin 4) K)) hcM_k
      rw [map_mul, map_add, map_one, map_zero] at this; linear_combination this
    have hfac : algebraMap K (RatF (Fin 4) K) (dM * (cK + 1) - dK * (cM + 1)) * φ 3 = 0 := by
      rw [map_sub, map_mul, map_mul, map_add, map_add, map_one]
      linear_combination hmiracle + J 1 * φ 3 * hkcK - J 2 * φ 3 * hkcM -
        algebraMap K _ dK * φ 3 * hkcM + algebraMap K _ dM * φ 3 * hkcK
    have h0 := (mul_eq_zero.mp hfac).resolve_right (hφ_ne 3)
    exact (sub_eq_zero.mp ((algebraMap K (RatF (Fin 4) K)).injective (h0.trans (map_zero _).symm))).symm
  refine ⟨hm_eq_k, jp, jq, cK, dK, cM, dM, hjp0, hjq0, hjp_deriv_ne, hcK_k, hcM_k, hd_rel, ?_⟩
  have hdenK : J 0 + algebraMap K _ cK * J 1 + algebraMap K _ dK ≠ 0 := by
    intro h0; apply hG0; rw [hG_expr, hα1_eq]
    have h0' : J 0 + (algebraMap K _ cK * J 1 + algebraMap K _ dK) = 0 := by linear_combination h0
    rw [h0', mul_zero, zero_div]
  have hdenM : J 0 + algebraMap K _ cM * J 2 + algebraMap K _ dM ≠ 0 := by
    intro h0; apply hH0; rw [hH_expr, hβ2_eq]
    have h0' : J 0 + (algebraMap K _ cM * J 2 + algebraMap K _ dM) = 0 := by linear_combination h0
    rw [h0', mul_zero, zero_div]
  refine ⟨hdenK, hdenM, ?_, ?_⟩
  · change slope4 1 a b = algebraMap K _ k *
      ((J 2 + algebraMap K _ cK * J 3 + algebraMap K _ dK) /
       (J 0 + algebraMap K _ cK * J 1 + algebraMap K _ dK)) * (Jp 1 / Jp 3)
    rw [hqG, hG_expr, hG23_expr, hα1_eq, hα3_eq, hJp_eq_φ 1, hJp_eq_φ 3]
    have ha1' : algebraMap K (RatF (Fin 4) K) a1 ≠ 0 := (map_ne_zero _).mpr ha1_0
    have h1 := hφ_ne 1; have h3 := hφ_ne 3
    have hdenK' : J 0 + (algebraMap K _ cK * J 1 + algebraMap K _ dK) ≠ 0 := by rwa [← add_assoc]
    field_simp [ha1', h1, h3, hdenK, hdenK']; ring
  · change slope4 2 a b = algebraMap K _ k *
      ((J 1 + algebraMap K _ cM * J 3 + algebraMap K _ dM) /
       (J 0 + algebraMap K _ cM * J 2 + algebraMap K _ dM)) * (Jp 2 / Jp 3)
    rw [hrH, hm_eq_k, hH_expr, hH13_expr, hβ2_eq, hβ3_eq, hJp_eq_φ 2, hJp_eq_φ 3]
    have ha2' : algebraMap K (RatF (Fin 4) K) a2 ≠ 0 := (map_ne_zero _).mpr ha2_0
    have h2 := hφ_ne 2; have h3 := hφ_ne 3
    have hdenM' : J 0 + (algebraMap K _ cM * J 2 + algebraMap K _ dM) ≠ 0 := by rwa [← add_assoc]
    field_simp [ha2', h2, h3, hdenM, hdenM']; ring

/-- Shared 10-line kill: if `J(12) + dM = C * (J(5) + dM)` with `∂_5 C = 0` (and either `cK = 0`
or `k = -1 ∧ cM = 0`), then `J(12)` is a rational function of `(J(2), J(5), J(9))` free of `u = 0`,
contradicting `∂_0 y_12 ≠ 0`! -/
theorem face13_kill_of_J12_div_J5_free5 [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b)))
    {jp jq : Polynomial K} {k cK dK dM : K}
    (hjp0 : jp ≠ 0) (hjq0 : jq ≠ 0) (hjp_d : jp.derivative * jq - jp * jq.derivative ≠ 0)
    (hcK_k : cK * (k + 1) = 0)
    (hq_eq :
      slope4 1 a b = algebraMap K _ k *
        ((evalJ4 jp jq 2 + algebraMap K _ cK * evalJ4 jp jq 3 + algebraMap K _ dK) /
         (evalJ4 jp jq 0 + algebraMap K _ cK * evalJ4 jp jq 1 + algebraMap K _ dK)) *
        (evalJp4 jp jq 1 / evalJp4 jp jq 3))
    (hfree5 : pderivFrac 5 ((evalUnivar jp jq (solCoord P 12) + algebraMap K _ dM) /
      (evalUnivar jp jq (solCoord P 5) + algebraMap K _ dM)) = 0) : False := by
  dsimp only [evalJ4, evalJp4] at hq_eq
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  let Jv : Fin 16 → RatF (Fin 11) K := fun v ↦ evalUnivar jp jq (solCoord P v)
  let Jpv : Fin 16 → RatF (Fin 11) K := fun v ↦
    evalUnivar (jp.derivative * jq - jp * jq.derivative) (jq ^ 2) (solCoord P v)
  have hJp_ne : ∀ v : Fin 16, Jpv v ≠ 0 := fun v ↦
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec
      hjp_d (pow_ne_zero 2 hjq0)
  have hJ5d_ne : Jv 5 + algebraMap K _ dM ≠ 0 := fun h0 ↦ by
    have hpd := congrArg (pderivFrac 5) h0
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_C, add_zero, pderivFrac_evalUnivar,
      (face13_pderiv_init 5 5 (by decide)).trans (if_pos rfl), mul_one] at hpd
    exact hJp_ne 5 hpd
  have hJ2_den_ne : Jv 2 + algebraMap K _ cK * Jv 5 + algebraMap K _ dK ≠ 0 := fun h0 ↦ by
    have hpd := congrArg (pderivFrac 2) h0
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_C,
      pderivFrac_evalUnivar, pderivFrac_evalUnivar, (face13_pderiv_init 2 2 (by decide)).trans (if_pos rfl),
      (face13_pderiv_init 2 5 (by decide)).trans (if_neg (by decide))] at hpd
    simp only [mul_one, mul_zero, zero_mul, add_zero] at hpd
    exact hJp_ne 2 hpd
  -- From `cube 1`, `∂_5 y_12 = -q(hi 1)` → `∂_5 (Jv 12) = -k * (Jv 9 + cK*Jv 12 + dK)/(Jv 2 + cK*Jv 5 + dK) * Jpv 5`!
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinj1 := aeval_cube_hi_injective hirr hMA hvars hGA (emb := face13HiMap) (by decide) (by decide) (by decide) (by decide) hy7_0 1
  have hy12_5 : pderivFrac 5 (solCoord P 12) = -liftEval4to11 (fun j ↦ cubeRestrict P 1 (face13HiMap j)) hinj1 (slope4 1 a b) := by
    have hhi0 := face_coupled_hi_deriv_zero hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 1 5 (fun j ↦ by
        fin_cases j
        · exact (face13_pderiv_init 5 0 (by decide)).trans (if_neg (by decide))
        · exact (face13_pderiv_init 5 1 (by decide)).trans (if_neg (by decide))
        · exact (face13_pderiv_init 5 4 (by decide)).trans (if_neg (by decide))
        · exact (face13_pderiv_init 5 7 (by decide)).trans (if_neg (by decide)))
    rw [Fin.sum_univ_four] at hhi0
    change aeval _ (wronsk4 0 a b) * pderivFrac 5 (solCoord P 2) +
      aeval _ (wronsk4 1 a b) * pderivFrac 5 (solCoord P 5) +
      aeval _ (wronsk4 2 a b) * pderivFrac 5 (solCoord P 9) +
      aeval _ (wronsk4 3 a b) * pderivFrac 5 (solCoord P 12) = 0 at hhi0
    rw [(face13_pderiv_init 5 2 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 5 5 (by decide)).trans (if_pos rfl),
      (face13_pderiv_init 5 9 (by decide)).trans (if_neg (by decide))] at hhi0
    have hW3 : aeval (fun j ↦ cubeRestrict P 1 (face13HiMap j)) (wronsk4 3 a b) ≠ 0 :=
      (face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
        (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 1).2.2.1
    rw [liftEval4to11_slope4]; field_simp [hW3]; linear_combination hhi0
  have h5_J12 : pderivFrac 5 (Jv 12) =
      -algebraMap K _ k * ((Jv 9 + algebraMap K _ cK * Jv 12 + algebraMap K _ dK) /
        (Jv 2 + algebraMap K _ cK * Jv 5 + algebraMap K _ dK)) * Jpv 5 := by
    dsimp only [Jv, Jpv]
    rw [pderivFrac_evalUnivar, hy12_5, hq_eq]
    simp only [map_mul, map_div₀, map_add, AlgHom.commutes, liftEval4to11_evalUnivar]
    have h12ne := hJp_ne 12
    change Jpv 12 * -(algebraMap K _ k *
        ((Jv 9 + algebraMap K _ cK * Jv 12 + algebraMap K _ dK) /
         (Jv 2 + algebraMap K _ cK * Jv 5 + algebraMap K _ dK)) * (Jpv 5 / Jpv 12)) =
      -algebraMap K _ k * ((Jv 9 + algebraMap K _ cK * Jv 12 + algebraMap K _ dK) /
        (Jv 2 + algebraMap K _ cK * Jv 5 + algebraMap K _ dK)) * Jpv 5
    field_simp [h12ne]
  -- Expand `hfree5`: `∂_5 (Jv 12) * (Jv 5 + dM) = (Jv 12 + dM) * Jpv 5`!
  have hlin : (Jv 2 + algebraMap K _ dK + algebraMap K _ (k * cK * dM)) * Jv 12 =
      -algebraMap K _ k * (Jv 9 + algebraMap K _ dK) * (Jv 5 + algebraMap K _ dM) -
      algebraMap K _ dM * (Jv 2 + algebraMap K _ cK * Jv 5 + algebraMap K _ dK) := by
    change pderivFrac 5 ((Jv 12 + algebraMap K _ dM) / (Jv 5 + algebraMap K _ dM)) = 0 at hfree5
    rw [pderivFrac_div, pderivFrac_add, pderivFrac_add, pderivFrac_C, add_zero, add_zero] at hfree5
    have hnum := (div_eq_zero_iff.mp hfree5).resolve_right (pow_ne_zero 2 hJ5d_ne)
    have h5_J5 : pderivFrac 5 (Jv 5) = Jpv 5 := by
      dsimp only [Jv, Jpv]; rw [pderivFrac_evalUnivar, (face13_pderiv_init 5 5 (by decide)).trans (if_pos rfl), mul_one]
    rw [h5_J12, h5_J5] at hnum
    have hkc : algebraMap K (RatF (Fin 11) K) cK + algebraMap K _ k * algebraMap K _ cK = 0 := by
      have := congrArg (algebraMap K (RatF (Fin 11) K)) hcK_k
      rw [map_mul, map_add, map_one, map_zero] at this; linear_combination this
    field_simp [hJ2_den_ne] at hnum
    have hfac : Jpv 5 * ((Jv 2 + algebraMap K _ dK + algebraMap K _ (k * cK * dM)) * Jv 12 -
        (-algebraMap K _ k * (Jv 9 + algebraMap K _ dK) * (Jv 5 + algebraMap K _ dM) -
          algebraMap K _ dM * (Jv 2 + algebraMap K _ cK * Jv 5 + algebraMap K _ dK))) = 0 := by
      rw [map_mul, map_mul]
      linear_combination -hnum - Jpv 5 * Jv 5 * Jv 12 * hkc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (hJp_ne 5))
  -- Differentiate `hlin` wrt `u = 0`: `2, 5, 9` are FREE of `u = 0`, so `∂_0 (Jv 12) = 0`, contradicting `∂_0 y_12 ≠ 0`!
  have h0_free : ∀ v ∈ ({2, 5, 9} : Finset (Fin 16)), pderivFrac 0 (Jv v) = 0 := by
    intro v hv; dsimp only [Jv]; rw [pderivFrac_evalUnivar]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rw [(face13_pderiv_init 0 2 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 0 5 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 0 9 (by decide)).trans (if_neg (by decide)), mul_zero]
  have hcoeff_ne : Jv 2 + algebraMap K _ dK + algebraMap K _ (k * cK * dM) ≠ 0 := fun h0 ↦ by
    have hpd := congrArg (pderivFrac 2) h0
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_C, pderivFrac_C, add_zero, add_zero,
      pderivFrac_evalUnivar, (face13_pderiv_init 2 2 (by decide)).trans (if_pos rfl), mul_one] at hpd
    exact hJp_ne 2 hpd
  have h0_lin := congrArg (pderivFrac 0) hlin
  rw [pderivFrac_mul, pderivFrac_add, pderivFrac_add, pderivFrac_C, pderivFrac_C,
    pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_neg, pderivFrac_C,
    pderivFrac_add, pderivFrac_add, pderivFrac_C, pderivFrac_C,
    pderivFrac_mul, pderivFrac_C, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_C,
    h0_free 2 (by decide), h0_free 5 (by decide), h0_free 9 (by decide)] at h0_lin
  simp only [zero_mul, mul_zero, add_zero, zero_add, sub_self, neg_zero] at h0_lin
  have h0_J12 : pderivFrac 0 (Jv 12) = 0 := (mul_eq_zero.mp h0_lin).resolve_left hcoeff_ne
  dsimp only [Jv] at h0_J12; rw [pderivFrac_evalUnivar] at h0_J12
  exact pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 1 (s := 0) (by decide)
    ((mul_eq_zero.mp h0_J12).resolve_left (hJp_ne 12))

/-- Kills `cK = 0 ∧ cM = 0` in the `∂₀ F ≠ 0 ∧ ∂₀ A ≠ 0` case: `(I2')` immediately gives `∂_5 ((J12+dM)/(J5+dM)) = 0`! -/
theorem face13_kill_both_ne_c0 [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face13LoMap a * (C p * rename face13HiMap b - C r * rename face13HiMap a) -
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b)))
    {jp jq : Polynomial K} {k dK : K}
    (hk0 : k ≠ 0) (hjp0 : jp ≠ 0) (hjq0 : jq ≠ 0) (hjp_d : jp.derivative * jq - jp * jq.derivative ≠ 0)
    (hq_eq :
      slope4 1 a b = algebraMap K _ k *
        ((evalJ4 jp jq 2 + algebraMap K _ 0 * evalJ4 jp jq 3 + algebraMap K _ dK) /
         (evalJ4 jp jq 0 + algebraMap K _ 0 * evalJ4 jp jq 1 + algebraMap K _ dK)) *
        (evalJp4 jp jq 1 / evalJp4 jp jq 3))
    (hr_eq :
      slope4 2 a b = algebraMap K _ k *
        ((evalJ4 jp jq 1 + algebraMap K _ 0 * evalJ4 jp jq 3 + algebraMap K _ dK) /
         (evalJ4 jp jq 0 + algebraMap K _ 0 * evalJ4 jp jq 2 + algebraMap K _ dK)) *
        (evalJp4 jp jq 2 / evalJp4 jp jq 3)) : False := by
  have hq_eq_orig := hq_eq
  dsimp only [evalJ4, evalJp4] at hq_eq hr_eq
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  let Jv : Fin 16 → RatF (Fin 11) K := fun v ↦ evalUnivar jp jq (solCoord P v)
  let Jpv : Fin 16 → RatF (Fin 11) K := fun v ↦
    evalUnivar (jp.derivative * jq - jp * jq.derivative) (jq ^ 2) (solCoord P v)
  have hJp_ne : ∀ v : Fin 16, Jpv v ≠ 0 := fun v ↦
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec
      hjp_d (pow_ne_zero 2 hjq0)
  have hJd_ne : ∀ v : Fin 16, Jv v + algebraMap K _ dK ≠ 0 := fun v h0 ↦ by
    obtain ⟨u, hu⟩ := exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v
    have hpd := congrArg (pderivFrac u) h0
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_C, add_zero, pderivFrac_evalUnivar] at hpd
    exact mul_ne_zero (hJp_ne v) hu hpd
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinj_hi : ∀ c : Fin 8, Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (face13HiMap j))).toRingHom :=
    fun c ↦ aeval_cube_hi_injective hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) hy7_0 c
  have hI2 := (face13_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP).2.1
  have hev_q : ∀ c : Fin 8, slopeQ a b (fun j ↦ cubeRestrict P c (face13HiMap j)) =
      algebraMap K _ k * ((Jv (cubeVertex c (face13HiMap 2)) + algebraMap K _ dK) /
        (Jv (cubeVertex c (face13HiMap 0)) + algebraMap K _ dK)) *
      (Jpv (cubeVertex c (face13HiMap 1)) / Jpv (cubeVertex c (face13HiMap 3))) := fun c ↦ by
    dsimp only [slopeQ]; rw [← liftEval4to11_slope4 _ (hinj_hi c)]
    rw [hq_eq]; simp only [map_mul, map_div₀, map_add, map_zero, zero_mul, add_zero,
      AlgHom.commutes, liftEval4to11_evalUnivar]; rfl
  have hev_r : ∀ c : Fin 8, slopeR a b (fun j ↦ cubeRestrict P c (face13HiMap j)) =
      algebraMap K _ k * ((Jv (cubeVertex c (face13HiMap 1)) + algebraMap K _ dK) /
        (Jv (cubeVertex c (face13HiMap 0)) + algebraMap K _ dK)) *
      (Jpv (cubeVertex c (face13HiMap 2)) / Jpv (cubeVertex c (face13HiMap 3))) := fun c ↦ by
    dsimp only [slopeR]; rw [← liftEval4to11_slope4 _ (hinj_hi c)]
    rw [hr_eq]; simp only [map_mul, map_div₀, map_add, map_zero, zero_mul, add_zero,
      AlgHom.commutes, liftEval4to11_evalUnivar]; rfl
  dsimp only at hI2
  rw [hev_q 4, hev_r 0, hev_r 7, hev_q 3] at hI2
  have hratio : (Jv 12 + algebraMap K _ dK) / (Jv 5 + algebraMap K _ dK) =
      (Jv 13 + algebraMap K _ dK) * (Jv 3 + algebraMap K _ dK) * (Jv 9 + algebraMap K _ dK) /
      ((Jv 6 + algebraMap K _ dK) * (Jv 2 + algebraMap K _ dK) * (Jv 10 + algebraMap K _ dK)) := by
    have hk' : algebraMap K (RatF (Fin 11) K) k ≠ 0 := (map_ne_zero _).mpr hk0
    change algebraMap K _ k * ((Jv 13 + algebraMap K _ dK) / (Jv 6 + algebraMap K _ dK)) * (Jpv 11 / Jpv 15) *
        (algebraMap K _ k * ((Jv 5 + algebraMap K _ dK) / (Jv 2 + algebraMap K _ dK)) * (Jpv 8 / Jpv 11)) =
      algebraMap K _ k * ((Jv 12 + algebraMap K _ dK) / (Jv 9 + algebraMap K _ dK)) * (Jpv 14 / Jpv 15) *
        (algebraMap K _ k * ((Jv 10 + algebraMap K _ dK) / (Jv 3 + algebraMap K _ dK)) * (Jpv 8 / Jpv 14)) at hI2
    have hEq : (algebraMap K _ k ^ 2 * Jpv 8 / Jpv 15) *
        ((Jv 13 + algebraMap K _ dK) * (Jv 5 + algebraMap K _ dK) /
          ((Jv 6 + algebraMap K _ dK) * (Jv 2 + algebraMap K _ dK))) =
        (algebraMap K _ k ^ 2 * Jpv 8 / Jpv 15) *
        ((Jv 12 + algebraMap K _ dK) * (Jv 10 + algebraMap K _ dK) /
          ((Jv 9 + algebraMap K _ dK) * (Jv 3 + algebraMap K _ dK))) := by
      calc _ = algebraMap K _ k * ((Jv 13 + algebraMap K _ dK) / (Jv 6 + algebraMap K _ dK)) * (Jpv 11 / Jpv 15) *
            (algebraMap K _ k * ((Jv 5 + algebraMap K _ dK) / (Jv 2 + algebraMap K _ dK)) * (Jpv 8 / Jpv 11)) := by
              field_simp [hJd_ne 2, hJd_ne 6, hJp_ne 11, hJp_ne 15]
        _ = algebraMap K _ k * ((Jv 12 + algebraMap K _ dK) / (Jv 9 + algebraMap K _ dK)) * (Jpv 14 / Jpv 15) *
            (algebraMap K _ k * ((Jv 10 + algebraMap K _ dK) / (Jv 3 + algebraMap K _ dK)) * (Jpv 8 / Jpv 14)) := hI2
        _ = _ := by field_simp [hJd_ne 3, hJd_ne 9, hJp_ne 14, hJp_ne 15]
    have hdiv := mul_left_cancel₀ (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hk') (hJp_ne 8)) (hJp_ne 15)) hEq
    field_simp [hJd_ne 2, hJd_ne 3, hJd_ne 5, hJd_ne 6, hJd_ne 9, hJd_ne 10] at hdiv ⊢
    linear_combination -hdiv
  have h5_free : ∀ v ∈ ({2, 3, 6, 9, 10, 13} : Finset (Fin 16)), pderivFrac 5 (Jv v) = 0 := by
    intro v hv; dsimp only [Jv]; rw [pderivFrac_evalUnivar]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have h13 : pderivFrac 5 (solCoord P 13) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by intro s hs; revert s hs; decide)
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(face13_pderiv_init 5 2 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 5 3 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 5 6 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 5 9 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 5 10 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [h13, mul_zero]
  have hfree5 : pderivFrac 5 ((Jv 12 + algebraMap K _ dK) / (Jv 5 + algebraMap K _ dK)) = 0 := by
    rw [hratio, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_add, pderivFrac_add, pderivFrac_add, pderivFrac_add, pderivFrac_add, pderivFrac_add,
      pderivFrac_C, h5_free 13 (by decide), h5_free 3 (by decide), h5_free 9 (by decide),
      h5_free 6 (by decide), h5_free 2 (by decide), h5_free 10 (by decide)]; ring
  exact face13_kill_of_J12_div_J5_free5 hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP
    hjp0 hjq0 hjp_d (by ring) hq_eq_orig hfree5


end

end IntegrableSystems.CubeType.O2DirectPhase3
