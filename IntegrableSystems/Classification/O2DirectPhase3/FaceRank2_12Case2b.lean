/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2_12Case1

/-!
# O2 Direct-Proof Phase 3 — `Face12RankLE2` Case 2b Frobenius & `c = 0` Kill
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open MvPolynomial IntegrableSystems.CubeType.O2Direct IntegrableSystems.CubeType.O2DirectPhase2

noncomputable section

variable {K : Type*} [Field K]

private lemma pderivFrac_two_4 (u : Fin 4) : pderivFrac u (2 : RatF (Fin 4) K) = 0 := by
  rw [← one_add_one_eq_two, pderivFrac_add, pderivFrac_one, add_zero]

private lemma rat4Swap_one_eq (f : RatF (Fin 4) K) : rat4Swap (1 : Equiv.Perm (Fin 4)) f = f := by
  dsimp only [rat4Swap]
  induction f using Localization.induction_on with
  | H p => simp [IsLocalization.map_mk', MvPolynomial.rename_id]

/-! ## §3. Case 2b: `q4 = k * F / σ0123 F` with `∂_0 F ≠ 0` → `False` -/

/-- Shorthand for evaluating `jp / jq` at `X t : RatF (Fin 4) K`. -/
def evalJ4' (jp jq : Polynomial K) (t : Fin 4) : RatF (Fin 4) K :=
  evalUnivar jp jq (toRat (X t : MvPolynomial (Fin 4) K))

/-- Shorthand for evaluating `(jp' * jq - jp * jq') / jq^2` at `X t : RatF (Fin 4) K`. -/
def evalJp4' (jp jq : Polynomial K) (t : Fin 4) : RatF (Fin 4) K :=
  evalUnivar (jp.derivative * jq - jp * jq.derivative) (jq ^ 2)
    (toRat (X t : MvPolynomial (Fin 4) K))

set_option maxHeartbeats 600000 in
/-- **Case 2b Frobenius + `(I2)` Solver**: when `q4 = k * F / σ0123 F` with `∂_0 F ≠ 0`,
`S := r4 * G(0,2)/G(1,3)` satisfies `S_1 = q4 * S_3` from `(I2)` + `∂_6`, Frobenius `(1,2)`
solves explicitly for `1/S`, and `V_1(1/S) = 0` forces `G(x,y) = a_1 * (J(x) + c*J(y) + d)/J'(y)`,
`c * (k + 1) = 0`, and `S = k`! -/
theorem face12_case2b_frobenius [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face12LoMap a * (C p * rename face12HiMap b - C r * rename face12HiMap a) -
             rename face12LoMap b * (C s * rename face12HiMap a - C q * rename face12HiMap b)))
    {k : K} {F : RatF (Fin 4) K} (hk0 : k ≠ 0) (hF0 : F ≠ 0)
    (hF2 : pderivFrac 2 F = 0) (hF3 : pderivFrac 3 F = 0)
    (hq_eq : slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * F / rat4Swap σ0123 F)
    (hF0_ne : pderivFrac 0 F ≠ 0) :
    ∃ (jp jq : Polynomial K) (c d : K),
      jp ≠ 0 ∧ jq ≠ 0 ∧ jp.derivative * jq - jp * jq.derivative ≠ 0 ∧
      c * (k + 1) = 0 ∧
      (evalJ4' jp jq 0 + algebraMap K _ c * evalJ4' jp jq 1 + algebraMap K _ d) ≠ 0 ∧
      (evalJ4' jp jq 0 + algebraMap K _ c * evalJ4' jp jq 2 + algebraMap K _ d) ≠ 0 ∧
      slope4 1 a b = algebraMap K _ k *
        ((evalJ4' jp jq 2 + algebraMap K _ c * evalJ4' jp jq 3 + algebraMap K _ d) /
         (evalJ4' jp jq 0 + algebraMap K _ c * evalJ4' jp jq 1 + algebraMap K _ d)) *
        (evalJp4' jp jq 1 / evalJp4' jp jq 3) ∧
      slope4 2 a b = algebraMap K _ k *
        ((evalJ4' jp jq 1 + algebraMap K _ c * evalJ4' jp jq 3 + algebraMap K _ d) /
         (evalJ4' jp jq 0 + algebraMap K _ c * evalJ4' jp jq 2 + algebraMap K _ d)) *
        (evalJp4' jp jq 2 / evalJp4' jp jq 3) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  -- Clean permutations placing `(0, 1)` into `(0, 2)`, `(1, 3)`, `(2, 3)`:
  let σ02 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let σ13 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * σ0123
  let G01 : RatF (Fin 4) K := 1 / F
  let G02 : RatF (Fin 4) K := rat4Swap σ02 G01
  let G13 : RatF (Fin 4) K := rat4Swap σ13 G01
  let G23 : RatF (Fin 4) K := rat4Swap σ0123 G01
  have hG01_ne : G01 ≠ 0 := div_ne_zero one_ne_zero hF0
  have hG02_ne : G02 ≠ 0 := fun h0 ↦ hG01_ne (rat4Swap_injective σ02 (h0.trans (map_zero _).symm))
  have hG13_ne : G13 ≠ 0 := fun h0 ↦ hG01_ne (rat4Swap_injective σ13 (h0.trans (map_zero _).symm))
  have hG23_ne : G23 ≠ 0 := fun h0 ↦ hG01_ne (rat4Swap_injective σ0123 (h0.trans (map_zero _).symm))
  have hG01_2 : pderivFrac 2 G01 = 0 := by dsimp only [G01]; rw [pderivFrac_div, pderivFrac_one, hF2]; ring
  have hG01_3 : pderivFrac 3 G01 = 0 := by dsimp only [G01]; rw [pderivFrac_div, pderivFrac_one, hF3]; ring
  have hG01_0_ne : pderivFrac 0 G01 ≠ 0 := by
    dsimp only [G01]; rw [pderivFrac_div, pderivFrac_one, zero_mul, one_mul, zero_sub]
    exact div_ne_zero (neg_ne_zero.mpr hF0_ne) (pow_ne_zero 2 hF0)
  have hG02_1 : pderivFrac 1 G02 = 0 := by
    dsimp only [G02]; rw [pderivFrac_rat4Swap]; change rat4Swap σ02 (pderivFrac 2 G01) = 0; rw [hG01_2, map_zero]
  have hG02_3 : pderivFrac 3 G02 = 0 := by
    dsimp only [G02]; rw [pderivFrac_rat4Swap]; change rat4Swap σ02 (pderivFrac 3 G01) = 0; rw [hG01_3, map_zero]
  have hG13_0 : pderivFrac 0 G13 = 0 := by
    dsimp only [G13]; rw [pderivFrac_rat4Swap]; change rat4Swap σ13 (pderivFrac 2 G01) = 0; rw [hG01_2, map_zero]
  have hG13_2 : pderivFrac 2 G13 = 0 := by
    dsimp only [G13]; rw [pderivFrac_rat4Swap]; change rat4Swap σ13 (pderivFrac 3 G01) = 0; rw [hG01_3, map_zero]
  have hG23_0 : pderivFrac 0 G23 = 0 := by
    dsimp only [G23]; rw [pderivFrac_rat4Swap]; change rat4Swap σ0123 (pderivFrac 2 G01) = 0; rw [hG01_2, map_zero]
  have hG23_1 : pderivFrac 1 G23 = 0 := by
    dsimp only [G23]; rw [pderivFrac_rat4Swap]; change rat4Swap σ0123 (pderivFrac 3 G01) = 0; rw [hG01_3, map_zero]
  have hG13_1_ne : pderivFrac 1 G13 ≠ 0 := by
    intro h0; apply hG01_0_ne; dsimp only [G13] at h0; rw [pderivFrac_rat4Swap] at h0
    exact rat4Swap_injective σ13 (h0.trans (map_zero _).symm)
  have hG23_2_ne : pderivFrac 2 G23 ≠ 0 := by
    intro h0; apply hG01_0_ne; dsimp only [G23] at h0; rw [pderivFrac_rat4Swap] at h0
    exact rat4Swap_injective σ0123 (h0.trans (map_zero _).symm)
  have hqG : slope4 1 a b = algebraMap K _ k * G23 / G01 := by
    dsimp only [G01, G23]; rw [hq_eq, map_div₀, map_one]; field_simp [hF0]
  -- Step 1: Define `S := slope4 2 a b * G02 / G13`. `(I2)` gives `S(hi 1) = S(hi 6)` → `∂_6` gives `S_1 = q4 * S_3`!
  let S : RatF (Fin 4) K := slope4 2 a b * G02 / G13
  have hr_ne : slope4 2 a b ≠ 0 := by
    rw [slope4_eq_pderivFrac_div hb0 2]; exact div_ne_zero (hpd_all 2) (hpd_all 3)
  have hS_ne : S ≠ 0 := div_ne_zero (mul_ne_zero hr_ne hG02_ne) hG13_ne
  have hrS : slope4 2 a b = S * G13 / G02 := by dsimp only [S]; field_simp [hG02_ne, hG13_ne]
  have hS_frob : pderivFrac 1 S = slope4 1 a b * pderivFrac 3 S := by
    have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
      (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
    have hinj_hi : ∀ c : Fin 8, Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (face12HiMap j))).toRingHom :=
      fun c ↦ aeval_cube_hi_injective hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) hy7_0 c
    let evH : Fin 8 → (RatF (Fin 4) K →ₐ[K] RatF (Fin 11) K) :=
      fun c ↦ liftEval4to11 (fun j ↦ cubeRestrict P c (face12HiMap j)) (hinj_hi c)
    -- Show `evH 1 G13 = evH 4 G01`, `evH 6 G13 = evH 4 G23`, `evH 3 G23 = evH 6 G02`, `evH 3 G01 = evH 1 G02`!
    have hG_match : ∀ (c1 c2 : Fin 8) (τ1 τ2 : Equiv.Perm (Fin 4)),
        cubeRestrict P c1 (face12HiMap (τ1 0)) = cubeRestrict P c2 (face12HiMap (τ2 0)) →
        cubeRestrict P c1 (face12HiMap (τ1 1)) = cubeRestrict P c2 (face12HiMap (τ2 1)) →
        evH c1 (rat4Swap τ1 G01) = evH c2 (rat4Swap τ2 G01) := by
      intro c1 c2 τ1 τ2 h0 h1
      obtain ⟨nG, dG, hdG_ne, -, hnG_v, hdG_v, hG_nd⟩ :=
        exists_vars_subset_of_pderivFrac_eq_zero (S := ({0, 1} : Finset (Fin 4))) (f := G01) (fun t ht ↦ by
          fin_cases t <;> simp at ht
          · exact hG01_2
          · exact hG01_3)
      have hae_eq : ∀ q : MvPolynomial (Fin 4) K, q.vars ⊆ {0, 1} →
          aeval (fun j ↦ cubeRestrict P c1 (face12HiMap j)) (rename τ1 q) =
          aeval (fun j ↦ cubeRestrict P c2 (face12HiMap j)) (rename τ2 q) := fun q hqv ↦ by
        rw [aeval_rename, aeval_rename]
        refine aeval_congr_vars fun j hj ↦ ?_
        have hj' := hqv hj; simp at hj'
        rcases hj' with rfl | rfl
        · exact h0
        · exact h1
      simp only [hG_nd, map_div₀, rat4Swap_toRat, evH, liftEval4to11_toRat, hae_eq nG hnG_v, hae_eq dG hdG_v]
    have hm1 : evH 1 G13 = evH 4 G01 := by
      have h := hG_match 1 4 σ13 1 (congrArg (solCoord P) (by decide)) (congrArg (solCoord P) (by decide))
      rw [rat4Swap_one_eq] at h; exact h
    have hm2 : evH 6 G13 = evH 4 G23 :=
      hG_match 6 4 σ13 σ0123 (congrArg (solCoord P) (by decide)) (congrArg (solCoord P) (by decide))
    have hm3 : evH 3 G23 = evH 6 G02 :=
      hG_match 3 6 σ0123 σ02 (congrArg (solCoord P) (by decide)) (congrArg (solCoord P) (by decide))
    have hm4 : evH 3 G01 = evH 1 G02 := by
      have h := hG_match 3 1 1 σ02 (congrArg (solCoord P) (by decide)) (congrArg (solCoord P) (by decide))
      rw [rat4Swap_one_eq] at h; exact h
    obtain ⟨-, hI2, -, -⟩ := face12_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP
    dsimp only at hI2
    have hI2' : evH 4 (slope4 1 a b) * evH 1 (slope4 2 a b) = evH 6 (slope4 2 a b) * evH 3 (slope4 1 a b) := by
      dsimp only [evH, slopeQ, slopeR] at hI2 ⊢; simpa only [liftEval4to11_slope4] using hI2
    rw [hqG, hrS] at hI2'
    simp only [map_div₀, map_mul, AlgHom.commutes] at hI2'
    rw [hm1, hm2, hm3, hm4] at hI2'
    have hne : ∀ c g, g ≠ 0 → evH c g ≠ 0 := fun c g hg h0 ↦
      hg (liftEval4to11_injective _ (hinj_hi c) (h0.trans (map_zero _).symm))
    have hS16 : evH 1 S = evH 6 S := by
      have hk' : algebraMap K (RatF (Fin 11) K) k ≠ 0 := (map_ne_zero _).mpr hk0
      have h40 := hne 4 G01 hG01_ne; have h42 := hne 4 G23 hG23_ne
      have h10 := hne 1 G02 hG02_ne; have h60 := hne 6 G02 hG02_ne
      have halg : ∀ (k' g40 g42 g10 g60 s1 s6 : RatF (Fin 11) K),
          k' ≠ 0 → g40 ≠ 0 → g42 ≠ 0 → g10 ≠ 0 → g60 ≠ 0 →
          k' * g42 / g40 * (s1 * g40 / g10) = s6 * g42 / g60 * (k' * g60 / g10) → s1 = s6 := by
        intro k' g40 g42 g10 g60 s1 s6 hk hg40 hg42 hg10 hg60 h
        calc s1 = (k' * g42 / g40 * (s1 * g40 / g10)) * g10 / (k' * g42) := by field_simp [hk, hg40, hg42, hg10]
          _ = (s6 * g42 / g60 * (k' * g60 / g10)) * g10 / (k' * g42) := by rw [h]
          _ = s6 := by field_simp [hk, hg42, hg60, hg10]
      exact halg _ _ _ _ _ _ _ hk' h40 h42 h10 h60 hI2'
    -- Differentiate `hS16` wrt `u = 6`: kills `hi 1 = [4,7,9,12]`, moves ONLY `y_13, y_15` in `hi 6 = [10,13,14,15]`!
    have h6_12 : pderivFrac 6 (solCoord P 12) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 6 1 (by intro s hs; revert s hs; decide)
    have h6_14 : pderivFrac 6 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 6 3 (by intro s hs; revert s hs; decide)
    have h6_13_ne : pderivFrac 6 (solCoord P 13) ≠ 0 :=
      pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 4) (by decide)
    have h6 := congrArg (pderivFrac 6) hS16
    dsimp only [evH] at h6
    rw [pderivFrac_liftEval4to11, pderivFrac_liftEval4to11, Fin.sum_univ_four, Fin.sum_univ_four] at h6
    change _ * pderivFrac 6 (solCoord P 4) + _ * pderivFrac 6 (solCoord P 7) +
        _ * pderivFrac 6 (solCoord P 9) + _ * pderivFrac 6 (solCoord P 12) =
      _ * pderivFrac 6 (solCoord P 10) + evH 6 (pderivFrac 1 S) * pderivFrac 6 (solCoord P 13) +
        _ * pderivFrac 6 (solCoord P 14) + evH 6 (pderivFrac 3 S) * pderivFrac 6 (solCoord P 15) at h6
    rw [(face12_pderiv_init 6 4 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 6 7 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 6 9 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 6 10 (by decide)).trans (if_neg (by decide)), h6_12, h6_14] at h6
    simp only [mul_zero, zero_add, add_zero] at h6
    -- On `cube 7` (`lo 7 = [4,7,9,12]` FREE of `6`, `hi 7 = [10,13,14,15] = hi 6`), `∂_6 y_15 = -q(hi 6)*∂_6 y_13`!
    have hhi7 := face_coupled_hi_deriv_zero hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 7 6 (fun j ↦ by
        fin_cases j
        · exact (face12_pderiv_init 6 4 (by decide)).trans (if_neg (by decide))
        · exact (face12_pderiv_init 6 7 (by decide)).trans (if_neg (by decide))
        · exact (face12_pderiv_init 6 9 (by decide)).trans (if_neg (by decide))
        · exact h6_12)
    rw [Fin.sum_univ_four] at hhi7
    change aeval _ (wronsk4 0 a b) * pderivFrac 6 (solCoord P 10) +
      aeval _ (wronsk4 1 a b) * pderivFrac 6 (solCoord P 13) +
      aeval _ (wronsk4 2 a b) * pderivFrac 6 (solCoord P 14) +
      aeval _ (wronsk4 3 a b) * pderivFrac 6 (solCoord P 15) = 0 at hhi7
    rw [(face12_pderiv_init 6 10 (by decide)).trans (if_neg (by decide)), h6_14] at hhi7
    have hW3_7 := (face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 7).2.2.1
    have h6_15 : pderivFrac 6 (solCoord P 15) = -evH 6 (slope4 1 a b) * pderivFrac 6 (solCoord P 13) := by
      have hhi67 : (fun j ↦ cubeRestrict P 7 (face12HiMap j)) = (fun j ↦ cubeRestrict P 6 (face12HiMap j)) := by
        funext j; fin_cases j <;> rfl
      dsimp only [evH]; rw [liftEval4to11_slope4, ← hhi67]
      field_simp [hW3_7]; linear_combination hhi7
    rw [h6_15] at h6
    have hfac : (evH 6 (pderivFrac 1 S) - evH 6 (slope4 1 a b) * evH 6 (pderivFrac 3 S)) *
        pderivFrac 6 (solCoord P 13) = 0 := by linear_combination -h6
    have h0 := (mul_eq_zero.mp hfac).resolve_right h6_13_ne
    refine liftEval4to11_injective _ (hinj_hi 6) ?_
    rw [map_mul]; exact sub_eq_zero.mp h0
  -- Step 2: Plug `hS_frob` into `frobenius_4var 1 2` to solve explicitly for `1 / S`!
  let N : RatF (Fin 4) K :=
    algebraMap K _ k * (G13 * pderivFrac 3 G23 - G23 * pderivFrac 3 G13) + G01 * pderivFrac 1 G13
  have hinvS : 1 / S = N / (algebraMap K _ k * G02 * pderivFrac 2 G23) := by
    have hfrob := frobenius_4var (a := a) (b := b) hb0 (hpd_all 3) 1 2
    have hq2 : pderivFrac 2 (slope4 1 a b) = algebraMap K _ k * pderivFrac 2 G23 / G01 := by
      rw [hqG, pderivFrac_div, pderivFrac_mul, pderivFrac_C, hG01_2]; field_simp [hG01_ne]; ring
    have hq3 : pderivFrac 3 (slope4 1 a b) = algebraMap K _ k * pderivFrac 3 G23 / G01 := by
      rw [hqG, pderivFrac_div, pderivFrac_mul, pderivFrac_C, hG01_3]; field_simp [hG01_ne]; ring
    have hr1 : pderivFrac 1 (slope4 2 a b) = (pderivFrac 1 S * G13 + S * pderivFrac 1 G13) / G02 := by
      rw [hrS, pderivFrac_div, pderivFrac_mul, hG02_1]; field_simp [hG02_ne]; ring
    have hr3 : pderivFrac 3 (slope4 2 a b) = (pderivFrac 3 S * G13 + S * pderivFrac 3 G13) / G02 := by
      rw [hrS, pderivFrac_div, pderivFrac_mul, hG02_3]; field_simp [hG02_ne]; ring
    rw [hq2, hq3, hr1, hr3, hS_frob, hqG, hrS] at hfrob
    have hk' : algebraMap K (RatF (Fin 4) K) k ≠ 0 := (map_ne_zero _).mpr hk0
    have halg : ∀ (k' g01 g02 g13 g23 d2g23 d3g23 d1g13 d3g13 s d3s : RatF (Fin 4) K),
        k' ≠ 0 → g01 ≠ 0 → g02 ≠ 0 → d2g23 ≠ 0 → s ≠ 0 →
        k' * d2g23 / g01 - (k' * g23 / g01 * d3s * g13 + s * d1g13) / g02 +
          k' * g23 / g01 * ((d3s * g13 + s * d3g13) / g02) - s * g13 / g02 * (k' * d3g23 / g01) = 0 →
        1 / s = (k' * (g13 * d3g23 - g23 * d3g13) + g01 * d1g13) / (k' * g02 * d2g23) := by
      intro k' g01 g02 g13 g23 d2g23 d3g23 d1g13 d3g13 s d3s hk hg01 hg02 hd2 hs h
      field_simp [hk, hg01, hg02, hd2, hs] at h ⊢
      linear_combination h
    exact halg _ _ _ _ _ _ _ _ _ _ _ hk' hG01_ne hG02_ne hG23_2_ne hS_ne hfrob
  -- Step 3: Plug `hinvS` into `(1/S)_1 = q4 * (1/S)_3` → `∂_0(G01_01/G01_0) = 0` → `G01 = a1*(J0 + c*J1 + d)/Jp1`!
  have hV1_invS : pderivFrac 1 (1 / S) = slope4 1 a b * pderivFrac 3 (1 / S) := by
    rw [pderivFrac_div 1 1 S, pderivFrac_div 3 1 S, pderivFrac_one, pderivFrac_one, hS_frob]; ring
  rw [hinvS, hqG] at hV1_invS
  have hG23_21 : pderivFrac 1 (pderivFrac 2 G23) = 0 := by rw [pderivFrac_comm, hG23_1, pderivFrac_zero]
  have hN_pde : G01 * pderivFrac 2 G23 * pderivFrac 1 N -
      algebraMap K _ k * G23 * (pderivFrac 2 G23 * pderivFrac 3 N - N * pderivFrac 3 (pderivFrac 2 G23)) = 0 := by
    have hk' : algebraMap K (RatF (Fin 4) K) k ≠ 0 := (map_ne_zero _).mpr hk0
    rw [pderivFrac_div, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_C, pderivFrac_C, hG02_1, hG02_3, hG23_21] at hV1_invS
    have halg : ∀ (k' g01 g02 g23 d2 d3d2 n d1n d3n : RatF (Fin 4) K),
        k' ≠ 0 → g01 ≠ 0 → g02 ≠ 0 → d2 ≠ 0 →
        (d1n * (k' * g02 * d2) - n * ((0 * g02 + k' * 0) * d2 + k' * g02 * 0)) / (k' * g02 * d2) ^ 2 =
        k' * g23 / g01 * ((d3n * (k' * g02 * d2) - n * ((0 * g02 + k' * 0) * d2 + k' * g02 * d3d2)) / (k' * g02 * d2) ^ 2) →
        g01 * d2 * d1n - k' * g23 * (d2 * d3n - n * d3d2) = 0 := by
      intro k' g01 g02 g23 d2 d3d2 n d1n d3n hk hg01 hg02 hd2 h
      have h' : g02 * (g01 * d2 * d1n - k' * g23 * (d2 * d3n - n * d3d2)) = 0 := by
        have h1 := congrArg (fun x ↦ x * (g01 * (k' * g02 * d2) ^ 2)) h
        simp only [zero_mul, mul_zero, add_zero, sub_zero] at h1
        field_simp [hk, hg01, hg02, hd2] at h1
        linear_combination h1
      exact (mul_eq_zero.mp h').resolve_left hg02
    exact halg _ _ _ _ _ _ _ _ _ hk' hG01_ne hG02_ne hG23_2_ne hV1_invS
  -- Differentiate `hN_pde / (G23_2 * G13_1)` wrt `u_0` and divide by `G01_0 ≠ 0`!
  let M : RatF (Fin 4) K := algebraMap K _ k *
    (G23 * (pderivFrac 3 (pderivFrac 2 G23) / pderivFrac 2 G23 -
      2 * (pderivFrac 3 (pderivFrac 1 G13) / pderivFrac 1 G13)) + pderivFrac 3 G23)
  have hstep1 : 2 * G01 * (pderivFrac 1 (pderivFrac 1 G13) / pderivFrac 1 G13) + pderivFrac 1 G01 +
      G01 * (pderivFrac 0 (pderivFrac 1 G01) / pderivFrac 0 G01) + M = 0 := by
    have h1_N : pderivFrac 1 N = algebraMap K _ k * (pderivFrac 1 G13 * pderivFrac 3 G23 - G23 * pderivFrac 1 (pderivFrac 3 G13)) +
        pderivFrac 1 G01 * pderivFrac 1 G13 + G01 * pderivFrac 1 (pderivFrac 1 G13) := by
      dsimp only [N]
      have h1_3G23 : pderivFrac 1 (pderivFrac 3 G23) = 0 := by rw [pderivFrac_comm, hG23_1, pderivFrac_zero]
      rw [pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
        h1_3G23, hG23_1, pderivFrac_mul]; ring
    have h3_N : pderivFrac 3 N = algebraMap K _ k * (G13 * pderivFrac 3 (pderivFrac 3 G23) - G23 * pderivFrac 3 (pderivFrac 3 G13)) +
        G01 * pderivFrac 3 (pderivFrac 1 G13) := by
      dsimp only [N]
      rw [pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
        pderivFrac_mul, hG01_3]; ring
    have h0_free : ∀ f : RatF (Fin 4) K, pderivFrac 0 f = 0 →
        pderivFrac 0 (pderivFrac 1 f) = 0 ∧ pderivFrac 0 (pderivFrac 2 f) = 0 ∧ pderivFrac 0 (pderivFrac 3 f) = 0 :=
      fun f hf ↦ ⟨by rw [pderivFrac_comm, hf, pderivFrac_zero], by rw [pderivFrac_comm, hf, pderivFrac_zero],
        by rw [pderivFrac_comm, hf, pderivFrac_zero]⟩
    have h0_pde := congrArg (pderivFrac 0) hN_pde
    rw [h1_N, h3_N] at h0_pde
    dsimp only [N] at h0_pde
    have h0_G13 := h0_free G13 hG13_0
    have h0_G23 := h0_free G23 hG23_0
    have h0_11G13 : pderivFrac 0 (pderivFrac 1 (pderivFrac 1 G13)) = 0 := by rw [pderivFrac_comm, h0_G13.1, pderivFrac_zero]
    have h0_13G13 : pderivFrac 0 (pderivFrac 1 (pderivFrac 3 G13)) = 0 := by rw [pderivFrac_comm, h0_G13.2.2, pderivFrac_zero]
    have h0_31G13 : pderivFrac 0 (pderivFrac 3 (pderivFrac 1 G13)) = 0 := by rw [pderivFrac_comm, h0_G13.1, pderivFrac_zero]
    have h0_33G13 : pderivFrac 0 (pderivFrac 3 (pderivFrac 3 G13)) = 0 := by rw [pderivFrac_comm, h0_G13.2.2, pderivFrac_zero]
    have h0_32G23 : pderivFrac 0 (pderivFrac 3 (pderivFrac 2 G23)) = 0 := by rw [pderivFrac_comm, h0_G23.2.1, pderivFrac_zero]
    have h0_33G23 : pderivFrac 0 (pderivFrac 3 (pderivFrac 3 G23)) = 0 := by rw [pderivFrac_comm, h0_G23.2.2, pderivFrac_zero]
    rw [pderivFrac_zero, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_add, pderivFrac_add,
      pderivFrac_mul, pderivFrac_C, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
      hG13_0, hG23_0, h0_G13.1, h0_G13.2.2, h0_G23.2.1, h0_G23.2.2,
      h0_11G13, h0_13G13, h0_31G13, h0_33G13, h0_32G23, h0_33G23] at h0_pde
    rw [pderivFrac_comm 1 3 G13] at h0_pde
    dsimp only [M]
    field_simp [hG01_0_ne, hG13_1_ne, hG23_2_ne]
    linear_combination h0_pde
  -- Differentiate `hstep1` wrt `u_2`: ONLY `M` depends on `u_2` → `∂_1 (G13_13 / G13_1) = 0`!
  have hlogG01 : pderivFrac 0 (pderivFrac 1 (pderivFrac 0 G01) / pderivFrac 0 G01) = 0 := by
    have h2_s1 := congrArg (pderivFrac 2) hstep1
    have h2_0G01 : pderivFrac 2 (pderivFrac 0 G01) = 0 := by rw [pderivFrac_comm, hG01_2, pderivFrac_zero]
    have h2_1G01 : pderivFrac 2 (pderivFrac 1 G01) = 0 := by rw [pderivFrac_comm, hG01_2, pderivFrac_zero]
    have h2_01G01 : pderivFrac 2 (pderivFrac 0 (pderivFrac 1 G01)) = 0 := by rw [pderivFrac_comm, h2_1G01, pderivFrac_zero]
    have h2_1G13 : pderivFrac 2 (pderivFrac 1 G13) = 0 := by rw [pderivFrac_comm, hG13_2, pderivFrac_zero]
    have h2_11G13 : pderivFrac 2 (pderivFrac 1 (pderivFrac 1 G13)) = 0 := by rw [pderivFrac_comm, h2_1G13, pderivFrac_zero]
    have h2_31G13 : pderivFrac 2 (pderivFrac 3 (pderivFrac 1 G13)) = 0 := by rw [pderivFrac_comm, h2_1G13, pderivFrac_zero]
    have h2_lhs : pderivFrac 2 (2 * G01 * (pderivFrac 1 (pderivFrac 1 G13) / pderivFrac 1 G13) +
        pderivFrac 1 G01 + G01 * (pderivFrac 0 (pderivFrac 1 G01) / pderivFrac 0 G01)) = 0 := by
      rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul 2 (2 * G01), pderivFrac_mul 2 2 G01,
        pderivFrac_two_4, hG01_2, pderivFrac_div 2 (pderivFrac 1 (pderivFrac 1 G13)) (pderivFrac 1 G13),
        h2_11G13, h2_1G13, h2_1G01, pderivFrac_mul 2 G01, hG01_2,
        pderivFrac_div 2 (pderivFrac 0 (pderivFrac 1 G01)) (pderivFrac 0 G01), h2_01G01, h2_0G01]; ring
    rw [pderivFrac_zero, pderivFrac_add 2 _ M, h2_lhs, zero_add] at h2_s1
    dsimp only [M] at h2_s1
    rw [pderivFrac_mul 2 (algebraMap K _ k), pderivFrac_C, pderivFrac_add, pderivFrac_mul 2 G23,
      pderivFrac_sub, pderivFrac_mul 2 2, pderivFrac_two_4,
      pderivFrac_div 2 (pderivFrac 3 (pderivFrac 1 G13)) (pderivFrac 1 G13), h2_31G13, h2_1G13] at h2_s1
    simp only [zero_mul, mul_zero, zero_sub, sub_zero, zero_div, zero_add, add_zero] at h2_s1
    have h2_eq : 2 * (pderivFrac 3 (pderivFrac 1 G13) / pderivFrac 1 G13) =
        2 * (pderivFrac 3 (pderivFrac 2 G23) / pderivFrac 2 G23) +
        (G23 / pderivFrac 2 G23) * pderivFrac 2 (pderivFrac 3 (pderivFrac 2 G23) / pderivFrac 2 G23) := by
      have hk' : algebraMap K (RatF (Fin 4) K) k ≠ 0 := (map_ne_zero _).mpr hk0
      rw [pderivFrac_comm 2 3 G23] at h2_s1
      have hdiv0 := (mul_eq_zero.mp h2_s1).resolve_left hk'
      field_simp [hG23_2_ne] at hdiv0 ⊢
      linear_combination -hdiv0
    have h1_G13_log : pderivFrac 1 (pderivFrac 3 (pderivFrac 1 G13) / pderivFrac 1 G13) = 0 := by
      have h1 := congrArg (pderivFrac 1) h2_eq
      have h1_2G23 : pderivFrac 1 (pderivFrac 2 G23) = 0 := by rw [pderivFrac_comm, hG23_1, pderivFrac_zero]
      have h1_32G23 : pderivFrac 1 (pderivFrac 3 (pderivFrac 2 G23)) = 0 := by rw [pderivFrac_comm, h1_2G23, pderivFrac_zero]
      have h1_2log : pderivFrac 1 (pderivFrac 2 (pderivFrac 3 (pderivFrac 2 G23) / pderivFrac 2 G23)) = 0 := by
        rw [pderivFrac_comm, pderivFrac_div, h1_2G23, h1_32G23]; simp [pderivFrac_zero]
      rw [pderivFrac_mul 1 2, pderivFrac_two_4, pderivFrac_add, pderivFrac_mul 1 2, pderivFrac_two_4,
        pderivFrac_div 1 (pderivFrac 3 (pderivFrac 2 G23)) (pderivFrac 2 G23),
        pderivFrac_mul 1 (G23 / pderivFrac 2 G23), pderivFrac_div 1 G23 (pderivFrac 2 G23),
        hG23_1, h1_2G23, h1_32G23, h1_2log] at h1
      simp only [zero_mul, mul_zero, sub_self, zero_div, add_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
    -- Transport `h1_G13_log` back along `σ13⁻¹` (`1 ↦ 0, 3 ↦ 1`)!
    have htr : rat4Swap σ13 (pderivFrac 0 (pderivFrac 1 (pderivFrac 0 G01) / pderivFrac 0 G01)) = 0 := by
      have h1 := h1_G13_log
      dsimp only [G13] at h1
      rw [show (1 : Fin 4) = σ13 0 from by decide, show (3 : Fin 4) = σ13 1 from by decide] at h1
      rw [pderivFrac_rat4Swap, pderivFrac_rat4Swap, ← map_div₀, pderivFrac_rat4Swap] at h1
      simpa only [Equiv.symm_apply_apply] using h1
    exact rat4Swap_injective σ13 (htr.trans (map_zero _).symm)
  -- Separate `∂_0 G01 = ψ(u_1) * φ(u_0)` via `sep_mul_2var_of_log_deriv_free`!
  obtain ⟨ψ1, φ0, hψ1_ne, hφ0_ne, hψ1_f, hφ0_f, hG01_sep⟩ := sep_mul_2var_of_log_deriv_free 2 3 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hG01_0_ne
    (by rw [pderivFrac_comm, hG01_2, pderivFrac_zero]) (by rw [pderivFrac_comm, hG01_3, pderivFrac_zero])
    ((pderivFrac_log_comm 0 1 (pderivFrac 0 G01)).symm.trans hlogG01)
  obtain ⟨pφ, qφ, hpφ0, hqφ0, hφ0_univar⟩ := exists_univar_rat4 0 hφ0_ne hφ0_f
  let φ := fun t : Fin 4 ↦ evalUnivar pφ qφ (toRat (X t : MvPolynomial (Fin 4) K))
  have hφ_ne : ∀ t : Fin 4, φ t ≠ 0 := fun t ↦
    evalUnivar_ne_zero_of_pderivFrac (u := t)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero) hpφ0 hqφ0
  have hφ_free : ∀ s t : Fin 4, s ≠ t → pderivFrac s (φ t) = 0 := fun s t hst ↦ by
    dsimp only [φ]; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X,
      Pi.single_eq_of_ne hst.symm, toRat_zero]; ring
  have hG01_sep' : pderivFrac 0 G01 = ψ1 * φ 0 := by rw [hG01_sep, hφ0_univar]
  have hG13_sep : pderivFrac 1 G13 = rat4Swap σ13 ψ1 * φ 1 := by
    dsimp only [G13]; rw [pderivFrac_rat4Swap]; change rat4Swap σ13 (pderivFrac 0 G01) = _
    rw [hG01_sep', map_mul, rat4Swap_evalUnivar]; rfl
  -- Differentiate `hstep1` wrt `u_0` → `(ψ1 * φ 1)' = 0` → `ψ1 * φ 1 = a1` constant!
  have hψφ_const : ∃ a1 : K, a1 ≠ 0 ∧ ψ1 * φ 1 = algebraMap K _ a1 := by
    have h0_s1 := congrArg (pderivFrac 0) hstep1
    have h0_M : pderivFrac 0 M = 0 := by
      dsimp only [M]
      have h0_2G23 : pderivFrac 0 (pderivFrac 2 G23) = 0 := by rw [pderivFrac_comm, hG23_0, pderivFrac_zero]
      have h0_3G23 : pderivFrac 0 (pderivFrac 3 G23) = 0 := by rw [pderivFrac_comm, hG23_0, pderivFrac_zero]
      have h0_32G23 : pderivFrac 0 (pderivFrac 3 (pderivFrac 2 G23)) = 0 := by rw [pderivFrac_comm, h0_2G23, pderivFrac_zero]
      have h0_1G13 : pderivFrac 0 (pderivFrac 1 G13) = 0 := by rw [pderivFrac_comm, hG13_0, pderivFrac_zero]
      have h0_31G13 : pderivFrac 0 (pderivFrac 3 (pderivFrac 1 G13)) = 0 := by rw [pderivFrac_comm, h0_1G13, pderivFrac_zero]
      rw [pderivFrac_mul, pderivFrac_C, pderivFrac_add, pderivFrac_mul, pderivFrac_sub, pderivFrac_div,
        pderivFrac_mul, pderivFrac_two_4, pderivFrac_div, hG23_0, h0_2G23, h0_3G23, h0_32G23, h0_1G13, h0_31G13]; ring
    have hG13_log1 : pderivFrac 1 (pderivFrac 1 G13) / pderivFrac 1 G13 = pderivFrac 1 (φ 1) / φ 1 := by
      rw [hG13_sep, pderivFrac_mul]
      have h1_sψ : pderivFrac 1 (rat4Swap σ13 ψ1) = 0 := by
        rw [pderivFrac_rat4Swap]; change rat4Swap σ13 (pderivFrac 0 ψ1) = 0; rw [hψ1_f 0 (by decide), map_zero]
      rw [h1_sψ, zero_mul, zero_add]
      have hne1 : rat4Swap σ13 ψ1 ≠ 0 := fun h0 ↦ hψ1_ne (rat4Swap_injective σ13 (h0.trans (map_zero _).symm))
      field_simp [hne1, hφ_ne 1]
    have hG01_log1 : pderivFrac 0 (pderivFrac 1 G01) / pderivFrac 0 G01 = pderivFrac 1 ψ1 / ψ1 := by
      rw [pderivFrac_comm 0 1, hG01_sep', pderivFrac_mul, hφ_free 1 0 (by decide), mul_zero, add_zero]
      field_simp [hψ1_ne, hφ_ne 0]
    rw [hG13_log1, hG01_log1] at hstep1
    have h0_s1' := congrArg (pderivFrac 0) hstep1
    have h0_φ1 : pderivFrac 0 (pderivFrac 1 (φ 1) / φ 1) = 0 := by
      rw [pderivFrac_div, pderivFrac_comm 0 1, hφ_free 0 1 (by decide), pderivFrac_zero]; ring
    have h0_ψ1 : pderivFrac 0 (pderivFrac 1 ψ1 / ψ1) = 0 := by
      rw [pderivFrac_div, pderivFrac_comm 0 1, hψ1_f 0 (by decide), pderivFrac_zero]; ring
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_two_4, h0_φ1, pderivFrac_mul, h0_ψ1, h0_M, pderivFrac_comm 0 1 G01, hG01_sep',
      pderivFrac_mul, hφ_free 1 0 (by decide)] at h0_s1'
    have h1_prod : pderivFrac 1 (ψ1 * φ 1) = 0 := by
      rw [pderivFrac_mul]
      have hfac : 2 * φ 0 / φ 1 * (pderivFrac 1 ψ1 * φ 1 + ψ1 * pderivFrac 1 (φ 1)) = 0 := by
        field_simp [hψ1_ne, hφ_ne 1] at h0_s1' ⊢
        linear_combination h0_s1'
      exact (mul_eq_zero.mp hfac).resolve_left (div_ne_zero (mul_ne_zero two_ne_zero (hφ_ne 0)) (hφ_ne 1))
    obtain ⟨a1, ha1⟩ := exists_const_of_pderivFrac_eq_zero (f := ψ1 * φ 1) (fun t ↦ by
      by_cases ht1 : t = 1
      · subst ht1; exact h1_prod
      · rw [pderivFrac_mul, hψ1_f t ht1, hφ_free t 1 ht1]; ring)
    have ha1_0 : a1 ≠ 0 := fun h0 ↦ mul_ne_zero hψ1_ne (hφ_ne 1) (by rw [ha1, h0, map_zero])
    exact ⟨a1, ha1_0, ha1⟩
  obtain ⟨a1, ha1_0, ha1_eq⟩ := hψφ_const
  -- Extract `J(u_0)` from `PG := φ 1 * G01 / a1` using `specTwo` (exact same 20 lines as `FaceRank2_13`)!
  let PG : RatF (Fin 4) K := φ 1 * G01 / algebraMap K _ a1
  have hPG0 : pderivFrac 0 PG = φ 0 := by
    dsimp only [PG]; rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hG01_sep', hφ_free 0 1 (by decide)]
    have ha1' : algebraMap K (RatF (Fin 4) K) a1 ≠ 0 := (map_ne_zero _).mpr ha1_0
    field_simp [ha1']; linear_combination φ 0 * algebraMap K _ a1 * ha1_eq
  have hPG_2 : pderivFrac 2 PG = 0 := by
    dsimp only [PG]; rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hG01_2, hφ_free 2 1 (by decide)]; ring
  have hPG_3 : pderivFrac 3 PG = 0 := by
    dsimp only [PG]; rw [pderivFrac_div, pderivFrac_mul, pderivFrac_C, hG01_3, hφ_free 3 1 (by decide)]; ring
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
            intro w hw; by_contra hwnot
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
        rw [Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow]; simp [specTwo]
    simp only [map_mul, map_sub, map_pow, hsp_poly,
      ← pderiv_specTwo (j0 := 1) (j1 := 2) (i := 0) (by decide) (by decide) c1 c2_0] at hsp
    dsimp only [J0]
    rw [pderivFrac_div_toRat 0 _ _ hc1, ← toRat_mul, ← toRat_mul, ← toRat_sub, ← map_pow]
    unfold φ evalUnivar; rw [hae_toRat, hae_toRat]
    rw [div_eq_div_iff (toRat_ne_zero_iff.mpr (pow_ne_zero 2 hc1)) (toRat_ne_zero_iff.mpr hqφ_ne),
      ← toRat_mul, ← toRat_mul, hsp]
  have hJ0_ne : J0 ≠ 0 := fun h0 ↦ hφ_ne 0 (by rw [← hJ0_deriv, h0, pderivFrac_zero])
  obtain ⟨jp, jq, hjp0, hjq0, hJ0_univar⟩ := exists_univar_rat4 0 hJ0_ne hJ0_free
  let J := evalJ4' jp jq
  let Jp := evalJp4' jp jq
  have hJp_eq_φ : ∀ t : Fin 4, Jp t = φ t := fun t ↦ by
    have h0 : Jp 0 = φ 0 := by
      dsimp only [Jp, evalJp4']
      rw [← hJ0_deriv, hJ0_univar, pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X,
        Pi.single_eq_same, toRat_one, mul_one]
    have h := congrArg (rat4Swap (Equiv.swap 0 t)) h0
    dsimp only [Jp, evalJp4', φ] at h ⊢
    rw [rat4Swap_evalUnivar, rat4Swap_evalUnivar, Equiv.swap_apply_left] at h; exact h
  have hjp_deriv_ne : jp.derivative * jq - jp * jq.derivative ≠ 0 := fun h0 ↦ by
    have : Jp 0 = 0 := by dsimp only [Jp, evalJp4', evalUnivar]; rw [h0, map_zero, zero_div]
    rw [hJp_eq_φ 0] at this; exact hφ_ne 0 this
  -- `α1 := PG - J 0` depends ONLY on `u_1`, and `hstep1` collapses to `α'(1)/φ(1) + k * α'(3)/φ(3) = 0`!
  let α1 : RatF (Fin 4) K := PG - J 0
  have hα1_f : ∀ t : Fin 4, t ≠ 1 → pderivFrac t α1 = 0 := fun t ht1 ↦ by
    dsimp only [α1, J, evalJ4']; rw [pderivFrac_sub]
    match t with
    | 0 => rw [hPG0, ← hJ0_univar, hJ0_deriv, sub_self]
    | 1 => exact absurd rfl ht1
    | 2 => rw [hPG_2, ← hJ0_univar, hJ0_free 2 (by decide), sub_self]
    | 3 => rw [hPG_3, ← hJ0_univar, hJ0_free 3 (by decide), sub_self]
  let α2 : RatF (Fin 4) K := rat4Swap σ02 α1
  let α3 : RatF (Fin 4) K := rat4Swap σ0123 α1
  have hα3_f : ∀ t : Fin 4, t ≠ 3 → pderivFrac t α3 = 0 := fun t ht3 ↦ by
    dsimp only [α3]; rw [pderivFrac_rat4Swap]
    have hne : σ0123.symm t ≠ 1 := fun h ↦ ht3 (by
      have := congrArg σ0123 h; rw [Equiv.apply_symm_apply] at this; exact this)
    rw [hα1_f _ hne, map_zero]
  have hG01_ex : G01 = algebraMap K _ a1 * (J 0 + α1) / φ 1 := by
    have h1 : J 0 + α1 = PG := by dsimp only [α1]; ring
    rw [h1]; dsimp only [PG]
    have ha1' : algebraMap K (RatF (Fin 4) K) a1 ≠ 0 := (map_ne_zero _).mpr ha1_0
    field_simp [ha1', hφ_ne 1]
  have hG02_ex : G02 = algebraMap K _ a1 * (J 0 + α2) / φ 2 := by
    dsimp only [G02, α2]; rw [hG01_ex, map_div₀, map_mul, map_add, AlgHom.commutes]
    dsimp only [J, evalJ4', φ]; rw [rat4Swap_evalUnivar, rat4Swap_evalUnivar]; rfl
  have hG13_ex : G13 = algebraMap K _ a1 * (J 1 + α3) / φ 3 := by
    dsimp only [G13, α3]
    have hα_s : rat4Swap σ13 α1 = rat4Swap σ0123 α1 := by
      have hswap : rat4Swap (Equiv.swap 1 2) (rat4Swap σ0123 α1) = rat4Swap σ0123 α1 := by
        obtain ⟨na, da, hda, -, hnv, hdv, ha_nd⟩ :=
          exists_vars_subset_of_pderivFrac_eq_zero (S := ({3} : Finset (Fin 4))) (f := rat4Swap σ0123 α1)
            (fun t ht ↦ hα3_f t (by simpa using ht))
        have hfix : ∀ q : MvPolynomial (Fin 4) K, q.vars ⊆ {3} → rename (Equiv.swap 1 2) q = q := fun q hqv ↦ by
          have hsub : q ∈ supported K (↑({3} : Finset (Fin 4)) : Set (Fin 4)) := mem_supported.mpr (by exact_mod_cast hqv)
          rw [supported_eq_adjoin_X] at hsub
          refine Algebra.adjoin_induction (p := fun r _ ↦ rename (Equiv.swap 1 2) r = r) ?_ ?_ ?_ ?_ hsub
          · rintro _ ⟨u, hu, rfl⟩
            have hu3 : u = 3 := by simpa using hu
            subst hu3; rw [rename_X]; rfl
          · intro c; simp [MvPolynomial.algebraMap_eq]
          · intro x y _ _ hx hy; rw [map_add, hx, hy]
          · intro x y _ _ hx hy; rw [map_mul, hx, hy]
        rw [ha_nd, map_div₀, rat4Swap_toRat, rat4Swap_toRat, hfix na hnv, hfix da hdv]
      have hcomp : rat4Swap σ13 α1 = rat4Swap (Equiv.swap 1 2) (rat4Swap σ0123 α1) := by
        obtain ⟨na, da, -, -, -, -, ha_nd⟩ :=
          exists_vars_subset_of_pderivFrac_eq_zero (S := ({1} : Finset (Fin 4))) (f := α1)
            (fun t ht ↦ hα1_f t (by simpa using ht))
        rw [ha_nd]
        simp only [map_div₀, rat4Swap_toRat, MvPolynomial.rename_rename]
        rfl
      rw [hcomp, hswap]
    rw [hG01_ex, map_div₀, map_mul, map_add, AlgHom.commutes, hα_s]
    dsimp only [J, evalJ4', φ]; rw [rat4Swap_evalUnivar, rat4Swap_evalUnivar]; rfl
  have hG23_ex : G23 = algebraMap K _ a1 * (J 2 + α3) / φ 3 := by
    dsimp only [G23, α3]; rw [hG01_ex, map_div₀, map_mul, map_add, AlgHom.commutes]
    dsimp only [J, evalJ4', φ]; rw [rat4Swap_evalUnivar, rat4Swap_evalUnivar]; rfl
  -- Plug `hG01_ex, hG13_ex, hG23_ex` into `hstep1`: gives `α1'(1)/φ(1) + k * α3'(3)/φ(3) = 0`!
  have hJ_pd : ∀ t : Fin 4, pderivFrac t (J t) = φ t := fun t ↦ by
    dsimp only [J, evalJ4']; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one]
    exact hJp_eq_φ t
  have hJ_pd_ne : ∀ (s t : Fin 4), s ≠ t → pderivFrac s (J t) = 0 := fun s t hst ↦ by
    dsimp only [J, evalJ4']; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hst.symm, toRat_zero, mul_zero]
  have hα_rel : pderivFrac 1 α1 / φ 1 + algebraMap K _ k * (pderivFrac 3 α3 / φ 3) = 0 := by
    have ha1' : algebraMap K (RatF (Fin 4) K) a1 ≠ 0 := (map_ne_zero _).mpr ha1_0
    have h1_G01 : pderivFrac 1 G01 = algebraMap K _ a1 * (pderivFrac 1 α1 * φ 1 - (J 0 + α1) * pderivFrac 1 (φ 1)) / φ 1 ^ 2 := by
      rw [hG01_ex, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd_ne 1 0 (by decide)]; ring
    have h0_G01 : pderivFrac 0 G01 = algebraMap K _ a1 * φ 0 / φ 1 := by
      rw [hG01_ex, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd 0, hα1_f 0 (by decide),
        hφ_free 0 1 (by decide)]; field_simp [hφ_ne 1]; ring
    have h01_G01 : pderivFrac 0 (pderivFrac 1 G01) = -algebraMap K _ a1 * φ 0 * pderivFrac 1 (φ 1) / φ 1 ^ 2 := by
      rw [pderivFrac_comm 0 1, h0_G01, pderivFrac_div, pderivFrac_mul, pderivFrac_C, hφ_free 1 0 (by decide)]; ring
    have h1_G13 : pderivFrac 1 G13 = algebraMap K _ a1 * φ 1 / φ 3 := by
      rw [hG13_ex, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd 1, hα3_f 1 (by decide),
        hφ_free 1 3 (by decide)]; field_simp [hφ_ne 3]; ring
    have h11_G13 : pderivFrac 1 (pderivFrac 1 G13) = algebraMap K _ a1 * pderivFrac 1 (φ 1) / φ 3 := by
      rw [h1_G13, pderivFrac_div, pderivFrac_mul, pderivFrac_C, hφ_free 1 3 (by decide)]; field_simp [hφ_ne 3]; ring
    have h31_G13 : pderivFrac 3 (pderivFrac 1 G13) = -algebraMap K _ a1 * φ 1 * pderivFrac 3 (φ 3) / φ 3 ^ 2 := by
      rw [h1_G13, pderivFrac_div, pderivFrac_mul, pderivFrac_C, hφ_free 3 1 (by decide)]; ring
    have h2_G23 : pderivFrac 2 G23 = algebraMap K _ a1 * φ 2 / φ 3 := by
      rw [hG23_ex, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd 2, hα3_f 2 (by decide),
        hφ_free 2 3 (by decide)]; field_simp [hφ_ne 3]; ring
    have h32_G23 : pderivFrac 3 (pderivFrac 2 G23) = -algebraMap K _ a1 * φ 2 * pderivFrac 3 (φ 3) / φ 3 ^ 2 := by
      rw [h2_G23, pderivFrac_div, pderivFrac_mul, pderivFrac_C, hφ_free 3 2 (by decide)]; ring
    have h3_G23 : pderivFrac 3 G23 = algebraMap K _ a1 * (pderivFrac 3 α3 * φ 3 - (J 2 + α3) * pderivFrac 3 (φ 3)) / φ 3 ^ 2 := by
      rw [hG23_ex, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd_ne 3 2 (by decide)]; ring
    have hq_13 : pderivFrac 1 (pderivFrac 1 G13) / pderivFrac 1 G13 = pderivFrac 1 (φ 1) / φ 1 := by
      rw [h11_G13, h1_G13]; field_simp [ha1', hφ_ne 1, hφ_ne 3]
    have hq_01 : pderivFrac 0 (pderivFrac 1 G01) / pderivFrac 0 G01 = -pderivFrac 1 (φ 1) / φ 1 := by
      rw [h01_G01, h0_G01]; field_simp [ha1', hφ_ne 0, hφ_ne 1]
    have hq_32 : pderivFrac 3 (pderivFrac 2 G23) / pderivFrac 2 G23 = -pderivFrac 3 (φ 3) / φ 3 := by
      rw [h32_G23, h2_G23]; field_simp [ha1', hφ_ne 2, hφ_ne 3]
    have hq_31 : pderivFrac 3 (pderivFrac 1 G13) / pderivFrac 1 G13 = -pderivFrac 3 (φ 3) / φ 3 := by
      rw [h31_G13, h1_G13]; field_simp [ha1', hφ_ne 1, hφ_ne 3]
    dsimp only [M] at hstep1
    rw [hq_13, hq_01, hq_32, hq_31, h1_G01, h3_G23, hG01_ex, hG23_ex] at hstep1
    have h1 := hφ_ne 1; have h3 := hφ_ne 3
    have hfac : algebraMap K (RatF (Fin 4) K) a1 * (φ 1 * φ 3) *
        (pderivFrac 1 α1 * φ 3 + algebraMap K _ k * pderivFrac 3 α3 * φ 1) = 0 := by
      field_simp [h1, h3] at hstep1
      linear_combination hstep1
    have hnum := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ha1' (mul_ne_zero h1 h3))
    field_simp [h1, h3]; linear_combination hnum
  -- Extract `c, d : K` with `α1 = c * J 1 + d` and `c * (k + 1) = 0`!
  obtain ⟨c, hc_eq⟩ := exists_const_of_pderivFrac_eq_zero (f := pderivFrac 1 α1 / φ 1) (fun t ↦ by
    by_cases ht1 : t = 1
    · subst ht1
      have h1 : pderivFrac 1 α1 / φ 1 = -algebraMap K _ k * (pderivFrac 3 α3 / φ 3) := by linear_combination hα_rel
      rw [h1, pderivFrac_mul, pderivFrac_neg, pderivFrac_C, pderivFrac_div, pderivFrac_comm 1 3 α3,
        hα3_f 1 (by decide), pderivFrac_zero, hφ_free 1 3 (by decide)]; ring
    · rw [pderivFrac_div, pderivFrac_comm t 1 α1, hα1_f t ht1, pderivFrac_zero, hφ_free t 1 ht1]; ring)
  have hc_eq3 : pderivFrac 3 α3 / φ 3 = algebraMap K _ c := by
    have h := congrArg (rat4Swap σ0123) hc_eq
    rw [map_div₀, AlgHom.commutes, rat4Swap_evalUnivar] at h
    have hpd3 : rat4Swap σ0123 (pderivFrac 1 α1) = pderivFrac 3 α3 := by
      dsimp only [α3]; rw [pderivFrac_rat4Swap]; rfl
    have hσ1 : σ0123 1 = 3 := by decide
    rw [hσ1, hpd3] at h; exact h
  have hc_k : c * (k + 1) = 0 := by
    rw [hc_eq, hc_eq3] at hα_rel
    have h0 : algebraMap K (RatF (Fin 4) K) (c * (k + 1)) = 0 := by
      rw [map_mul, map_add, map_one]; linear_combination hα_rel
    exact (algebraMap K (RatF (Fin 4) K)).injective (h0.trans (map_zero _).symm)
  obtain ⟨d, hα1_eq⟩ : ∃ d : K, α1 = algebraMap K _ c * J 1 + algebraMap K _ d := by
    obtain ⟨d, hd⟩ := exists_const_of_pderivFrac_eq_zero (f := α1 - algebraMap K _ c * J 1) (fun t ↦ by
      rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C]
      by_cases ht1 : t = 1
      · subst ht1; rw [hJ_pd 1]
        have h1 := (div_eq_iff (hφ_ne 1)).mp hc_eq; linear_combination h1
      · rw [hα1_f t ht1, hJ_pd_ne t 1 ht1]; ring)
    exact ⟨d, by linear_combination hd⟩
  have hα2_eq : α2 = algebraMap K _ c * J 2 + algebraMap K _ d := by
    dsimp only [α2]; rw [hα1_eq, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
    dsimp only [J, evalJ4']; rw [rat4Swap_evalUnivar]; rfl
  have hα3_eq : α3 = algebraMap K _ c * J 3 + algebraMap K _ d := by
    dsimp only [α3]; rw [hα1_eq, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
    dsimp only [J, evalJ4']; rw [rat4Swap_evalUnivar]; rfl
  -- Plug into `hinvS`: `1 / S = 1 / k`, hence `S = k`!
  have hS_eq_k : S = algebraMap K _ k := by
    have ha1' : algebraMap K (RatF (Fin 4) K) a1 ≠ 0 := (map_ne_zero _).mpr ha1_0
    have hk' : algebraMap K (RatF (Fin 4) K) k ≠ 0 := (map_ne_zero _).mpr hk0
    have hkc : algebraMap K (RatF (Fin 4) K) k * algebraMap K _ c = -algebraMap K _ c := by
      have := congrArg (algebraMap K (RatF (Fin 4) K)) hc_k
      rw [map_mul, map_add, map_one, map_zero] at this; linear_combination this
    have h1_G13 : pderivFrac 1 G13 = algebraMap K _ a1 * φ 1 / φ 3 := by
      rw [hG13_ex, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd 1, hα3_f 1 (by decide),
        hφ_free 1 3 (by decide)]; field_simp [hφ_ne 3]; ring
    have h2_G23 : pderivFrac 2 G23 = algebraMap K _ a1 * φ 2 / φ 3 := by
      rw [hG23_ex, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd 2, hα3_f 2 (by decide),
        hφ_free 2 3 (by decide)]; field_simp [hφ_ne 3]; ring
    have h3_α3 : pderivFrac 3 α3 = algebraMap K _ c * φ 3 := (div_eq_iff (hφ_ne 3)).mp hc_eq3
    have h3_G13 : pderivFrac 3 G13 = algebraMap K _ a1 * (algebraMap K _ c * φ 3 ^ 2 - (J 1 + α3) * pderivFrac 3 (φ 3)) / φ 3 ^ 2 := by
      rw [hG13_ex, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd_ne 3 1 (by decide), h3_α3]; ring
    have h3_G23 : pderivFrac 3 G23 = algebraMap K _ a1 * (algebraMap K _ c * φ 3 ^ 2 - (J 2 + α3) * pderivFrac 3 (φ 3)) / φ 3 ^ 2 := by
      rw [hG23_ex, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_add, hJ_pd_ne 3 2 (by decide), h3_α3]; ring
    have hden2 : J 0 + algebraMap K _ c * J 2 + algebraMap K _ d ≠ 0 := by
      intro h0; apply hG02_ne; rw [hG02_ex, hα2_eq]
      have h0' : J 0 + (algebraMap K _ c * J 2 + algebraMap K _ d) = 0 := by linear_combination h0
      rw [h0', mul_zero, zero_div]
    have h1 := hφ_ne 1; have h2 := hφ_ne 2; have h3 := hφ_ne 3
    have hN_val : N = (algebraMap K _ a1 ^ 2 / φ 3) * (J 0 + algebraMap K _ c * J 2 + algebraMap K _ d) := by
      have hN1 : G13 * pderivFrac 3 G23 - G23 * pderivFrac 3 G13 =
          algebraMap K _ a1 ^ 2 * algebraMap K _ c * (J 1 - J 2) / φ 3 := by
        rw [h3_G13, h3_G23, hG13_ex, hG23_ex]; field_simp [h3]; ring
      have hN2 : G01 * pderivFrac 1 G13 =
          algebraMap K _ a1 ^ 2 * (J 0 + algebraMap K _ c * J 1 + algebraMap K _ d) / φ 3 := by
        rw [hG01_ex, h1_G13, hα1_eq]; field_simp [h1, h3]; ring
      dsimp only [N]; rw [hN1, hN2]
      field_simp [h3]
      linear_combination (J 1 - J 2) * hkc
    have hD_val : algebraMap K _ k * G02 * pderivFrac 2 G23 =
        algebraMap K _ k * (algebraMap K _ a1 ^ 2 / φ 3) * (J 0 + algebraMap K _ c * J 2 + algebraMap K _ d) := by
      rw [hG02_ex, h2_G23, hα2_eq]; field_simp [h2, h3]; ring
    rw [hN_val, hD_val] at hinvS
    have hfac_ne : (algebraMap K _ a1 ^ 2 / φ 3) * (J 0 + algebraMap K _ c * J 2 + algebraMap K _ d) ≠ 0 :=
      mul_ne_zero (div_ne_zero (pow_ne_zero 2 ha1') h3) hden2
    have hinv_eq : 1 / S = 1 / algebraMap K _ k := by
      rw [hinvS, mul_assoc]; field_simp [hk', hfac_ne]
    exact inv_injective (by simpa only [one_div] using hinv_eq)
  have hden1 : J 0 + algebraMap K _ c * J 1 + algebraMap K _ d ≠ 0 := by
    intro h0; apply hG01_ne; rw [hG01_ex, hα1_eq]
    have h0' : J 0 + (algebraMap K _ c * J 1 + algebraMap K _ d) = 0 := by linear_combination h0
    rw [h0', mul_zero, zero_div]
  have hden2 : J 0 + algebraMap K _ c * J 2 + algebraMap K _ d ≠ 0 := by
    intro h0; apply hG02_ne; rw [hG02_ex, hα2_eq]
    have h0' : J 0 + (algebraMap K _ c * J 2 + algebraMap K _ d) = 0 := by linear_combination h0
    rw [h0', mul_zero, zero_div]
  refine ⟨jp, jq, c, d, hjp0, hjq0, hjp_deriv_ne, hc_k, hden1, hden2, ?_, ?_⟩
  · change slope4 1 a b = algebraMap K _ k *
      ((J 2 + algebraMap K _ c * J 3 + algebraMap K _ d) /
       (J 0 + algebraMap K _ c * J 1 + algebraMap K _ d)) * (Jp 1 / Jp 3)
    rw [hqG, hG01_ex, hG23_ex, hα1_eq, hα3_eq, hJp_eq_φ 1, hJp_eq_φ 3]
    have ha1' : algebraMap K (RatF (Fin 4) K) a1 ≠ 0 := (map_ne_zero _).mpr ha1_0
    have hden1' : J 0 + (algebraMap K _ c * J 1 + algebraMap K _ d) ≠ 0 := by rwa [← add_assoc]
    field_simp [ha1', hφ_ne 1, hφ_ne 3, hden1, hden1']; ring
  · change slope4 2 a b = algebraMap K _ k *
      ((J 1 + algebraMap K _ c * J 3 + algebraMap K _ d) /
       (J 0 + algebraMap K _ c * J 2 + algebraMap K _ d)) * (Jp 2 / Jp 3)
    rw [hrS, hS_eq_k, hG02_ex, hG13_ex, hα2_eq, hα3_eq, hJp_eq_φ 2, hJp_eq_φ 3]
    have ha1' : algebraMap K (RatF (Fin 4) K) a1 ≠ 0 := (map_ne_zero _).mpr ha1_0
    have hden2' : J 0 + (algebraMap K _ c * J 2 + algebraMap K _ d) ≠ 0 := by rwa [← add_assoc]
    field_simp [ha1', hφ_ne 2, hφ_ne 3, hden2, hden2']; ring

/-- **Case 2b Subcase `c = 0`**: `(I4)` differentiated wrt `u = 5` forces `∂_3 (P̃ / (J3 + d)) = 0`,
then Frobenius `(0,1)` forces `P̃ = (J3 + d)/(J0 + d)`, and `(I4)` collapses to
`2 * (J12 + d) * ((J13 + d)*(J9 + d) - (J14 + d)*(J7 + d)) = 0`, contradicting `∂_1 y_13 ≠ 0`! -/
theorem face12_case2b_kill_c0 [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {p q r s κ : K} (hdet : p * s - q * r ≠ 0) (hκ0 : κ ≠ 0)
    (hP : C (p * s - q * r) * P =
      C κ * (rename face12LoMap a * (C p * rename face12HiMap b - C r * rename face12HiMap a) -
             rename face12LoMap b * (C s * rename face12HiMap a - C q * rename face12HiMap b)))
    {jp jq : Polynomial K} {k d : K}
    (hk0 : k ≠ 0) (hjp0 : jp ≠ 0) (hjq0 : jq ≠ 0) (hjp_d : jp.derivative * jq - jp * jq.derivative ≠ 0)
    (hq_eq : slope4 1 a b = algebraMap K _ k *
      ((evalJ4' jp jq 2 + algebraMap K _ 0 * evalJ4' jp jq 3 + algebraMap K _ d) /
       (evalJ4' jp jq 0 + algebraMap K _ 0 * evalJ4' jp jq 1 + algebraMap K _ d)) *
      (evalJp4' jp jq 1 / evalJp4' jp jq 3))
    (hr_eq : slope4 2 a b = algebraMap K _ k *
      ((evalJ4' jp jq 1 + algebraMap K _ 0 * evalJ4' jp jq 3 + algebraMap K _ d) /
       (evalJ4' jp jq 0 + algebraMap K _ 0 * evalJ4' jp jq 2 + algebraMap K _ d)) *
      (evalJp4' jp jq 2 / evalJp4' jp jq 3)) : False := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  let J := evalJ4' jp jq
  let Jp := evalJp4' jp jq
  let dr4 : RatF (Fin 4) K := algebraMap K _ d
  let Jv : Fin 16 → RatF (Fin 11) K := fun v ↦ evalUnivar jp jq (solCoord P v)
  let Jpv : Fin 16 → RatF (Fin 11) K := fun v ↦
    evalUnivar (jp.derivative * jq - jp * jq.derivative) (jq ^ 2) (solCoord P v)
  let dr11 : RatF (Fin 11) K := algebraMap K _ d
  have hJp_ne4 : ∀ t : Fin 4, Jp t ≠ 0 := fun t ↦
    evalUnivar_ne_zero_of_pderivFrac (u := t)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero)
      hjp_d (pow_ne_zero 2 hjq0)
  have hJp_ne11 : ∀ v : Fin 16, Jpv v ≠ 0 := fun v ↦
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec
      hjp_d (pow_ne_zero 2 hjq0)
  have hJ_pd4 : ∀ t : Fin 4, pderivFrac t (J t) = Jp t := fun t ↦ by
    dsimp only [J, Jp, evalJ4', evalJp4']
    rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one]
  have hJ_pd_ne4 : ∀ s t : Fin 4, s ≠ t → pderivFrac s (J t) = 0 := fun s t hst ↦ by
    dsimp only [J, evalJ4']; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hst.symm, toRat_zero, mul_zero]
  have hJd_ne4 : ∀ t : Fin 4, J t + dr4 ≠ 0 := fun t h0 ↦ by
    have h := congrArg (pderivFrac t) h0
    dsimp only [dr4] at h; rw [pderivFrac_zero, pderivFrac_add, pderivFrac_C, hJ_pd4, add_zero] at h
    exact hJp_ne4 t h
  have hJd_ne11 : ∀ v : Fin 16, Jv v + dr11 ≠ 0 := fun v h0 ↦ by
    obtain ⟨u, hu⟩ := exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v
    have h := congrArg (pderivFrac u) h0
    dsimp only [Jv, dr11] at h; rw [pderivFrac_zero, pderivFrac_add, pderivFrac_C, pderivFrac_evalUnivar, add_zero] at h
    exact mul_ne_zero (hJp_ne11 v) hu h
  have hq_c0 : slope4 1 a b = algebraMap K _ k * ((J 2 + dr4) / (J 0 + dr4)) * (Jp 1 / Jp 3) := by
    simpa only [map_zero, zero_mul, add_zero] using hq_eq
  have hr_c0 : slope4 2 a b = algebraMap K _ k * ((J 1 + dr4) / (J 0 + dr4)) * (Jp 2 / Jp 3) := by
    simpa only [map_zero, zero_mul, add_zero] using hr_eq
  let Pt : RatF (Fin 4) K := slope4 0 a b * Jp 3 / Jp 0
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinj_hi : ∀ c : Fin 8, Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (face12HiMap j))).toRingHom :=
    fun c ↦ aeval_cube_hi_injective hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) hy7_0 c
  let evH : Fin 8 → (RatF (Fin 4) K →ₐ[K] RatF (Fin 11) K) :=
    fun c ↦ liftEval4to11 (fun j ↦ cubeRestrict P c (face12HiMap j)) (hinj_hi c)
  -- Express `(I4)` in terms of `Pt`:
  -- `[(J13+d)(J9+d) - (J14+d)(J7+d)] * Pt(hi 1) + (J12+d)(J9+d) * Pt(hi 2) - (J12+d)(J7+d) * Pt(hi 3) = 0`!
  have hI4_Pt : ((Jv 13 + dr11) * (Jv 9 + dr11) - (Jv 14 + dr11) * (Jv 7 + dr11)) * evH 1 Pt +
      (Jv 12 + dr11) * (Jv 9 + dr11) * evH 2 Pt - (Jv 12 + dr11) * (Jv 7 + dr11) * evH 3 Pt = 0 := by
    obtain ⟨-, -, -, hI4⟩ := face12_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP
    dsimp only at hI4
    have hev_p : ∀ c : Fin 8, slopeP a b (fun j ↦ cubeRestrict P c (face12HiMap j)) =
        evH c Pt * Jpv (cubeVertex c (face12HiMap 0)) / Jpv (cubeVertex c (face12HiMap 3)) := fun c ↦ by
      have hp_Pt : slope4 0 a b = Pt * Jp 0 / Jp 3 := by dsimp only [Pt]; field_simp [hJp_ne4 0, hJp_ne4 3]
      dsimp only [slopeP, evH]; rw [← liftEval4to11_slope4 _ (hinj_hi c), hp_Pt, map_div₀, map_mul]
      dsimp only [Jp, evalJp4', Jpv]; rw [liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
      simp only [cubeRestrict]
    have hev_q : ∀ c : Fin 8, slopeQ a b (fun j ↦ cubeRestrict P c (face12HiMap j)) =
        algebraMap K _ k * ((Jv (cubeVertex c (face12HiMap 2)) + dr11) / (Jv (cubeVertex c (face12HiMap 0)) + dr11)) *
          (Jpv (cubeVertex c (face12HiMap 1)) / Jpv (cubeVertex c (face12HiMap 3))) := fun c ↦ by
      dsimp only [slopeQ]; rw [← liftEval4to11_slope4 _ (hinj_hi c), hq_c0]
      dsimp only [J, Jp, evalJ4', evalJp4', dr4, Jv, Jpv, dr11]
      simp only [map_mul, map_div₀, map_add, AlgHom.commutes, liftEval4to11_evalUnivar, cubeRestrict]
    have hev_r : ∀ c : Fin 8, slopeR a b (fun j ↦ cubeRestrict P c (face12HiMap j)) =
        algebraMap K _ k * ((Jv (cubeVertex c (face12HiMap 1)) + dr11) / (Jv (cubeVertex c (face12HiMap 0)) + dr11)) *
          (Jpv (cubeVertex c (face12HiMap 2)) / Jpv (cubeVertex c (face12HiMap 3))) := fun c ↦ by
      dsimp only [slopeR]; rw [← liftEval4to11_slope4 _ (hinj_hi c), hr_c0]
      dsimp only [J, Jp, evalJ4', evalJp4', dr4, Jv, Jpv, dr11]
      simp only [map_mul, map_div₀, map_add, AlgHom.commutes, liftEval4to11_evalUnivar, cubeRestrict]
    rw [hev_q 4, hev_q 5, hev_r 4, hev_r 5, hev_p 1, hev_p 2, hev_p 3] at hI4
    have hk' : algebraMap K (RatF (Fin 11) K) k ≠ 0 := (map_ne_zero _).mpr hk0
    have halg : ∀ (k' j7 j9 j12 j13 j14 jp4 jp12 jp13 jp14 jp15 p1 p2 p3 : RatF (Fin 11) K),
        k' ≠ 0 → j7 ≠ 0 → j9 ≠ 0 → jp4 ≠ 0 → jp12 ≠ 0 → jp13 ≠ 0 → jp14 ≠ 0 → jp15 ≠ 0 →
        (k' * (j13 / j7) * (jp12 / jp15) - k' * (j14 / j9) * (jp12 / jp15)) * (p1 * jp4 / jp12) +
          k' * (j12 / j7) * (jp13 / jp15) * (p2 * jp4 / jp13) -
          k' * (j12 / j9) * (jp14 / jp15) * (p3 * jp4 / jp14) = 0 →
        (j13 * j9 - j14 * j7) * p1 + j12 * j9 * p2 - j12 * j7 * p3 = 0 := by
      intro k' j7 j9 j12 j13 j14 jp4 jp12 jp13 jp14 jp15 p1 p2 p3 hk hj7 hj9 h4 h12 h13 h14 h15 h
      field_simp [hj7, hj9, h12, h13, h14, h15] at h
      have hfac : k' * jp4 * ((j13 * j9 - j14 * j7) * p1 + j12 * j9 * p2 - j12 * j7 * p3) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hk h4)
    exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk' (hJd_ne11 7) (hJd_ne11 9)
      (hJp_ne11 4) (hJp_ne11 12) (hJp_ne11 13) (hJp_ne11 14) (hJp_ne11 15) hI4
  -- Note `Δ := (J13+d)(J9+d) - (J14+d)(J7+d) ≠ 0` (since `∂_1` moves `y_13`, kills `7, 9, y_14`!)!
  have hΔ_ne : (Jv 13 + dr11) * (Jv 9 + dr11) - (Jv 14 + dr11) * (Jv 7 + dr11) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (pderivFrac 1) h0
    have h1_14 : pderivFrac 1 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 1 3 (by intro s hs; revert s hs; decide)
    dsimp only [Jv, dr11] at h1
    rw [pderivFrac_zero, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_add, pderivFrac_add,
      pderivFrac_add, pderivFrac_add, pderivFrac_C, pderivFrac_evalUnivar, pderivFrac_evalUnivar,
      pderivFrac_evalUnivar, pderivFrac_evalUnivar,
      (face12_pderiv_init 1 7 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 1 9 (by decide)).trans (if_neg (by decide)), h1_14] at h1
    simp only [mul_zero, zero_mul, add_zero, sub_zero] at h1
    exact mul_ne_zero (mul_ne_zero (hJp_ne11 13)
      (pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 1) (by decide))) (hJd_ne11 9) h1
  -- Differentiate `hI4_Pt / (Jv 12 + dr11)` wrt `u = 5`: ONLY `hi 1` slot 3 (`y_12`) moves!
  have hPt_div_3 : pderivFrac 3 (Pt / (J 3 + dr4)) = 0 := by
    have h5_13 : pderivFrac 5 (solCoord P 13) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by intro s hs; revert s hs; decide)
    have h5_14 : pderivFrac 5 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 5 3 (by intro s hs; revert s hs; decide)
    have h5_12_ne : pderivFrac 5 (solCoord P 12) ≠ 0 :=
      pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 1 (s := 4) (by decide)
    have hdiv : ((Jv 13 + dr11) * (Jv 9 + dr11) - (Jv 14 + dr11) * (Jv 7 + dr11)) *
        (evH 1 (Pt / (J 3 + dr4))) =
        (Jv 7 + dr11) * evH 3 Pt - (Jv 9 + dr11) * evH 2 Pt := by
      have hev : evH 1 (Pt / (J 3 + dr4)) = evH 1 Pt / (Jv 12 + dr11) := by
        dsimp only [evH, J, evalJ4', dr4, Jv, dr11]
        rw [map_div₀, map_add, AlgHom.commutes, liftEval4to11_evalUnivar]; rfl
      rw [hev]; field_simp [hJd_ne11 12]; linear_combination hI4_Pt
    have h5_J : ∀ v ∈ ({4, 7, 9, 10, 13, 14} : Finset (Fin 16)), pderivFrac 5 (solCoord P v) = 0 := fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (face12_pderiv_init 5 4 (by decide)).trans (if_neg (by decide))
      · exact (face12_pderiv_init 5 7 (by decide)).trans (if_neg (by decide))
      · exact (face12_pderiv_init 5 9 (by decide)).trans (if_neg (by decide))
      · exact (face12_pderiv_init 5 10 (by decide)).trans (if_neg (by decide))
      · exact h5_13
      · exact h5_14
    have h5_Jv : ∀ v ∈ ({4, 7, 9, 10, 13, 14} : Finset (Fin 16)), pderivFrac 5 (Jv v) = 0 := fun v hv ↦ by
      dsimp only [Jv]; rw [pderivFrac_evalUnivar, h5_J v hv, mul_zero]
    have h5_ev2 : pderivFrac 5 (evH 2 Pt) = 0 := by
      dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four]
      change _ * pderivFrac 5 (solCoord P 4) + _ * pderivFrac 5 (solCoord P 7) +
        _ * pderivFrac 5 (solCoord P 10) + _ * pderivFrac 5 (solCoord P 13) = 0
      rw [h5_J 4 (by decide), h5_J 7 (by decide), h5_J 10 (by decide), h5_J 13 (by decide)]; ring
    have h5_ev3 : pderivFrac 5 (evH 3 Pt) = 0 := by
      dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four]
      change _ * pderivFrac 5 (solCoord P 4) + _ * pderivFrac 5 (solCoord P 9) +
        _ * pderivFrac 5 (solCoord P 10) + _ * pderivFrac 5 (solCoord P 14) = 0
      rw [h5_J 4 (by decide), h5_J 9 (by decide), h5_J 10 (by decide), h5_J 14 (by decide)]; ring
    have h5 := congrArg (pderivFrac 5) hdiv
    simp only [pderivFrac_mul, pderivFrac_sub, pderivFrac_add, show pderivFrac 5 dr11 = 0 from pderivFrac_C 5 d,
      h5_Jv 13 (by decide), h5_Jv 9 (by decide), h5_Jv 14 (by decide), h5_Jv 7 (by decide),
      h5_ev2, h5_ev3, zero_mul, mul_zero, zero_add, add_zero, sub_self] at h5
    have h5_ev1 : pderivFrac 5 (evH 1 (Pt / (J 3 + dr4))) = 0 := (mul_eq_zero.mp h5).resolve_left hΔ_ne
    dsimp only [evH] at h5_ev1
    rw [pderivFrac_liftEval4to11, Fin.sum_univ_four] at h5_ev1
    change _ * pderivFrac 5 (solCoord P 4) + _ * pderivFrac 5 (solCoord P 7) +
      _ * pderivFrac 5 (solCoord P 9) + evH 1 (pderivFrac 3 (Pt / (J 3 + dr4))) * pderivFrac 5 (solCoord P 12) = 0 at h5_ev1
    rw [h5_J 4 (by decide), h5_J 7 (by decide), h5_J 9 (by decide)] at h5_ev1
    simp only [mul_zero, zero_add] at h5_ev1
    exact liftEval4to11_injective _ (hinj_hi 1) (((mul_eq_zero.mp h5_ev1).resolve_right h5_12_ne).trans (map_zero _).symm)
  -- Plug `Pt = C * (J 3 + d)` into `frobenius_4var 0 1` → `C = 1 / (J 0 + d)`!
  have hPt_eq : Pt = (J 3 + dr4) / (J 0 + dr4) := by
    let C4 : RatF (Fin 4) K := Pt / (J 3 + dr4)
    have hp_C : slope4 0 a b = C4 * (J 3 + dr4) * (Jp 0 / Jp 3) := by
      dsimp only [C4, Pt]; field_simp [hJp_ne4 0, hJp_ne4 3, hJd_ne4 3]
    have hfrob := frobenius_4var (a := a) (b := b) hb0 (hpd_all 3) 0 1
    -- `frobenius_4var 0 1`: `∂_1 p4 - ∂_0 q4 + p4 * ∂_3 q4 - q4 * ∂_3 p4 = 0`!
    have hJp_free : ∀ s t : Fin 4, s ≠ t → pderivFrac s (Jp t) = 0 := fun s t hst ↦ by
      dsimp only [Jp, evalJp4']; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hst.symm, toRat_zero, mul_zero]
    have hp1 : pderivFrac 1 (slope4 0 a b) = pderivFrac 1 C4 * (J 3 + dr4) * (Jp 0 / Jp 3) := by
      rw [hp_C, pderivFrac_mul 1 (C4 * (J 3 + dr4)), pderivFrac_mul 1 C4, pderivFrac_add 1 (J 3) dr4,
        hJ_pd_ne4 1 3 (by decide), show pderivFrac 1 dr4 = 0 from pderivFrac_C 1 d,
        pderivFrac_div 1 (Jp 0) (Jp 3), hJp_free 1 0 (by decide), hJp_free 1 3 (by decide)]; ring
    have hp3 : pderivFrac 3 (slope4 0 a b) = C4 * Jp 0 - C4 * (J 3 + dr4) * Jp 0 * pderivFrac 3 (Jp 3) / Jp 3 ^ 2 := by
      rw [hp_C, pderivFrac_mul 3 (C4 * (J 3 + dr4)), pderivFrac_mul 3 C4, pderivFrac_add 3 (J 3) dr4,
        hJ_pd4 3, hPt_div_3, show pderivFrac 3 dr4 = 0 from pderivFrac_C 3 d,
        pderivFrac_div 3 (Jp 0) (Jp 3), hJp_free 3 0 (by decide)]
      field_simp [hJp_ne4 3]; ring
    have hq0 : pderivFrac 0 (slope4 1 a b) = -algebraMap K _ k * (J 2 + dr4) * Jp 0 * Jp 1 / ((J 0 + dr4) ^ 2 * Jp 3) := by
      rw [hq_c0, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_div, pderivFrac_add, pderivFrac_add,
        hJ_pd4 0, hJ_pd_ne4 0 2 (by decide), show pderivFrac 0 dr4 = 0 from pderivFrac_C 0 d,
        pderivFrac_div, hJp_free 0 1 (by decide), hJp_free 0 3 (by decide)]
      field_simp [hJd_ne4 0, hJp_ne4 3]; ring
    have hq3 : pderivFrac 3 (slope4 1 a b) = -algebraMap K _ k * ((J 2 + dr4) / (J 0 + dr4)) * Jp 1 * pderivFrac 3 (Jp 3) / Jp 3 ^ 2 := by
      rw [hq_c0, pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_div, pderivFrac_add, pderivFrac_add,
        hJ_pd_ne4 3 0 (by decide), hJ_pd_ne4 3 2 (by decide), show pderivFrac 3 dr4 = 0 from pderivFrac_C 3 d,
        pderivFrac_div, hJp_free 3 1 (by decide)]
      field_simp [hJd_ne4 0, hJp_ne4 3]; ring
    rw [hp1, hp3, hq0, hq3, hp_C, hq_c0] at hfrob
    have hlin : pderivFrac 1 C4 * (J 3 + dr4) =
        algebraMap K _ k * ((J 2 + dr4) / (J 0 + dr4)) * Jp 1 * (C4 - 1 / (J 0 + dr4)) := by
      have h0 := hJp_ne4 0; have h3 := hJp_ne4 3; have hd0 := hJd_ne4 0
      have hfac : Jp 0 * Jp 3 ^ 2 * (pderivFrac 1 C4 * (J 3 + dr4) -
          algebraMap K _ k * ((J 2 + dr4) / (J 0 + dr4)) * Jp 1 * (C4 - 1 / (J 0 + dr4))) = 0 := by
        field_simp [h3, hd0] at hfrob ⊢
        linear_combination hfrob
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h0 (pow_ne_zero 2 h3)))
    -- Differentiate `hlin` wrt `u_3`: RHS is FREE of `u_3`, while LHS has `∂_1 C4 * Jp 3`!
    have hC1 : pderivFrac 1 C4 = 0 := by
      have h3 := congrArg (pderivFrac 3) hlin
      have h3_C1 : pderivFrac 3 (pderivFrac 1 C4) = 0 := by rw [pderivFrac_comm, hPt_div_3, pderivFrac_zero]
      have h3_rhs1 : pderivFrac 3 (algebraMap K _ k * ((J 2 + dr4) / (J 0 + dr4)) * Jp 1) = 0 := by
        rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_C, pderivFrac_div, pderivFrac_add, pderivFrac_add,
          hJ_pd_ne4 3 2 (by decide), hJ_pd_ne4 3 0 (by decide), show pderivFrac 3 dr4 = 0 from pderivFrac_C 3 d,
          hJp_free 3 1 (by decide)]; ring
      have h3_rhs2 : pderivFrac 3 (C4 - 1 / (J 0 + dr4)) = 0 := by
        rw [pderivFrac_sub, hPt_div_3, pderivFrac_div, pderivFrac_one, pderivFrac_add,
          hJ_pd_ne4 3 0 (by decide), show pderivFrac 3 dr4 = 0 from pderivFrac_C 3 d]; ring
      rw [pderivFrac_mul 3 (pderivFrac 1 C4), h3_C1, pderivFrac_add 3 (J 3) dr4, hJ_pd4 3,
        show pderivFrac 3 dr4 = 0 from pderivFrac_C 3 d, pderivFrac_mul 3 _ (C4 - 1 / (J 0 + dr4)),
        h3_rhs1, h3_rhs2] at h3
      simp only [zero_mul, mul_zero, add_zero, zero_add] at h3
      exact (mul_eq_zero.mp h3).resolve_right (hJp_ne4 3)
    rw [hC1, zero_mul] at hlin
    have hk' : algebraMap K (RatF (Fin 4) K) k ≠ 0 := (map_ne_zero _).mpr hk0
    have hC_val : C4 = 1 / (J 0 + dr4) := sub_eq_zero.mp ((mul_eq_zero.mp hlin.symm).resolve_left
      (mul_ne_zero (mul_ne_zero hk' (div_ne_zero (hJd_ne4 2) (hJd_ne4 0))) (hJp_ne4 1)))
    have h1 : Pt = C4 * (J 3 + dr4) := (div_eq_iff (hJd_ne4 3)).mp rfl
    rw [h1, hC_val]; ring
  -- Plug `hPt_eq` back into `hI4_Pt`: gives `2 * (Jv 12 + d) * Δ / (Jv 4 + d) = 0`, contradicting `hΔ_ne`!
  have hev_Pt : ∀ c : Fin 8, evH c Pt = (Jv (cubeVertex c (face12HiMap 3)) + dr11) /
      (Jv (cubeVertex c (face12HiMap 0)) + dr11) := fun c ↦ by
    dsimp only [evH]; rw [hPt_eq]
    dsimp only [J, evalJ4', dr4, Jv, dr11]
    simp only [map_div₀, map_add, AlgHom.commutes, liftEval4to11_evalUnivar]; rfl
  rw [hev_Pt 1, hev_Pt 2, hev_Pt 3] at hI4_Pt
  change ((Jv 13 + dr11) * (Jv 9 + dr11) - (Jv 14 + dr11) * (Jv 7 + dr11)) * ((Jv 12 + dr11) / (Jv 4 + dr11)) +
      (Jv 12 + dr11) * (Jv 9 + dr11) * ((Jv 13 + dr11) / (Jv 4 + dr11)) -
      (Jv 12 + dr11) * (Jv 7 + dr11) * ((Jv 14 + dr11) / (Jv 4 + dr11)) = 0 at hI4_Pt
  have h4 := hJd_ne11 4
  field_simp [h4] at hI4_Pt
  have hfac : (2 : RatF (Fin 11) K) * (Jv 12 + dr11) *
      ((Jv 13 + dr11) * (Jv 9 + dr11) - (Jv 14 + dr11) * (Jv 7 + dr11)) = 0 := by
    linear_combination hI4_Pt
  exact mul_ne_zero (mul_ne_zero two_ne_zero (hJd_ne11 12)) hΔ_ne hfac


end

end IntegrableSystems.CubeType.O2DirectPhase3
