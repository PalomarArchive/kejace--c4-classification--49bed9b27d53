module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2_13Km1

/-!
# Phase 3 (`FaceRank2_13`): Direct Classification of `Face13RankLE2` Rules

Proves **`o2TriRankLE2_of_face13RankLE2`**: every irreducible, full-support, multi-affine,
generically agreeing 3D cube rule `P` with `Face13RankLE2 P` satisfies `O2TriRankLE2 P`
(in fact `ZeroFirstOrderType P`).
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

set_option maxHeartbeats 600000 in
/-- **Univariate Slope Theorem on `Face13RankLE2`**:
all three slopes `(p4, q4, r4)` separate with the SAME univariate rational function `f = evalUnivar pn qn`
and nonzero constants `c1, c2 : K` with `c0 = c1 * c2`! -/
private theorem face13_slopes_univar [CharZero K]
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
             rename face13LoMap b * (C s * rename face13HiMap a - C q * rename face13HiMap b))) :
    ∃ (pn qn : Polynomial K) (c1 c2 : K),
      pn ≠ 0 ∧ qn ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0 ∧
      slope4 0 a b = algebraMap K (RatF (Fin 4) K) (c1 * c2) *
        evalUnivar pn qn (toRat (X 0)) / evalUnivar pn qn (toRat (X 3)) ∧
      slope4 1 a b = algebraMap K (RatF (Fin 4) K) c1 *
        evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) ∧
      slope4 2 a b = algebraMap K (RatF (Fin 4) K) c2 *
        evalUnivar pn qn (toRat (X 2)) / evalUnivar pn qn (toRat (X 3)) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨⟨k, F, hk0, hF0, hF2, hF3, hq_eq⟩, ⟨m, A, hm0, hA0, hA1, hA3, hr_eq⟩⟩ :=
    face13_slope_sep hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP
  -- Kill all 3 non-univariate cases `(∂_0 F ≠ 0 ∨ ∂_0 A ≠ 0)`!
  have hF0_z : pderivFrac 0 F = 0 := by
    by_contra hF0_ne
    by_cases hA0_z : pderivFrac 0 A = 0
    · exact face13_kill_A0_zero_F0_ne hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP
        hk0 hm0 hF0 hA0 hF2 hF3 hA1 hA3 hq_eq hr_eq hA0_z hF0_ne
    · obtain ⟨hm_k, jp, jq, cK, dK, cM, dM, hjp0, hjq0, hjp_d, hcK_k, hcM_k, hd_rel, -, -, hqJ, hrJ⟩ :=
        face13_frobenius_both_ne hb0 hpd_all hk0 hm0 hF0 hA0 hF2 hF3 hA1 hA3 hq_eq hr_eq hF0_ne hA0_z
      by_cases hc : cK = 0 ∧ cM = 0
      · rcases hc with ⟨rfl, rfl⟩
        have hdKM : dK = dM := by linear_combination hd_rel
        subst hdKM
        exact face13_kill_both_ne_c0 hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP
          hk0 hjp0 hjq0 hjp_d hqJ hrJ
      · have hc_ne : cK ≠ 0 ∨ cM ≠ 0 := by by_contra h; push_neg at h; exact hc h
        have hk_m1 : k = -1 := by
          rcases hc_ne with hcK | hcM
          · exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hcK_k).resolve_left hcK)
          · exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hcM_k).resolve_left hcM)
        subst hk_m1
        exact face13_kill_both_ne_km1 hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP
          hjp0 hjq0 hjp_d hc_ne hqJ hrJ
  have hA0_z : pderivFrac 0 A = 0 := by
    by_contra hA0_ne
    exact face13_kill_F0_zero_A0_ne hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP
      hk0 hm0 hF0 hA0 hF2 hF3 hA1 hA3 hq_eq hr_eq hF0_z hA0_ne
  -- Both `F` (slot 1) and `A` (slot 2) are univariate; Frobenius forces them proportional!
  obtain ⟨pn, qn, hpn0, hqn0, hFeq⟩ := exists_univar_rat4 1 hF0 (fun t ht ↦ by
    fin_cases t
    · exact hF0_z
    · exact absurd rfl ht
    · exact hF2
    · exact hF3)
  obtain ⟨gn, gd, hgn0, hgd0, hAeq⟩ := exists_univar_rat4 2 hA0 (fun t ht ↦ by
    fin_cases t
    · exact hA0_z
    · exact hA1
    · exact absurd rfl ht
    · exact hA3)
  have hf_ne4 : ∀ j : Fin 4, evalUnivar pn qn (toRat (X j : MvPolynomial (Fin 4) K)) ≠ 0 := fun j ↦
    evalUnivar_ne_zero_of_pderivFrac (u := j)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero) hpn0 hqn0
  have hg_ne4 : ∀ j : Fin 4, evalUnivar gn gd (toRat (X j : MvPolynomial (Fin 4) K)) ≠ 0 := fun j ↦
    evalUnivar_ne_zero_of_pderivFrac (u := j)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero) hgn0 hgd0
  have hq_univar : slope4 1 a b = algebraMap K _ k *
      evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) := by
    rw [hq_eq, hFeq, rat4Swap_evalUnivar, show σ0123 1 = 3 from by decide]
  have hr_univar_g : slope4 2 a b = algebraMap K _ m *
      evalUnivar gn gd (toRat (X 2)) / evalUnivar gn gd (toRat (X 3)) := by
    rw [hr_eq, hAeq, rat4Swap_evalUnivar, show σ0213 2 = 3 from by decide]
  -- From `frobenius_4var 1 2`: `g'(3)/g(3) = f'(3)/f(3)` → `g = c * f`!
  have hg_eq_cf : ∃ c : K, c ≠ 0 ∧
      evalUnivar gn gd (toRat (X 3 : MvPolynomial (Fin 4) K)) =
        algebraMap K _ c * evalUnivar pn qn (toRat (X 3)) := by
    have hfrob := frobenius_4var (a := a) (b := b) hb0 (hpd_all 3) 1 2
    have hq2 : pderivFrac 2 (slope4 1 a b) = 0 := by
      rw [hq_univar, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar, pderivFrac_evalUnivar,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]; ring
    have hr1 : pderivFrac 1 (slope4 2 a b) = 0 := by
      rw [hr_univar_g, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar, pderivFrac_evalUnivar,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]; ring
    have hq3 : pderivFrac 3 (slope4 1 a b) = -slope4 1 a b *
        (pderivFrac 3 (evalUnivar pn qn (toRat (X 3))) / evalUnivar pn qn (toRat (X 3))) := by
      rw [hq_univar, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar 3 pn qn (toRat (X 1)),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]
      have h3 := hf_ne4 3; field_simp [h3]; ring
    have hr3 : pderivFrac 3 (slope4 2 a b) = -slope4 2 a b *
        (pderivFrac 3 (evalUnivar gn gd (toRat (X 3))) / evalUnivar gn gd (toRat (X 3))) := by
      rw [hr_univar_g, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar 3 gn gd (toRat (X 2)),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]
      have h3 := hg_ne4 3; field_simp [h3]; ring
    rw [hq2, hr1, hq3, hr3] at hfrob
    have hqr_ne : slope4 1 a b * slope4 2 a b ≠ 0 := by
      rw [slope4_eq_pderivFrac_div hb0 1, slope4_eq_pderivFrac_div hb0 2]
      exact mul_ne_zero (div_ne_zero (hpd_all 1) (hpd_all 3)) (div_ne_zero (hpd_all 2) (hpd_all 3))
    have hpd3_rat : pderivFrac 3 (evalUnivar gn gd (toRat (X 3 : MvPolynomial (Fin 4) K)) /
        evalUnivar pn qn (toRat (X 3 : MvPolynomial (Fin 4) K))) = 0 := by
      rw [pderivFrac_div]
      have h3f := hf_ne4 3; have h3g := hg_ne4 3
      have hfac : slope4 1 a b * slope4 2 a b *
          (pderivFrac 3 (evalUnivar gn gd (toRat (X 3))) / evalUnivar gn gd (toRat (X 3)) -
           pderivFrac 3 (evalUnivar pn qn (toRat (X 3))) / evalUnivar pn qn (toRat (X 3))) = 0 := by
        linear_combination -hfrob
      have hlog := (mul_eq_zero.mp hfac).resolve_left hqr_ne
      field_simp [h3f, h3g] at hlog ⊢; linear_combination hlog
    obtain ⟨c, hc⟩ := exists_const_of_pderivFrac_eq_zero
      (f := evalUnivar gn gd (toRat (X (3 : Fin 4) : MvPolynomial (Fin 4) K)) /
            evalUnivar pn qn (toRat (X (3 : Fin 4) : MvPolynomial (Fin 4) K)))
      (fun t ↦ by
        by_cases ht3 : t = 3
        · subst ht3; exact hpd3_rat
        · rw [pderivFrac_div, pderivFrac_evalUnivar, pderivFrac_evalUnivar,
            pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (Ne.symm ht3), toRat_zero]; ring)
    have hc0 : c ≠ 0 := fun h0 ↦ hg_ne4 3 (by rw [h0, map_zero] at hc; exact (div_eq_zero_iff.mp hc).resolve_right (hf_ne4 3))
    exact ⟨c, hc0, (div_eq_iff (hf_ne4 3)).mp hc⟩
  obtain ⟨c, hc0, hgf3⟩ := hg_eq_cf
  have hgf2 : evalUnivar gn gd (toRat (X 2 : MvPolynomial (Fin 4) K)) =
      algebraMap K _ c * evalUnivar pn qn (toRat (X 2)) := by
    have h := congrArg (rat4Swap (Equiv.swap 2 3)) hgf3
    rw [map_mul, AlgHom.commutes, rat4Swap_evalUnivar, rat4Swap_evalUnivar, Equiv.swap_apply_right] at h
    exact h
  have hr_univar : slope4 2 a b = algebraMap K _ m *
      evalUnivar pn qn (toRat (X 2)) / evalUnivar pn qn (toRat (X 3)) := by
    rw [hr_univar_g, hgf2, hgf3]
    have hc' : algebraMap K (RatF (Fin 4) K) c ≠ 0 := (map_ne_zero _).mpr hc0
    field_simp [hc', hf_ne4 3]
  -- Finally, `(I5')` gives `p4 = (k * m) * f(X 0) / f(X 3)` in 5 lines!
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinj_hi : ∀ c : Fin 8, Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (face13HiMap j))).toRingHom :=
    fun c ↦ aeval_cube_hi_injective hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) hy7_0 c
  have hI5 := (face13_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP).2.2.2.2
  have hev_q : ∀ c : Fin 8, slopeQ a b (fun j ↦ cubeRestrict P c (face13HiMap j)) =
      algebraMap K _ k * evalUnivar pn qn (cubeRestrict P c (face13HiMap 1)) /
        evalUnivar pn qn (cubeRestrict P c (face13HiMap 3)) := fun c ↦ by
    dsimp only [slopeQ]; rw [← liftEval4to11_slope4 _ (hinj_hi c)]
    rw [hq_univar, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
  have hev_r : ∀ c : Fin 8, slopeR a b (fun j ↦ cubeRestrict P c (face13HiMap j)) =
      algebraMap K _ m * evalUnivar pn qn (cubeRestrict P c (face13HiMap 2)) /
        evalUnivar pn qn (cubeRestrict P c (face13HiMap 3)) := fun c ↦ by
    dsimp only [slopeR]; rw [← liftEval4to11_slope4 _ (hinj_hi c)]
    rw [hr_univar, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
  dsimp only at hI5
  rw [hev_q 4, hev_q 5, hev_r 4, hev_q 2] at hI5
  have hq45 : algebraMap K (RatF (Fin 11) K) k * evalUnivar pn qn (cubeRestrict P 4 (face13HiMap 1)) /
      evalUnivar pn qn (cubeRestrict P 4 (face13HiMap 3)) -
      algebraMap K _ k * evalUnivar pn qn (cubeRestrict P 5 (face13HiMap 1)) /
      evalUnivar pn qn (cubeRestrict P 5 (face13HiMap 3)) = 0 := by
    rw [show cubeRestrict P 4 (face13HiMap 1) = solCoord P 11 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face13HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 5 (face13HiMap 1) = solCoord P 11 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 5 (face13HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide)]; ring
  rw [hq45, zero_mul, add_zero] at hI5
  have hf13 : evalUnivar pn qn (solCoord P 13) ≠ 0 :=
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA 13).choose_spec hpn0 hqn0
  have hp4_ev : liftEval4to11 (fun j ↦ cubeRestrict P 4 (face13HiMap j)) (hinj_hi 4) (slope4 0 a b) =
      liftEval4to11 (fun j ↦ cubeRestrict P 4 (face13HiMap j)) (hinj_hi 4)
        (algebraMap K _ (k * m) * evalUnivar pn qn (toRat (X 0)) / evalUnivar pn qn (toRat (X 3))) := by
    rw [map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar,
      liftEval4to11_slope4, map_mul]
    rw [show cubeRestrict P 4 (face13HiMap 0) = solCoord P 6 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face13HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide)]
    change slopeP a b (fun j ↦ cubeRestrict P 4 (face13HiMap j)) = _
    rw [hI5]
    rw [show cubeRestrict P 4 (face13HiMap 2) = solCoord P 13 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face13HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 2 (face13HiMap 1) = solCoord P 6 from congrArg (solCoord P) (by decide),
      show cubeRestrict P 2 (face13HiMap 3) = solCoord P 13 from congrArg (solCoord P) (by decide)]
    field_simp [hf13]
  exact ⟨pn, qn, k, m, hpn0, hqn0, hk0, hm0,
    liftEval4to11_injective _ (hinj_hi 4) hp4_ev, hq_univar, hr_univar⟩

/-! ## §4. Main Theorem: `Face13RankLE2 P → O2TriRankLE2 P` -/

/-- **Main Theorem of `FaceRank2_13`**: every irreducible, full-support, multi-affine,
generically agreeing 3D cube rule `P` with `Face13RankLE2 P` satisfies `ZeroFirstOrderType P`
and hence **`O2TriRankLE2 P`**! -/
theorem o2TriRankLE2_of_face13RankLE2 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hF13 : Face13RankLE2 P) :
    O2TriRankLE2 P := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨a, b, p, q, r, s, κ, ha, hb, ha0, hb0, -, hpd_all, hdet, hκ0, hP⟩ :=
    face13_const_mobius_coupling hirr hMA hvars hGA hF13
  obtain ⟨pn, qn, c1, c2, hpn0, hqn0, hc10, hc20, hp_eq, hq_eq, hr_eq⟩ :=
    face13_slopes_univar hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP
  refine o2TriRankLE2_of_zeroFirstOrderType hirr hMA hvars hGA ?_
  refine zeroFirstOrderType_of_univar_slopes_and_R3_eq_R4 hirr hMA hvars hGA
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ha hb ha0 hb0 hpd_all hdet hκ0 hP hpn0 hqn0 hp_eq hq_eq hr_eq ?_ 7 2 1 (by decide)
    (fun j ↦ by
      fin_cases j
      · exact (face13_pderiv_init 7 0 (by decide)).trans (if_neg (by decide))
      · exact (face13_pderiv_init 7 2 (by decide)).trans (if_neg (by decide))
      · exact (face13_pderiv_init 7 4 (by decide)).trans (if_neg (by decide))
      · exact (face13_pderiv_init 7 9 (by decide)).trans (if_neg (by decide)))
    ((face13_pderiv_init 7 7 (by decide)).trans (if_pos rfl))
    (fun j hj2 hj3 ↦ by
      fin_cases j
      · exact (face13_pderiv_init 7 1 (by decide)).trans (if_neg (by decide))
      · exact (face13_pderiv_init 7 5 (by decide)).trans (if_neg (by decide))
      · exact absurd rfl hj2
      · exact absurd rfl hj3)
    rfl rfl rfl (by decide)
  -- Prove `R(3) = R(4)` from `u = 9` on `cube 4` vs `cube 5`!
  intro R4 hRc
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hf_ne : ∀ v : Fin 16, evalUnivar pn qn (solCoord P v) ≠ 0 := fun v ↦
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec hpn0 hqn0
  let R : Fin 8 → RatF (Fin 11) K := fun c ↦
    liftEval4to11 (fun k ↦ cubeRestrict P c (face13LoMap k))
      (aeval_cube_lo_injective hirr hMA hvars hreg c (by decide) (by decide)) R4
  let cj : Fin 4 → K := ![c1 * c2, c1, c2, 1]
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
    | 1 => rw [hq_eq, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
    | 2 => rw [hr_eq, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]; rfl
    | 3 =>
      have hW3 : aeval v (wronsk4 3 a b) ≠ 0 := fun h0 ↦ hW3_ne (hinj (h0.trans (map_zero _).symm))
      rw [liftEval4to11_slope4, div_self hW3]
      change 1 = algebraMap K (RatF (Fin 11) K) 1 * evalUnivar pn qn (v 3) / evalUnivar pn qn (v 3)
      rw [map_one, one_mul, div_self hv3]
  -- On ANY cube `c : Fin 8` and `u : Fin 11`, `∑_j cj*f(hi c j)*∂_u(hi c j) + R c * ∑_j cj*f(lo c j)*∂_u(lo c j) = 0`!
  have hcube_eq : ∀ (c : Fin 8) (u : Fin 11),
      (∑ j : Fin 4, algebraMap K (RatF (Fin 11) K) (cj j) *
          evalUnivar pn qn (cubeRestrict P c (face13HiMap j)) *
          pderivFrac u (cubeRestrict P c (face13HiMap j))) +
      R c * (∑ j : Fin 4, algebraMap K (RatF (Fin 11) K) (cj j) *
          evalUnivar pn qn (cubeRestrict P c (face13LoMap j)) *
          pderivFrac u (cubeRestrict P c (face13LoMap j))) = 0 := by
    intro c u
    have h0 := congrArg (pderivFrac u) (aeval_cubeRestrict_eq_zero hMA hGA c)
    rw [pderivFrac_zero, pderivFrac_aeval] at h0
    have hpart : ∑ t : Fin 8, gradP P c t * pderivFrac u (cubeRestrict P c t) =
        (∑ j : Fin 4, gradP P c (face13HiMap j) * pderivFrac u (cubeRestrict P c (face13HiMap j))) +
        (∑ j : Fin 4, gradP P c (face13LoMap j) * pderivFrac u (cubeRestrict P c (face13LoMap j))) := by
      rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
      change gradP P c 0 * pderivFrac u (cubeRestrict P c 0) +
          gradP P c 1 * pderivFrac u (cubeRestrict P c 1) +
          gradP P c 2 * pderivFrac u (cubeRestrict P c 2) +
          gradP P c 3 * pderivFrac u (cubeRestrict P c 3) +
          gradP P c 4 * pderivFrac u (cubeRestrict P c 4) +
          gradP P c 5 * pderivFrac u (cubeRestrict P c 5) +
          gradP P c 6 * pderivFrac u (cubeRestrict P c 6) +
          gradP P c 7 * pderivFrac u (cubeRestrict P c 7) =
        (gradP P c 2 * pderivFrac u (cubeRestrict P c 2) +
          gradP P c 4 * pderivFrac u (cubeRestrict P c 4) +
          gradP P c 6 * pderivFrac u (cubeRestrict P c 6) +
          gradP P c 7 * pderivFrac u (cubeRestrict P c 7)) +
        (gradP P c 0 * pderivFrac u (cubeRestrict P c 0) +
          gradP P c 1 * pderivFrac u (cubeRestrict P c 1) +
          gradP P c 3 * pderivFrac u (cubeRestrict P c 3) +
          gradP P c 5 * pderivFrac u (cubeRestrict P c 5))
      ring
    change ∑ t : Fin 8, gradP P c t * pderivFrac u (cubeRestrict P c t) = 0 at h0
    rw [hpart] at h0
    have hg7 : gradP P c 7 ≠ 0 := gradP_ne_zero hirr hMA hvars hGA c 7
    have hf7 : evalUnivar pn qn (cubeRestrict P c 7) ≠ 0 := hf_ne _
    have hfl3 : evalUnivar pn qn (cubeRestrict P c (face13LoMap 3)) ≠ 0 := hf_ne _
    have hinjH := aeval_cube_hi_injective hirr hMA hvars hGA (emb := face13HiMap) (by decide) (by decide) (by decide) (by decide) hy7_0 c
    have hinjL := aeval_cube_lo_injective hirr hMA hvars hreg c (emb := face13LoMap) (by decide) (by decide)
    have hhi_grad : ∀ j : Fin 4, gradP P c (face13HiMap j) * evalUnivar pn qn (cubeRestrict P c 7) =
        gradP P c 7 * algebraMap K _ (cj j) * evalUnivar pn qn (cubeRestrict P c (face13HiMap j)) := fun j ↦ by
      have hrat := (face_coupled_gradP_ratios hirr hMA hvars hGA (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP c j).1
      have hsl := hslope_eq (fun k ↦ cubeRestrict P c (face13HiMap k)) hinjH hf7 j
      have hW3 : aeval (fun k ↦ cubeRestrict P c (face13HiMap k)) (wronsk4 3 a b) ≠ 0 := fun h ↦
        hW3_ne (hinjH (h.trans (map_zero _).symm))
      change gradP P c (face13HiMap j) * aeval (fun k ↦ cubeRestrict P c (face13HiMap k)) (wronsk4 3 a b) =
        gradP P c 7 * aeval (fun k ↦ cubeRestrict P c (face13HiMap k)) (wronsk4 j a b) at hrat
      change aeval (fun k ↦ cubeRestrict P c (face13HiMap k)) (wronsk4 j a b) /
          aeval (fun k ↦ cubeRestrict P c (face13HiMap k)) (wronsk4 3 a b) =
        algebraMap K _ (cj j) * evalUnivar pn qn (cubeRestrict P c (face13HiMap j)) /
          evalUnivar pn qn (cubeRestrict P c 7) at hsl
      field_simp [hf7, hW3] at hsl
      refine mul_right_cancel₀ hW3 ?_
      linear_combination evalUnivar pn qn (cubeRestrict P c 7) * hrat + gradP P c 7 * hsl
    have hlo_grad : ∀ j : Fin 4, gradP P c (face13LoMap j) * evalUnivar pn qn (cubeRestrict P c 7) =
        gradP P c 7 * R c * algebraMap K _ (cj j) * evalUnivar pn qn (cubeRestrict P c (face13LoMap j)) := fun j ↦ by
      have hrat := (face_coupled_gradP_ratios hirr hMA hvars hGA (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP c j).2
      have hsl := hslope_eq (fun k ↦ cubeRestrict P c (face13LoMap k)) hinjL hfl3 j
      have hW3 : aeval (fun k ↦ cubeRestrict P c (face13LoMap k)) (wronsk4 3 a b) ≠ 0 :=
        aeval_cube_lo_ne_zero hirr hMA hvars hreg c (by decide) (by decide) hW3_ne
      have hRc' : gradP P c (face13LoMap 3) * evalUnivar pn qn (cubeRestrict P c 7) =
          R c * gradP P c 7 * evalUnivar pn qn (cubeRestrict P c (face13LoMap 3)) := hRc c
      field_simp [hfl3, hW3] at hsl
      refine mul_right_cancel₀ hfl3 (mul_right_cancel₀ hW3 ?_)
      linear_combination evalUnivar pn qn (cubeRestrict P c 7) * evalUnivar pn qn (cubeRestrict P c (face13LoMap 3)) * hrat +
        aeval (fun k ↦ cubeRestrict P c (face13LoMap k)) (wronsk4 j a b) * evalUnivar pn qn (cubeRestrict P c (face13LoMap 3)) * hRc' +
        gradP P c 7 * R c * evalUnivar pn qn (cubeRestrict P c (face13LoMap 3)) * hsl
    have hmul : gradP P c 7 *
        ((∑ j : Fin 4, algebraMap K (RatF (Fin 11) K) (cj j) *
            evalUnivar pn qn (cubeRestrict P c (face13HiMap j)) *
            pderivFrac u (cubeRestrict P c (face13HiMap j))) +
        R c * (∑ j : Fin 4, algebraMap K (RatF (Fin 11) K) (cj j) *
            evalUnivar pn qn (cubeRestrict P c (face13LoMap j)) *
            pderivFrac u (cubeRestrict P c (face13LoMap j)))) = 0 := by
      have h1 : (∑ j : Fin 4, gradP P c (face13HiMap j) * pderivFrac u (cubeRestrict P c (face13HiMap j))) *
          evalUnivar pn qn (cubeRestrict P c 7) =
          gradP P c 7 * ∑ j : Fin 4, algebraMap K _ (cj j) *
            evalUnivar pn qn (cubeRestrict P c (face13HiMap j)) * pderivFrac u (cubeRestrict P c (face13HiMap j)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        linear_combination pderivFrac u (cubeRestrict P c (face13HiMap j)) * hhi_grad j
      have h2 : (∑ j : Fin 4, gradP P c (face13LoMap j) * pderivFrac u (cubeRestrict P c (face13LoMap j))) *
          evalUnivar pn qn (cubeRestrict P c 7) =
          gradP P c 7 * (R c * ∑ j : Fin 4, algebraMap K _ (cj j) *
            evalUnivar pn qn (cubeRestrict P c (face13LoMap j)) * pderivFrac u (cubeRestrict P c (face13LoMap j))) := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        linear_combination pderivFrac u (cubeRestrict P c (face13LoMap j)) * hlo_grad j
      linear_combination evalUnivar pn qn (cubeRestrict P c 7) * h0 - h1 - h2
    exact (mul_eq_zero.mp hmul).resolve_left hg7
  -- Evaluate `hcube_eq` at `u = 9` on cubes `1, 3, 4, 5` → `c2 * (R 3 - R 4) = 0` → `R 3 = R 4`!
  have h1 := hcube_eq 1 9
  have h3 := hcube_eq 3 9
  have h4 := hcube_eq 4 9
  have h5 := hcube_eq 5 9
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h1 h3 h4 h5
  have h9_init : ∀ v : Fin 16, v.val < 11 → pderivFrac 9 (solCoord P v) = if v.val = 9 then 1 else 0 :=
    fun v hv ↦ face13_pderiv_init 9 v hv
  have h9_11 : pderivFrac 9 (solCoord P 11) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 9 0 (by intro s hs; revert s hs; decide)
  have h9_13 : pderivFrac 9 (solCoord P 13) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 9 2 (by intro s hs; revert s hs; decide)
  -- Simplify `h1, h3, h4, h5` using `congrArg (solCoord P) (by decide)` so kernel never unfolds `solCoord`!
  rw [show cubeRestrict P 1 (face13HiMap 0) = solCoord P 2 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 1 (face13HiMap 1) = solCoord P 5 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 1 (face13HiMap 2) = solCoord P 9 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 1 (face13HiMap 3) = solCoord P 12 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 1 (face13LoMap 0) = solCoord P 0 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 1 (face13LoMap 1) = solCoord P 1 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 1 (face13LoMap 2) = solCoord P 4 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 1 (face13LoMap 3) = solCoord P 7 from congrArg (solCoord P) (by decide)] at h1
  rw [show cubeRestrict P 3 (face13HiMap 0) = solCoord P 3 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 3 (face13HiMap 1) = solCoord P 8 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 3 (face13HiMap 2) = solCoord P 10 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 3 (face13HiMap 3) = solCoord P 14 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 3 (face13LoMap 0) = solCoord P 0 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 3 (face13LoMap 1) = solCoord P 2 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 3 (face13LoMap 2) = solCoord P 4 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 3 (face13LoMap 3) = solCoord P 9 from congrArg (solCoord P) (by decide)] at h3
  rw [show cubeRestrict P 4 (face13HiMap 0) = solCoord P 6 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 4 (face13HiMap 1) = solCoord P 11 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 4 (face13HiMap 2) = solCoord P 13 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 4 (face13HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 4 (face13LoMap 0) = solCoord P 1 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 4 (face13LoMap 1) = solCoord P 5 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 4 (face13LoMap 2) = solCoord P 7 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 4 (face13LoMap 3) = solCoord P 12 from congrArg (solCoord P) (by decide)] at h4
  rw [show cubeRestrict P 5 (face13HiMap 0) = solCoord P 8 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 5 (face13HiMap 1) = solCoord P 11 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 5 (face13HiMap 2) = solCoord P 14 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 5 (face13HiMap 3) = solCoord P 15 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 5 (face13LoMap 0) = solCoord P 2 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 5 (face13LoMap 1) = solCoord P 5 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 5 (face13LoMap 2) = solCoord P 9 from congrArg (solCoord P) (by decide),
    show cubeRestrict P 5 (face13LoMap 3) = solCoord P 12 from congrArg (solCoord P) (by decide)] at h5
  rw [(h9_init 0 (by decide)).trans (if_neg (by decide)), (h9_init 1 (by decide)).trans (if_neg (by decide)),
    (h9_init 2 (by decide)).trans (if_neg (by decide)), (h9_init 4 (by decide)).trans (if_neg (by decide)),
    (h9_init 5 (by decide)).trans (if_neg (by decide)), (h9_init 7 (by decide)).trans (if_neg (by decide)),
    (h9_init 9 (by decide)).trans (if_pos rfl)] at h1
  rw [(h9_init 0 (by decide)).trans (if_neg (by decide)), (h9_init 2 (by decide)).trans (if_neg (by decide)),
    (h9_init 3 (by decide)).trans (if_neg (by decide)), (h9_init 4 (by decide)).trans (if_neg (by decide)),
    (h9_init 8 (by decide)).trans (if_neg (by decide)), (h9_init 9 (by decide)).trans (if_pos rfl),
    (h9_init 10 (by decide)).trans (if_neg (by decide))] at h3
  rw [(h9_init 1 (by decide)).trans (if_neg (by decide)), (h9_init 5 (by decide)).trans (if_neg (by decide)),
    (h9_init 6 (by decide)).trans (if_neg (by decide)), (h9_init 7 (by decide)).trans (if_neg (by decide)),
    h9_11, h9_13] at h4
  rw [(h9_init 2 (by decide)).trans (if_neg (by decide)), (h9_init 5 (by decide)).trans (if_neg (by decide)),
    (h9_init 8 (by decide)).trans (if_neg (by decide)), (h9_init 9 (by decide)).trans (if_pos rfl), h9_11] at h5
  have hcj2 : cj 2 = c2 := rfl
  have hcj3 : cj 3 = 1 := rfl
  rw [hcj2, hcj3, map_one] at h1 h3 h4 h5
  have hfac : algebraMap K (RatF (Fin 11) K) c2 * evalUnivar pn qn (solCoord P 9) * (R 3 - R 4) = 0 := by
    linear_combination h4 - h5 - R 4 * h1 + R 5 * h1 + algebraMap K _ c2 * h3
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ((map_ne_zero _).mpr hc20) (hf_ne 9)))

end

end IntegrableSystems.CubeType.O2DirectPhase3
