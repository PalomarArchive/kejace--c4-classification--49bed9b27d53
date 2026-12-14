module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2_13Kill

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

def evalJ4 (jp jq : Polynomial K) (t : Fin 4) : RatF (Fin 4) K :=
  evalUnivar jp jq (toRat (X t : MvPolynomial (Fin 4) K))

def evalJp4 (jp jq : Polynomial K) (t : Fin 4) : RatF (Fin 4) K :=
  evalUnivar (jp.derivative * jq - jp * jq.derivative) (jq ^ 2)
    (toRat (X t : MvPolynomial (Fin 4) K))

/-- Pure-algebraic kernel-fast contradiction for Subcase 3 of `face13_kill_both_ne_km1`
(all inputs are opaque `RatF (Fin 11) K` values, so kernel `isDefEq` never unfolds `evalUnivar`/`solCoord`!). -/
private theorem face13_km1_subcase3_alg [CharZero K]
    (cKr cMr R0 L8 L6 L5 Δ56 E Dα α dx : RatF (Fin 11) K)
    (hcKr : cKr ≠ 0) (hcMr : cMr ≠ 0) (hR0 : R0 ≠ 0) (hR01 : R0 - 1 ≠ 0)
    (hL8 : L8 ≠ 0) (hL6 : L6 ≠ 0) (hL5 : L5 ≠ 0)
    (hΔ : Δ56 ≠ 0) (hE : E ≠ 0) (hDα : Dα ≠ 0) (hdx : dx ≠ 0)
    (hE_def : E = cKr * L5 - cMr * R0 * L6)
    (hD_def : Dα = L8 * Δ56 - L6 * E)
    (hE_Δ : E - cMr * (1 - R0) * L6 = Δ56)
    (hα_def : α = (cMr - (cKr / (R0 * (L6 / L5)) - cMr) / (L8 * Δ56 / (L6 * E) - 1)) / cKr)
    (h1_cKr : pderivFrac 1 cKr = 0) (h1_cMr : pderivFrac 1 cMr = 0)
    (h1_R0 : pderivFrac 1 R0 = 0) (h1_Δ : pderivFrac 1 Δ56 = 0)
    (h1_L8 : pderivFrac 1 L8 = cKr * dx) (h1_L6 : pderivFrac 1 L6 = cKr * dx)
    (h1_L5 : pderivFrac 1 L5 = cMr * dx) (h1_α : pderivFrac 1 α = 0) :
    False := by
  have hα_frac : α = (cMr * R0 * Dα - E ^ 2) / (cKr * R0 * Dα) := by
    rw [hα_def]
    have hD' : L8 * Δ56 - L6 * E ≠ 0 := by rwa [← hD_def]
    have hT1 : L8 * Δ56 / (L6 * E) - 1 ≠ 0 := fun h0 ↦ hD' (by field_simp [hL6, hE] at h0; linear_combination h0)
    field_simp [hcKr, hR0, hL6, hL5, hE, hDα, hD', hT1]
    rw [hD_def, hE_def]; ring
  have h1_E : pderivFrac 1 E = cKr * cMr * (1 - R0) * dx := by
    rw [hE_def, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
      h1_cKr, h1_cMr, h1_R0, h1_L5, h1_L6]; ring
  have h1_Dα : pderivFrac 1 Dα = (cKr * Δ56 - cKr * E - L6 * (cKr * cMr * (1 - R0))) * dx := by
    rw [hD_def, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, h1_L8, h1_Δ, h1_L6, h1_E]; ring
  rw [hα_frac, pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
    pderivFrac_mul, h1_cKr, h1_cMr, h1_R0, show pderivFrac 1 (E ^ 2) = 2 * E * pderivFrac 1 E by
      rw [sq, pderivFrac_mul]; ring, h1_E, h1_Dα] at h1_α
  have hnum0 := (div_eq_zero_iff.mp h1_α).resolve_right
    (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hcKr hR0) hDα))
  rw [hD_def] at hnum0
  have hfac : (2 : RatF (Fin 11) K) * cKr ^ 2 * cMr * R0 * (R0 - 1) * L8 * Δ56 * E * dx = 0 := by
    linear_combination hnum0 + cKr ^ 2 * R0 * E ^ 2 * dx * hE_Δ
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hcKr)) hcMr) hR0)
    hR01) hL8) hΔ) hE) hdx hfac

private lemma cubeRestrict_eq_solCoord (P : MvPolynomial (Fin 8) K) (c : Fin 8) (s : Fin 8) (v : Fin 16)
    (hv : cubeVertex c s = v) : cubeRestrict P c s = solCoord P v := by
  subst hv; rfl

/-- Subcase 3 of `face13_kill_both_ne_km1` (`cK ≠ 0 ∧ cM ≠ 0`): separated into its own lemma so
kernel checking stays instant! -/
private theorem face13_km1_subcase3 [CharZero K]
    {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {jp jq : Polynomial K} {cK dK cM dM : K}
    (hjq0 : jq ≠ 0) (hjp_d : jp.derivative * jq - jp * jq.derivative ≠ 0)
    (hcK0 : cK ≠ 0) (hcM0 : cM ≠ 0)
    (lam17 : RatF (Fin 11) K)
    (hlin_ne :
      let Jv := fun v : Fin 16 ↦ evalUnivar jp jq (solCoord P v)
      let linK := fun u v : Fin 16 ↦ Jv u + algebraMap K _ cK * Jv v + algebraMap K _ dK
      let linM := fun u v : Fin 16 ↦ Jv u + algebraMap K _ cM * Jv v + algebraMap K _ dM
      linK 6 11 ≠ 0 ∧ linK 13 15 ≠ 0 ∧ linM 5 11 ≠ 0 ∧ linM 12 15 ≠ 0 ∧
      linK 8 11 ≠ 0 ∧ linK 10 14 ≠ 0 ∧ linM 2 8 ≠ 0 ∧ linK 3 8 ≠ 0 ∧ linM 9 14 ≠ 0)
    (hS_eq :
      let Jv := fun v : Fin 16 ↦ evalUnivar jp jq (solCoord P v)
      let linK := fun u v : Fin 16 ↦ Jv u + algebraMap K _ cK * Jv v + algebraMap K _ dK
      let linM := fun u v : Fin 16 ↦ Jv u + algebraMap K _ cM * Jv v + algebraMap K _ dM
      let R0 := (linK 10 14 * linM 2 8) / (linK 3 8 * linM 9 14)
      linK 13 15 / linM 12 15 = R0 * (linK 6 11 / linM 5 11))
    (hV17_12 : pderivFrac 1 (solCoord P 12) - lam17 * pderivFrac 7 (solCoord P 12) = 0)
    (hV17_13 : pderivFrac 1 (solCoord P 13) - lam17 * pderivFrac 7 (solCoord P 13) = 0)
    (hV17_J11_ne : pderivFrac 1 (evalUnivar jp jq (solCoord P 11)) -
      lam17 * pderivFrac 7 (evalUnivar jp jq (solCoord P 11)) ≠ 0)
    (hV17_log :
      let Jv := fun v : Fin 16 ↦ evalUnivar jp jq (solCoord P v)
      let linK := fun u v : Fin 16 ↦ Jv u + algebraMap K _ cK * Jv v + algebraMap K _ dK
      let linM := fun u v : Fin 16 ↦ Jv u + algebraMap K _ cM * Jv v + algebraMap K _ dM
      (algebraMap K _ cK * linM 12 15 - algebraMap K _ cM * linK 13 15) * linK 14 15 /
        (linK 13 15 * linM 12 15 * linK 8 11) =
        (algebraMap K _ cK * linM 5 11 - algebraMap K _ cM * linK 6 11) / (linK 6 11 * linM 5 11)) :
    False := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  let Jv : Fin 16 → RatF (Fin 11) K := fun v ↦ evalUnivar jp jq (solCoord P v)
  let Jpv : Fin 16 → RatF (Fin 11) K := fun v ↦
    evalUnivar (jp.derivative * jq - jp * jq.derivative) (jq ^ 2) (solCoord P v)
  have hJp_ne : ∀ v : Fin 16, Jpv v ≠ 0 := fun v ↦
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec
      hjp_d (pow_ne_zero 2 hjq0)
  let cKr : RatF (Fin 11) K := algebraMap K _ cK
  let dKr : RatF (Fin 11) K := algebraMap K _ dK
  let cMr : RatF (Fin 11) K := algebraMap K _ cM
  let dMr : RatF (Fin 11) K := algebraMap K _ dM
  let linK : Fin 16 → Fin 16 → RatF (Fin 11) K := fun u v ↦ Jv u + cKr * Jv v + dKr
  let linM : Fin 16 → Fin 16 → RatF (Fin 11) K := fun u v ↦ Jv u + cMr * Jv v + dMr
  let R0 : RatF (Fin 11) K := (linK 10 14 * linM 2 8) / (linK 3 8 * linM 9 14)
  let S : RatF (Fin 11) K := linK 13 15 / linM 12 15
  have hS_eq' : S = R0 * (linK 6 11 / linM 5 11) := hS_eq
  have hV17_log' : (cKr * linM 12 15 - cMr * linK 13 15) * linK 14 15 /
      (linK 13 15 * linM 12 15 * linK 8 11) =
      (cKr * linM 5 11 - cMr * linK 6 11) / (linK 6 11 * linM 5 11) := hV17_log
  let V17 : RatF (Fin 11) K → RatF (Fin 11) K := fun f ↦ pderivFrac 1 f - lam17 * pderivFrac 7 f
  have hV17_add : ∀ x y, V17 (x + y) = V17 x + V17 y := fun x y ↦ by dsimp only [V17]; rw [pderivFrac_add, pderivFrac_add]; ring
  have hV17_mul : ∀ x y, V17 (x * y) = V17 x * y + x * V17 y := fun x y ↦ by dsimp only [V17]; rw [pderivFrac_mul, pderivFrac_mul]; ring
  have hV17_J : ∀ v : Fin 16, V17 (Jv v) = Jpv v * V17 (solCoord P v) := fun v ↦ by
    dsimp only [V17, Jv, Jpv]; rw [pderivFrac_evalUnivar, pderivFrac_evalUnivar]; ring
  have hpd_cKr : ∀ u, pderivFrac u cKr = 0 := fun u ↦ pderivFrac_C u cK
  have hpd_dKr : ∀ u, pderivFrac u dKr = 0 := fun u ↦ pderivFrac_C u dK
  have hpd_cMr : ∀ u, pderivFrac u cMr = 0 := fun u ↦ pderivFrac_C u cM
  have hpd_dMr : ∀ u, pderivFrac u dMr = 0 := fun u ↦ pderivFrac_C u dM
  have hcKr_ne : cKr ≠ 0 := (map_ne_zero _).mpr hcK0
  have hcMr_ne : cMr ≠ 0 := (map_ne_zero _).mpr hcM0
  have h40 : linK 6 11 ≠ 0 := hlin_ne.1
  have h41 : linK 13 15 ≠ 0 := hlin_ne.2.1
  have h03 : linM 5 11 ≠ 0 := hlin_ne.2.2.1
  have h73 : linM 12 15 ≠ 0 := hlin_ne.2.2.2.1
  have h60 : linK 8 11 ≠ 0 := hlin_ne.2.2.2.2.1
  have h31 : linK 10 14 ≠ 0 := hlin_ne.2.2.2.2.2.1
  have h02 : linM 2 8 ≠ 0 := hlin_ne.2.2.2.2.2.2.1
  have h30 : linK 3 8 ≠ 0 := hlin_ne.2.2.2.2.2.2.2.1
  have h72 : linM 9 14 ≠ 0 := hlin_ne.2.2.2.2.2.2.2.2
  have hR0_ne : R0 ≠ 0 := div_ne_zero (mul_ne_zero h31 h02) (mul_ne_zero h30 h72)
  have h0_R0_ne : pderivFrac 0 R0 ≠ 0 := by
    have h0_J : ∀ w ∈ ({2, 3, 8, 9, 10} : Finset (Fin 16)), pderivFrac 0 (Jv w) = 0 := fun w hw ↦ by
      dsimp only [Jv]; rw [pderivFrac_evalUnivar]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · rw [(face13_pderiv_init 0 2 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face13_pderiv_init 0 3 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face13_pderiv_init 0 8 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face13_pderiv_init 0 9 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face13_pderiv_init 0 10 (by decide)).trans (if_neg (by decide)), mul_zero]
    have h0_14 : pderivFrac 0 (Jv 14) ≠ 0 := by
      dsimp only [Jv]; rw [pderivFrac_evalUnivar]
      exact mul_ne_zero (hJp_ne 14) (pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 3 (s := 0) (by decide))
    have hcross_ne : cKr * linM 9 14 - cMr * linK 10 14 ≠ 0 := fun h0 ↦ by
      have hsimp : cKr * linM 9 14 - cMr * linK 10 14 = cKr * Jv 9 - cMr * Jv 10 + cKr * dMr - cMr * dKr := by
        dsimp only [linK, linM]; ring
      rw [hsimp] at h0
      have h9 := congrArg (pderivFrac 9) h0
      rw [pderivFrac_zero, pderivFrac_sub, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
        pderivFrac_mul, pderivFrac_mul, hpd_cKr, hpd_dKr, hpd_cMr, hpd_dMr,
        pderivFrac_evalUnivar, pderivFrac_evalUnivar,
        (face13_pderiv_init 9 9 (by decide)).trans (if_pos rfl), (face13_pderiv_init 9 10 (by decide)).trans (if_neg (by decide))] at h9
      simp only [zero_mul, mul_one, mul_zero, zero_add, add_zero, sub_zero] at h9
      exact mul_ne_zero hcKr_ne (hJp_ne 9) h9
    have h0_lK10 : pderivFrac 0 (linK 10 14) = cKr * pderivFrac 0 (Jv 14) := by
      dsimp only [linK]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cKr, hpd_dKr, h0_J 10 (by decide)]; ring
    have h0_lM2 : pderivFrac 0 (linM 2 8) = 0 := by
      dsimp only [linM]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cMr, hpd_dMr, h0_J 2 (by decide), h0_J 8 (by decide)]; simp
    have h0_lK3 : pderivFrac 0 (linK 3 8) = 0 := by
      dsimp only [linK]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cKr, hpd_dKr, h0_J 3 (by decide), h0_J 8 (by decide)]; simp
    have h0_lM9 : pderivFrac 0 (linM 9 14) = cMr * pderivFrac 0 (Jv 14) := by
      dsimp only [linM]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cMr, hpd_dMr, h0_J 9 (by decide)]; ring
    dsimp only [R0]
    rw [pderivFrac_div, pderivFrac_mul, pderivFrac_mul, h0_lK10, h0_lM2, h0_lK3, h0_lM9]
    intro h0
    have hnum := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 (mul_ne_zero h30 h72))
    have hfac : linM 2 8 * linK 3 8 * (cKr * linM 9 14 - cMr * linK 10 14) * pderivFrac 0 (Jv 14) = 0 := by
      linear_combination hnum
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h02 h30) hcross_ne) h0_14 hfac
  have hR0_sub1_ne : R0 - 1 ≠ 0 := fun h0 ↦ h0_R0_ne (by
    have h1 : R0 = 1 := sub_eq_zero.mp h0; rw [h1, pderivFrac_one])
  have hcMS_ne : cKr - cMr * S ≠ 0 := fun h0 ↦ by
    have hRHS0 : (cKr * linM 5 11 - cMr * linK 6 11) / (linK 6 11 * linM 5 11) = 0 := by
      rw [← hV17_log']
      have hnum0 : cKr * linM 12 15 - cMr * linK 13 15 = 0 := by
        have h1 : cKr - cMr * (linK 13 15 / linM 12 15) = 0 := h0
        have halg : ∀ (a b c d : RatF (Fin 11) K), d ≠ 0 → a - b * (c / d) = 0 → a * d - b * c = 0 := by
          intro a b c d hd h; field_simp [hd] at h; linear_combination h
        exact halg cKr cMr (linK 13 15) (linM 12 15) h73 h1
      rw [hnum0, zero_mul, zero_div]
    have hnum := (div_eq_zero_iff.mp hRHS0).resolve_right (mul_ne_zero h40 h03)
    have hsimp : cKr * linM 5 11 - cMr * linK 6 11 = cKr * Jv 5 - cMr * Jv 6 + cKr * dMr - cMr * dKr := by
      dsimp only [linK, linM]; ring
    rw [hsimp] at hnum
    have h5 := congrArg (pderivFrac 5) hnum
    rw [pderivFrac_zero, pderivFrac_sub, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_mul, pderivFrac_mul, hpd_cKr, hpd_dKr, hpd_cMr, hpd_dMr,
      pderivFrac_evalUnivar, pderivFrac_evalUnivar,
      (face13_pderiv_init 5 5 (by decide)).trans (if_pos rfl), (face13_pderiv_init 5 6 (by decide)).trans (if_neg (by decide))] at h5
    simp only [zero_mul, mul_one, mul_zero, zero_add, add_zero, sub_zero] at h5
    exact mul_ne_zero hcKr_ne (hJp_ne 5) h5
  let T : RatF (Fin 11) K := linK 14 15 / linK 13 15
  have hT_eq : T = linK 8 11 * (cKr * linM 5 11 - cMr * linK 6 11) /
      (linK 6 11 * (cKr * linM 5 11 - cMr * R0 * linK 6 11)) := by
    have hden_ne : cKr * linM 5 11 - cMr * R0 * linK 6 11 ≠ 0 := fun h0 ↦ hcMS_ne (by
      rw [hS_eq']
      have halg : ∀ (a b r l6 l5 : RatF (Fin 11) K), l5 ≠ 0 → a * l5 - b * r * l6 = 0 → a - b * (r * (l6 / l5)) = 0 := by
        intro a b r l6 l5 hl5 h; field_simp [hl5]; linear_combination h
      exact halg cKr cMr R0 (linK 6 11) (linM 5 11) h03 h0)
    have halg2 : ∀ (cK' cM' L13 L12 L14 L8 L6 L5 R0' : RatF (Fin 11) K),
        L6 ≠ 0 → L13 ≠ 0 → L5 ≠ 0 → L12 ≠ 0 → L8 ≠ 0 → cK' * L5 - cM' * R0' * L6 ≠ 0 →
        L13 / L12 = R0' * (L6 / L5) →
        (cK' * L12 - cM' * L13) * L14 / (L13 * L12 * L8) = (cK' * L5 - cM' * L6) / (L6 * L5) →
        L14 / L13 = L8 * (cK' * L5 - cM' * L6) / (L6 * (cK' * L5 - cM' * R0' * L6)) := by
      intro cK' cM' L13 L12 L14 L8 L6 L5 R0' hL6 hL13 hL5 hL12 hL8 hden hS hlog
      have hnum : cK' * L12 - cM' * L13 = L12 * (cK' * L5 - cM' * R0' * L6) / L5 := by
        have hS' : L13 = R0' * (L6 / L5) * L12 := (div_eq_iff hL12).mp hS
        rw [hS']; field_simp [hL5]
      rw [hnum] at hlog
      field_simp [hL6, hL13, hL5, hL12, hL8, hden] at hlog ⊢
      linear_combination hlog
    exact halg2 cKr cMr (linK 13 15) (linM 12 15) (linK 14 15) (linK 8 11) (linK 6 11) (linM 5 11) R0
      h40 h41 h03 h73 h60 hden_ne hS_eq' hV17_log'
  have hT_sub1_ne : T - 1 ≠ 0 := fun h0 ↦ by
    have hT1 : T = 1 := sub_eq_zero.mp h0
    have heq : linK 14 15 = linK 13 15 := (div_eq_one_iff_eq h41).mp hT1
    have h14_13 : Jv 14 = Jv 13 := by dsimp only [linK] at heq; linear_combination heq
    have h7 := congrArg (pderivFrac 7) h14_13
    have h7_14 : pderivFrac 7 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
    dsimp only [Jv] at h7; rw [pderivFrac_evalUnivar, pderivFrac_evalUnivar, h7_14, mul_zero] at h7
    exact pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 5) (by decide)
      ((mul_eq_zero.mp h7.symm).resolve_left (hJp_ne 13))
  let α : RatF (Fin 11) K := (cMr - (cKr / S - cMr) / (T - 1)) / cKr
  let β : RatF (Fin 11) K := ((cKr / S - cMr) * Jv 14 / (T - 1) + cMr * dKr - cKr * dMr) / cKr
  have hJ12_lin : Jv 12 = α * Jv 13 + β := by
    have hS_ne : S ≠ 0 := div_ne_zero h41 h73
    have h1 : (T - 1) * linK 13 15 = Jv 14 - Jv 13 := by
      have halg1 : ∀ (a b : RatF (Fin 11) K), b ≠ 0 → (a / b - 1) * b = a - b := fun a b hb ↦ by field_simp [hb]
      have := halg1 (linK 14 15) (linK 13 15) h41
      dsimp only [T, linK] at this ⊢; linear_combination this
    have h2 : cKr * (Jv 12 + dMr) - cMr * (Jv 13 + dKr) = (cKr / S - cMr) * linK 13 15 := by
      have halg2' : ∀ (cK' cM' a b : RatF (Fin 11) K), a ≠ 0 → b ≠ 0 →
          (cK' / (a / b) - cM') * a = cK' * b - cM' * a := fun cK' cM' a b ha hb ↦ by field_simp [ha, hb]
      have := halg2' cKr cMr (linK 13 15) (linM 12 15) h41 h73
      dsimp only [S, linK, linM] at this ⊢; linear_combination -this
    have halg : ∀ (cK' cM' dK' dM' j12 j13 j14 L13 S' T' : RatF (Fin 11) K),
        cK' ≠ 0 → S' ≠ 0 → T' - 1 ≠ 0 → L13 ≠ 0 →
        (T' - 1) * L13 = j14 - j13 →
        cK' * (j12 + dM') - cM' * (j13 + dK') = (cK' / S' - cM') * L13 →
        j12 = (cM' - (cK' / S' - cM') / (T' - 1)) / cK' * j13 +
          ((cK' / S' - cM') * j14 / (T' - 1) + cM' * dK' - cK' * dM') / cK' := by
      intro cK' cM' dK' dM' j12 j13 j14 L13 S' T' hcK hS hT1 hL13 ha1 ha2
      field_simp [hcK, hS, hT1] at ha2 ⊢
      linear_combination (T' - 1) * ha2 + (cK' - cM' * S') * ha1
    exact halg cKr cMr dKr dMr (Jv 12) (Jv 13) (Jv 14) (linK 13 15) S T hcKr_ne hS_ne hT_sub1_ne h41 h1 h2
  have h7_J : ∀ v ∈ ({2, 3, 5, 6, 8, 9, 10, 11, 14} : Finset (Fin 16)), pderivFrac 7 (Jv v) = 0 := fun v hv ↦ by
    dsimp only [Jv]; rw [pderivFrac_evalUnivar]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have h11 : pderivFrac 7 (solCoord P 11) = 0 := pderivFrac_solCoord_lower_eq_zero hreg 7 0 (by intro s hs; revert s hs; decide)
    have h14 : pderivFrac 7 (solCoord P 14) = 0 := pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(face13_pderiv_init 7 2 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 7 3 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 7 5 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 7 6 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 7 8 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 7 9 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 7 10 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [h11, mul_zero]
    · rw [h14, mul_zero]
  have h7_linK : ∀ u v : Fin 16, pderivFrac 7 (Jv u) = 0 → pderivFrac 7 (Jv v) = 0 →
      pderivFrac 7 (linK u v) = 0 := fun u v hu hv ↦ by
    dsimp only [linK]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cKr, hpd_dKr, hu, hv]; simp
  have h7_linM : ∀ u v : Fin 16, pderivFrac 7 (Jv u) = 0 → pderivFrac 7 (Jv v) = 0 →
      pderivFrac 7 (linM u v) = 0 := fun u v hu hv ↦ by
    dsimp only [linM]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cMr, hpd_dMr, hu, hv]; simp
  have h7_R0 : pderivFrac 7 R0 = 0 := by
    dsimp only [R0]
    rw [pderivFrac_div, pderivFrac_mul, pderivFrac_mul,
      h7_linK 10 14 (h7_J 10 (by decide)) (h7_J 14 (by decide)),
      h7_linM 2 8 (h7_J 2 (by decide)) (h7_J 8 (by decide)),
      h7_linK 3 8 (h7_J 3 (by decide)) (h7_J 8 (by decide)),
      h7_linM 9 14 (h7_J 9 (by decide)) (h7_J 14 (by decide))]; simp
  have h7_S : pderivFrac 7 S = 0 := by
    rw [hS_eq', pderivFrac_mul, h7_R0, pderivFrac_div,
      h7_linK 6 11 (h7_J 6 (by decide)) (h7_J 11 (by decide)),
      h7_linM 5 11 (h7_J 5 (by decide)) (h7_J 11 (by decide))]; simp
  have h7_T : pderivFrac 7 T = 0 := by
    rw [hT_eq, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_sub, pderivFrac_sub,
      pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, hpd_cKr, hpd_cMr, h7_R0,
      h7_linK 6 11 (h7_J 6 (by decide)) (h7_J 11 (by decide)),
      h7_linK 8 11 (h7_J 8 (by decide)) (h7_J 11 (by decide)),
      h7_linM 5 11 (h7_J 5 (by decide)) (h7_J 11 (by decide))]; simp
  have hV17_eq_d1 : ∀ f : RatF (Fin 11) K, pderivFrac 7 f = 0 → V17 f = pderivFrac 1 f := fun f hf ↦ by
    dsimp only [V17]; rw [hf, mul_zero, sub_zero]
  have h7_α : pderivFrac 7 α = 0 := by
    dsimp only [α]
    rw [pderivFrac_div, pderivFrac_sub, pderivFrac_div, pderivFrac_sub, pderivFrac_div,
      pderivFrac_sub, hpd_cKr, hpd_cMr, pderivFrac_one, h7_S, h7_T]; simp
  have h7_β : pderivFrac 7 β = 0 := by
    dsimp only [β]
    rw [pderivFrac_div, pderivFrac_sub, pderivFrac_add, pderivFrac_div, pderivFrac_mul,
      pderivFrac_sub, pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
      hpd_cKr, hpd_dKr, hpd_cMr, hpd_dMr, pderivFrac_one,
      h7_S, h7_T, h7_J 14 (by decide)]; simp
  have hV17_αβ : pderivFrac 1 α * Jv 13 + pderivFrac 1 β = 0 := by
    have hV := congrArg V17 hJ12_lin
    rw [hV17_J 12, show V17 (solCoord P 12) = 0 from hV17_12, mul_zero, hV17_add, hV17_mul,
      hV17_J 13, show V17 (solCoord P 13) = 0 from hV17_13, mul_zero, mul_zero,
      add_zero, hV17_eq_d1 α h7_α, hV17_eq_d1 β h7_β] at hV
    exact hV.symm
  have h1_α_zero : pderivFrac 1 α = 0 := by
    have h7 := congrArg (pderivFrac 7) hV17_αβ
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_mul, pderivFrac_comm 7 1 α, h7_α,
      pderivFrac_comm 7 1 β, h7_β, pderivFrac_zero, zero_mul, zero_add, add_zero] at h7
    have h7_13 : pderivFrac 7 (Jv 13) ≠ 0 := by
      dsimp only [Jv]; rw [pderivFrac_evalUnivar]
      exact mul_ne_zero (hJp_ne 13) (pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 5) (by decide))
    exact (mul_eq_zero.mp h7).resolve_right h7_13
  have h1_J : ∀ w ∈ ({2, 3, 5, 6, 8, 9, 10, 14} : Finset (Fin 16)), pderivFrac 1 (Jv w) = 0 := fun w hw ↦ by
    dsimp only [Jv]; rw [pderivFrac_evalUnivar]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have h14 : pderivFrac 1 (solCoord P 14) = 0 := pderivFrac_solCoord_lower_eq_zero hreg 1 3 (by intro s hs; revert s hs; decide)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(face13_pderiv_init 1 2 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 1 3 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 1 5 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 1 6 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 1 8 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 1 9 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [(face13_pderiv_init 1 10 (by decide)).trans (if_neg (by decide)), mul_zero]
    · rw [h14, mul_zero]
  have h1_R0 : pderivFrac 1 R0 = 0 := by
    have h1_linK' : ∀ u v : Fin 16, pderivFrac 1 (Jv u) = 0 → pderivFrac 1 (Jv v) = 0 →
        pderivFrac 1 (linK u v) = 0 := fun u v hu hv ↦ by
      dsimp only [linK]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cKr, hpd_dKr, hu, hv]; simp
    have h1_linM' : ∀ u v : Fin 16, pderivFrac 1 (Jv u) = 0 → pderivFrac 1 (Jv v) = 0 →
        pderivFrac 1 (linM u v) = 0 := fun u v hu hv ↦ by
      dsimp only [linM]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cMr, hpd_dMr, hu, hv]; simp
    dsimp only [R0]
    rw [pderivFrac_div, pderivFrac_mul, pderivFrac_mul,
      h1_linK' 10 14 (h1_J 10 (by decide)) (h1_J 14 (by decide)),
      h1_linM' 2 8 (h1_J 2 (by decide)) (h1_J 8 (by decide)),
      h1_linK' 3 8 (h1_J 3 (by decide)) (h1_J 8 (by decide)),
      h1_linM' 9 14 (h1_J 9 (by decide)) (h1_J 14 (by decide))]; simp
  set x := Jv 11
  set j5 := Jv 5; set j6 := Jv 6; set j8 := Jv 8
  have h1_x_ne : pderivFrac 1 x ≠ 0 := by
    have : V17 (Jv 11) ≠ 0 := hV17_J11_ne
    rw [hV17_eq_d1 (Jv 11) (h7_J 11 (by decide))] at this; exact this
  let Δ56 : RatF (Fin 11) K := cKr * j5 - cMr * j6 + cKr * dMr - cMr * dKr
  let E : RatF (Fin 11) K := cKr * linM 5 11 - cMr * R0 * linK 6 11
  have hΔ56_ne : Δ56 ≠ 0 := fun h0 ↦ by
    have h5 := congrArg (pderivFrac 5) h0
    dsimp only [Δ56, j5, j6] at h5
    rw [pderivFrac_zero, pderivFrac_sub, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_mul, pderivFrac_mul, hpd_cKr, hpd_dKr, hpd_cMr, hpd_dMr,
      pderivFrac_evalUnivar, pderivFrac_evalUnivar,
      (face13_pderiv_init 5 5 (by decide)).trans (if_pos rfl), (face13_pderiv_init 5 6 (by decide)).trans (if_neg (by decide))] at h5
    simp only [zero_mul, mul_one, mul_zero, zero_add, add_zero, sub_zero] at h5
    exact mul_ne_zero hcKr_ne (hJp_ne 5) h5
  have hE_ne : E ≠ 0 := fun h0 ↦ hcMS_ne (by
    rw [hS_eq']
    have halg : ∀ (a b r l6 l5 : RatF (Fin 11) K), l5 ≠ 0 → a * l5 - b * r * l6 = 0 → a - b * (r * (l6 / l5)) = 0 := by
      intro a b r l6 l5 hl5 h; field_simp [hl5]; linear_combination h
    exact halg cKr cMr R0 (linK 6 11) (linM 5 11) h03 h0)
  let Dα : RatF (Fin 11) K := linK 8 11 * Δ56 - linK 6 11 * E
  have hDα_ne : Dα ≠ 0 := fun h0 ↦ hT_sub1_ne (by
    rw [hT_eq]
    have hΔ_eq : cKr * linM 5 11 - cMr * linK 6 11 = Δ56 := by dsimp only [Δ56, linK, linM, j5, j6]; ring
    rw [hΔ_eq]
    have halg : ∀ (a b c d : RatF (Fin 11) K), c ≠ 0 → d ≠ 0 → a * b - c * d = 0 → a * b / (c * d) - 1 = 0 := by
      intro a b c d hc hd h; field_simp [hc, hd]; linear_combination h
    exact halg (linK 8 11) Δ56 (linK 6 11) E h40 hE_ne h0)
  have h1_linK : ∀ w ∈ ({6, 8} : Finset (Fin 16)), pderivFrac 1 (linK w 11) = cKr * pderivFrac 1 x := fun w hw ↦ by
    dsimp only [linK, x]
    rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cKr, hpd_dKr]
    have hw1 : pderivFrac 1 (Jv w) = 0 := by
      simp at hw; rcases hw with rfl | rfl
      · exact h1_J 6 (by decide)
      · exact h1_J 8 (by decide)
    rw [hw1]; ring
  have h1_linM5 : pderivFrac 1 (linM 5 11) = cMr * pderivFrac 1 x := by
    dsimp only [linM, x]
    rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cMr, hpd_dMr, h1_J 5 (by decide)]; ring
  have h1_Δ56 : pderivFrac 1 Δ56 = 0 := by
    dsimp only [Δ56, j5, j6]
    rw [pderivFrac_sub, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_mul, pderivFrac_mul, hpd_cKr, hpd_dKr, hpd_cMr, hpd_dMr,
      h1_J 5 (by decide), h1_J 6 (by decide)]; simp
  have hE_Δ : E - cMr * (1 - R0) * linK 6 11 = Δ56 := by dsimp only [E, Δ56, linK, linM, j5, j6]; ring
  have hα_def : α = (cMr - (cKr / (R0 * (linK 6 11 / linM 5 11)) - cMr) /
      (linK 8 11 * Δ56 / (linK 6 11 * E) - 1)) / cKr := by
    have hΔ_eq : cKr * linM 5 11 - cMr * linK 6 11 = Δ56 := by dsimp only [Δ56, linK, linM, j5, j6]; ring
    dsimp only [α]; rw [hS_eq', hT_eq, hΔ_eq]
  exact face13_km1_subcase3_alg cKr cMr R0 (linK 8 11) (linK 6 11) (linM 5 11) Δ56 E Dα α (pderivFrac 1 x)
    hcKr_ne hcMr_ne hR0_ne hR0_sub1_ne h60 h40 h03 hΔ56_ne hE_ne hDα_ne h1_x_ne
    rfl rfl hE_Δ hα_def (hpd_cKr 1) (hpd_cMr 1) h1_R0 h1_Δ56
    (h1_linK 8 (by decide)) (h1_linK 6 (by decide)) h1_linM5 h1_α_zero

set_option maxHeartbeats 400000 in
/-- Kills `k = -1 ∧ (cK ≠ 0 ∨ cM ≠ 0)` in the `∂₀ F ≠ 0 ∧ ∂₀ A ≠ 0` case using the vector field
`V_17 := ∂_1 - q(lo 1) * ∂_7` (which kills `y_12, y_13, y_14` and moves ONLY `y_11, y_15`)! -/
theorem face13_kill_both_ne_km1 [CharZero K]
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
    {jp jq : Polynomial K} {cK dK cM dM : K}
    (hjp0 : jp ≠ 0) (hjq0 : jq ≠ 0) (hjp_d : jp.derivative * jq - jp * jq.derivative ≠ 0)
    (hc_ne : cK ≠ 0 ∨ cM ≠ 0)
    (hq_eq :
      slope4 1 a b = algebraMap K _ (-1 : K) *
        ((evalJ4 jp jq 2 + algebraMap K _ cK * evalJ4 jp jq 3 + algebraMap K _ dK) /
         (evalJ4 jp jq 0 + algebraMap K _ cK * evalJ4 jp jq 1 + algebraMap K _ dK)) *
        (evalJp4 jp jq 1 / evalJp4 jp jq 3))
    (hr_eq :
      slope4 2 a b = algebraMap K _ (-1 : K) *
        ((evalJ4 jp jq 1 + algebraMap K _ cM * evalJ4 jp jq 3 + algebraMap K _ dM) /
         (evalJ4 jp jq 0 + algebraMap K _ cM * evalJ4 jp jq 2 + algebraMap K _ dM)) *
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
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinj_hi : ∀ c : Fin 8, Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (face13HiMap j))).toRingHom :=
    fun c ↦ aeval_cube_hi_injective hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) hy7_0 c
  let cKr : RatF (Fin 11) K := algebraMap K _ cK
  let dKr : RatF (Fin 11) K := algebraMap K _ dK
  let cMr : RatF (Fin 11) K := algebraMap K _ cM
  let dMr : RatF (Fin 11) K := algebraMap K _ dM
  let linK : Fin 16 → Fin 16 → RatF (Fin 11) K := fun u v ↦ Jv u + cKr * Jv v + dKr
  let linM : Fin 16 → Fin 16 → RatF (Fin 11) K := fun u v ↦ Jv u + cMr * Jv v + dMr
  -- Nonvanishing of `linK`, `linM` on any upper-face pairs `(0,1)`, `(2,3)`, `(0,2)`, `(1,3)`:
  have hlin_ne : ∀ (c : Fin 8),
      linK (cubeVertex c (face13HiMap 0)) (cubeVertex c (face13HiMap 1)) ≠ 0 ∧
      linK (cubeVertex c (face13HiMap 2)) (cubeVertex c (face13HiMap 3)) ≠ 0 ∧
      linM (cubeVertex c (face13HiMap 0)) (cubeVertex c (face13HiMap 2)) ≠ 0 ∧
      linM (cubeVertex c (face13HiMap 1)) (cubeVertex c (face13HiMap 3)) ≠ 0 := fun c ↦ by
    have hq_ne : liftEval4to11 (fun j ↦ cubeRestrict P c (face13HiMap j)) (hinj_hi c) (slope4 1 a b) ≠ 0 := by
      have h1 : slope4 1 a b ≠ 0 := by rw [slope4_eq_pderivFrac_div hb0 1]; exact div_ne_zero (hpd_all 1) (hpd_all 3)
      exact fun h0 ↦ h1 (liftEval4to11_injective _ (hinj_hi c) (h0.trans (map_zero _).symm))
    have hr_ne : liftEval4to11 (fun j ↦ cubeRestrict P c (face13HiMap j)) (hinj_hi c) (slope4 2 a b) ≠ 0 := by
      have h2 : slope4 2 a b ≠ 0 := by rw [slope4_eq_pderivFrac_div hb0 2]; exact div_ne_zero (hpd_all 2) (hpd_all 3)
      exact fun h0 ↦ h2 (liftEval4to11_injective _ (hinj_hi c) (h0.trans (map_zero _).symm))
    rw [hq_eq] at hq_ne; rw [hr_eq] at hr_ne
    simp only [map_mul, map_div₀, map_add, AlgHom.commutes, liftEval4to11_evalUnivar] at hq_ne hr_ne
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; apply hq_ne; change _ * (_ / linK _ _) * _ = 0; rw [h0, div_zero, mul_zero, zero_mul]
    · intro h0; apply hq_ne; change _ * (linK _ _ / _) * _ = 0; rw [h0, zero_div, mul_zero, zero_mul]
    · intro h0; apply hr_ne; change _ * (_ / linM _ _) * _ = 0; rw [h0, div_zero, mul_zero, zero_mul]
    · intro h0; apply hr_ne; change _ * (linM _ _ / _) * _ = 0; rw [h0, zero_div, mul_zero, zero_mul]
  -- Extract concrete nonvanishing facts WITHOUT unfolding `linK`/`linM` in the kernel!
  have hK_6_11 : linK 6 11 ≠ 0 := by
    have h := (hlin_ne 4).1
    rw [show cubeVertex 4 (face13HiMap 0) = 6 from by decide, show cubeVertex 4 (face13HiMap 1) = 11 from by decide] at h; exact h
  have hK_13_15 : linK 13 15 ≠ 0 := by
    have h := (hlin_ne 4).2.1
    rw [show cubeVertex 4 (face13HiMap 2) = 13 from by decide, show cubeVertex 4 (face13HiMap 3) = 15 from by decide] at h; exact h
  have hM_5_11 : linM 5 11 ≠ 0 := by
    have h := (hlin_ne 0).2.2.2
    rw [show cubeVertex 0 (face13HiMap 1) = 5 from by decide, show cubeVertex 0 (face13HiMap 3) = 11 from by decide] at h; exact h
  have hM_12_15 : linM 12 15 ≠ 0 := by
    have h := (hlin_ne 7).2.2.2
    rw [show cubeVertex 7 (face13HiMap 1) = 12 from by decide, show cubeVertex 7 (face13HiMap 3) = 15 from by decide] at h; exact h
  have hK_8_11 : linK 8 11 ≠ 0 := by
    have h := (hlin_ne 6).1
    rw [show cubeVertex 6 (face13HiMap 0) = 8 from by decide, show cubeVertex 6 (face13HiMap 1) = 11 from by decide] at h; exact h
  have hK_14_15 : linK 14 15 ≠ 0 := by
    have h := (hlin_ne 6).2.1
    rw [show cubeVertex 6 (face13HiMap 2) = 14 from by decide, show cubeVertex 6 (face13HiMap 3) = 15 from by decide] at h; exact h
  have hK_10_14 : linK 10 14 ≠ 0 := by
    have h := (hlin_ne 3).2.1
    rw [show cubeVertex 3 (face13HiMap 2) = 10 from by decide, show cubeVertex 3 (face13HiMap 3) = 14 from by decide] at h; exact h
  have hM_2_8 : linM 2 8 ≠ 0 := by
    have h := (hlin_ne 0).2.2.1
    rw [show cubeVertex 0 (face13HiMap 0) = 2 from by decide, show cubeVertex 0 (face13HiMap 2) = 8 from by decide] at h; exact h
  have hK_3_8 : linK 3 8 ≠ 0 := by
    have h := (hlin_ne 3).1
    rw [show cubeVertex 3 (face13HiMap 0) = 3 from by decide, show cubeVertex 3 (face13HiMap 1) = 8 from by decide] at h; exact h
  have hM_9_14 : linM 9 14 ≠ 0 := by
    have h := (hlin_ne 7).2.2.1
    rw [show cubeVertex 7 (face13HiMap 0) = 9 from by decide, show cubeVertex 7 (face13HiMap 2) = 14 from by decide] at h; exact h
  -- Define `R0` and `S` from `(I2')`!
  let R0 : RatF (Fin 11) K := (linK 10 14 * linM 2 8) / (linK 3 8 * linM 9 14)
  let S : RatF (Fin 11) K := linK 13 15 / linM 12 15
  have hR0_ne_top : R0 ≠ 0 := div_ne_zero (mul_ne_zero hK_10_14 hM_2_8) (mul_ne_zero hK_3_8 hM_9_14)
  have hS_eq : S = R0 * (linK 6 11 / linM 5 11) := by
    have hI2 := (face13_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP).2.1
    have hev_q : ∀ c : Fin 8, slopeQ a b (fun j ↦ cubeRestrict P c (face13HiMap j)) =
        -linK (cubeVertex c (face13HiMap 2)) (cubeVertex c (face13HiMap 3)) /
          linK (cubeVertex c (face13HiMap 0)) (cubeVertex c (face13HiMap 1)) *
        (Jpv (cubeVertex c (face13HiMap 1)) / Jpv (cubeVertex c (face13HiMap 3))) := fun c ↦ by
      dsimp only [slopeQ]; rw [← liftEval4to11_slope4 _ (hinj_hi c)]
      rw [hq_eq]; simp only [map_mul, map_div₀, map_add, map_neg, map_one, AlgHom.commutes,
        liftEval4to11_evalUnivar]
      dsimp only [linK, Jv, Jpv, cKr, dKr, cubeRestrict]; ring
    have hev_r : ∀ c : Fin 8, slopeR a b (fun j ↦ cubeRestrict P c (face13HiMap j)) =
        -linM (cubeVertex c (face13HiMap 1)) (cubeVertex c (face13HiMap 3)) /
          linM (cubeVertex c (face13HiMap 0)) (cubeVertex c (face13HiMap 2)) *
        (Jpv (cubeVertex c (face13HiMap 2)) / Jpv (cubeVertex c (face13HiMap 3))) := fun c ↦ by
      dsimp only [slopeR]; rw [← liftEval4to11_slope4 _ (hinj_hi c)]
      rw [hr_eq]; simp only [map_mul, map_div₀, map_add, map_neg, map_one, AlgHom.commutes,
        liftEval4to11_evalUnivar]
      dsimp only [linM, Jv, Jpv, cMr, dMr, cubeRestrict]; ring
    dsimp only at hI2
    rw [hev_q 4, hev_r 0, hev_r 7, hev_q 3] at hI2
    rw [show cubeVertex 4 (face13HiMap 0) = 6 from by decide,
      show cubeVertex 4 (face13HiMap 1) = 11 from by decide,
      show cubeVertex 4 (face13HiMap 2) = 13 from by decide,
      show cubeVertex 4 (face13HiMap 3) = 15 from by decide,
      show cubeVertex 0 (face13HiMap 0) = 2 from by decide,
      show cubeVertex 0 (face13HiMap 1) = 5 from by decide,
      show cubeVertex 0 (face13HiMap 2) = 8 from by decide,
      show cubeVertex 0 (face13HiMap 3) = 11 from by decide,
      show cubeVertex 7 (face13HiMap 0) = 9 from by decide,
      show cubeVertex 7 (face13HiMap 1) = 12 from by decide,
      show cubeVertex 7 (face13HiMap 2) = 14 from by decide,
      show cubeVertex 7 (face13HiMap 3) = 15 from by decide,
      show cubeVertex 3 (face13HiMap 0) = 3 from by decide,
      show cubeVertex 3 (face13HiMap 1) = 8 from by decide,
      show cubeVertex 3 (face13HiMap 2) = 10 from by decide,
      show cubeVertex 3 (face13HiMap 3) = 14 from by decide] at hI2
    have halg : ∀ (a1 b1 c1 d1 a2 b2 c2 d2 j8 j11 j14 j15 : RatF (Fin 11) K),
        b1 ≠ 0 → d1 ≠ 0 → c1 ≠ 0 → b2 ≠ 0 → a2 ≠ 0 → d2 ≠ 0 →
        j8 ≠ 0 → j11 ≠ 0 → j14 ≠ 0 → j15 ≠ 0 →
        (-a1 / b1 * (j11 / j15)) * (-c1 / d1 * (j8 / j11)) =
          (-a2 / b2 * (j14 / j15)) * (-c2 / d2 * (j8 / j14)) →
        a1 / a2 = ((c2 * d1) / (d2 * b2)) * (b1 / c1) := by
      intro a1 b1 c1 d1 a2 b2 c2 d2 j8 j11 j14 j15 hb1 hd1 hc1 hb2 ha2 hd2 hj8 hj11 hj14 hj15 h
      field_simp [hb1, hd1, hc1, hb2, ha2, hd2, hj8, hj11, hj14, hj15] at h ⊢
      linear_combination h
    exact halg (linK 13 15) (linK 6 11) (linM 5 11) (linM 2 8) (linM 12 15) (linM 9 14)
      (linK 10 14) (linK 3 8) (Jpv 8) (Jpv 11) (Jpv 14) (Jpv 15)
      hK_6_11 hM_2_8 hM_5_11 hM_9_14 hM_12_15 hK_3_8 (hJp_ne 8) (hJp_ne 11) (hJp_ne 14) (hJp_ne 15) hI2
  -- Define vector field `V17 f := ∂_1 f - q(lo 1) * ∂_7 f`!
  let lam17 : RatF (Fin 11) K := slopeQ a b (fun j ↦ cubeRestrict P 1 (face13LoMap j))
  let V17 : RatF (Fin 11) K → RatF (Fin 11) K := fun f ↦ pderivFrac 1 f - lam17 * pderivFrac 7 f
  have hV17_add : ∀ x y, V17 (x + y) = V17 x + V17 y := fun x y ↦ by
    dsimp only [V17]; rw [pderivFrac_add, pderivFrac_add]; ring
  have hV17_sub : ∀ x y, V17 (x - y) = V17 x - V17 y := fun x y ↦ by
    dsimp only [V17]; rw [pderivFrac_sub, pderivFrac_sub]; ring
  have hV17_mul : ∀ x y, V17 (x * y) = V17 x * y + x * V17 y := fun x y ↦ by
    dsimp only [V17]; rw [pderivFrac_mul, pderivFrac_mul]; ring
  have hV17_div : ∀ x y, V17 (x / y) = (V17 x * y - x * V17 y) / y ^ 2 := fun x y ↦ by
    dsimp only [V17]; rw [pderivFrac_div, pderivFrac_div]; ring
  have hV17_C : ∀ c : K, V17 (algebraMap K (RatF (Fin 11) K) c) = 0 := fun c ↦ by
    dsimp only [V17]; rw [pderivFrac_C, pderivFrac_C]; ring
  have hV17_J : ∀ v : Fin 16, V17 (Jv v) = Jpv v * V17 (solCoord P v) := fun v ↦ by
    dsimp only [V17, Jv, Jpv]; rw [pderivFrac_evalUnivar, pderivFrac_evalUnivar]; ring
  -- `V17` kills `{2, 3, 5, 6, 8, 9, 10, 12, 13, 14}`!
  have hV17_init : ∀ v ∈ ({2, 3, 5, 6, 8, 9, 10} : Finset (Fin 16)), V17 (solCoord P v) = 0 := by
    intro v hv; dsimp only [V17]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(face13_pderiv_init 1 2 (by decide)).trans (if_neg (by decide)), (face13_pderiv_init 7 2 (by decide)).trans (if_neg (by decide))]; ring
    · rw [(face13_pderiv_init 1 3 (by decide)).trans (if_neg (by decide)), (face13_pderiv_init 7 3 (by decide)).trans (if_neg (by decide))]; ring
    · rw [(face13_pderiv_init 1 5 (by decide)).trans (if_neg (by decide)), (face13_pderiv_init 7 5 (by decide)).trans (if_neg (by decide))]; ring
    · rw [(face13_pderiv_init 1 6 (by decide)).trans (if_neg (by decide)), (face13_pderiv_init 7 6 (by decide)).trans (if_neg (by decide))]; ring
    · rw [(face13_pderiv_init 1 8 (by decide)).trans (if_neg (by decide)), (face13_pderiv_init 7 8 (by decide)).trans (if_neg (by decide))]; ring
    · rw [(face13_pderiv_init 1 9 (by decide)).trans (if_neg (by decide)), (face13_pderiv_init 7 9 (by decide)).trans (if_neg (by decide))]; ring
    · rw [(face13_pderiv_init 1 10 (by decide)).trans (if_neg (by decide)), (face13_pderiv_init 7 10 (by decide)).trans (if_neg (by decide))]; ring
  have hV17_14 : V17 (solCoord P 14) = 0 := by
    have h1 : pderivFrac 1 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 1 3 (by intro s hs; revert s hs; decide)
    have h7 : pderivFrac 7 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
    dsimp only [V17]; rw [h1, h7]; ring
  have hV17_mob : ∀ x : RatF (Fin 11) K, V17 x = 0 →
      V17 ((algebraMap K _ p * x + algebraMap K _ q) / (algebraMap K _ r * x + algebraMap K _ s)) = 0 := fun x hx ↦ by
    rw [hV17_div, hV17_add, hV17_add, hV17_mul, hV17_mul, hV17_C, hV17_C, hV17_C, hV17_C, hx]; ring
  have hV17_lo12 : ∀ (c : Fin 8), (c = 1 ∨ c = 2) →
      V17 (aeval (fun j ↦ cubeRestrict P c (face13LoMap j)) a /
        aeval (fun j ↦ cubeRestrict P c (face13LoMap j)) b) = 0 := fun c hc ↦ by
    have hlo_eq : (fun j ↦ cubeRestrict P c (face13LoMap j)) = (fun j ↦ cubeRestrict P 1 (face13LoMap j)) := by
      rcases hc with rfl | rfl
      · rfl
      · funext j; fin_cases j <;> exact congrArg (solCoord P) (by decide)
    rw [hlo_eq]
    have hB : aeval (fun j ↦ cubeRestrict P 1 (face13LoMap j)) b ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg 1 (by decide) (by decide) hb0
    have hW3 : aeval (fun j ↦ cubeRestrict P 1 (face13LoMap j)) (wronsk4 3 a b) ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg 1 (by decide) (by decide) (wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all 3))
    dsimp only [V17, lam17, slopeQ]
    rw [pderivFrac_aeval_div 1 _ a b hB, pderivFrac_aeval_div 7 _ a b hB, Fin.sum_univ_four, Fin.sum_univ_four]
    rw [cubeRestrict_eq_solCoord P 1 (face13LoMap 0) 0 (by decide),
      cubeRestrict_eq_solCoord P 1 (face13LoMap 1) 1 (by decide),
      cubeRestrict_eq_solCoord P 1 (face13LoMap 2) 4 (by decide),
      cubeRestrict_eq_solCoord P 1 (face13LoMap 3) 7 (by decide)]
    rw [(face13_pderiv_init 1 0 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 1 1 (by decide)).trans (if_pos rfl),
      (face13_pderiv_init 1 4 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 1 7 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 0 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 1 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 4 (by decide)).trans (if_neg (by decide)),
      (face13_pderiv_init 7 7 (by decide)).trans (if_pos rfl)]
    field_simp [hB, hW3]; ring
  have hV17_div_zero : ∀ A B C : RatF (Fin 11) K, C ≠ 0 → A / C ^ 2 - lam17 * (B / C ^ 2) = 0 → A - lam17 * B = 0 :=
    fun A B C hC h ↦ by field_simp [hC] at h; linear_combination h
  have hV17_12 : V17 (solCoord P 12) = 0 := by
    have hprops := face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 1
    have hmob := (congrArg V17 hprops.2.2.2.2).trans (hV17_mob _ (hV17_lo12 1 (Or.inl rfl)))
    dsimp only [V17] at hmob
    rw [pderivFrac_aeval_div 1 _ a b hprops.2.1, pderivFrac_aeval_div 7 _ a b hprops.2.1,
      Fin.sum_univ_four, Fin.sum_univ_four] at hmob
    have hmob' := hV17_div_zero _ _ _ hprops.2.1 hmob
    have h0 : aeval (fun j ↦ cubeRestrict P 1 (face13HiMap j)) (wronsk4 3 a b) *
        (pderivFrac 1 (solCoord P 12) - lam17 * pderivFrac 7 (solCoord P 12)) = 0 := by
      have h2 := hV17_init 2 (by decide); have h5 := hV17_init 5 (by decide); have h9 := hV17_init 9 (by decide)
      dsimp only [V17] at h2 h5 h9
      rw [cubeRestrict_eq_solCoord P 1 (face13HiMap 0) 2 (by decide),
        cubeRestrict_eq_solCoord P 1 (face13HiMap 1) 5 (by decide),
        cubeRestrict_eq_solCoord P 1 (face13HiMap 2) 9 (by decide),
        cubeRestrict_eq_solCoord P 1 (face13HiMap 3) 12 (by decide)] at hmob'
      linear_combination hmob' - aeval _ (wronsk4 0 a b) * h2 - aeval _ (wronsk4 1 a b) * h5 - aeval _ (wronsk4 2 a b) * h9
    exact (mul_eq_zero.mp h0).resolve_left hprops.2.2.1
  have hV17_13 : V17 (solCoord P 13) = 0 := by
    have hprops := face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 2
    have hmob := (congrArg V17 hprops.2.2.2.2).trans (hV17_mob _ (hV17_lo12 2 (Or.inr rfl)))
    dsimp only [V17] at hmob
    rw [pderivFrac_aeval_div 1 _ a b hprops.2.1, pderivFrac_aeval_div 7 _ a b hprops.2.1,
      Fin.sum_univ_four, Fin.sum_univ_four] at hmob
    have hmob' := hV17_div_zero _ _ _ hprops.2.1 hmob
    have h0 : aeval (fun j ↦ cubeRestrict P 2 (face13HiMap j)) (wronsk4 3 a b) *
        (pderivFrac 1 (solCoord P 13) - lam17 * pderivFrac 7 (solCoord P 13)) = 0 := by
      have h3 := hV17_init 3 (by decide); have h6 := hV17_init 6 (by decide); have h10 := hV17_init 10 (by decide)
      dsimp only [V17] at h3 h6 h10
      rw [cubeRestrict_eq_solCoord P 2 (face13HiMap 0) 3 (by decide),
        cubeRestrict_eq_solCoord P 2 (face13HiMap 1) 6 (by decide),
        cubeRestrict_eq_solCoord P 2 (face13HiMap 2) 10 (by decide),
        cubeRestrict_eq_solCoord P 2 (face13HiMap 3) 13 (by decide)] at hmob'
      linear_combination hmob' - aeval _ (wronsk4 0 a b) * h3 - aeval _ (wronsk4 1 a b) * h6 - aeval _ (wronsk4 2 a b) * h10
    exact (mul_eq_zero.mp h0).resolve_left hprops.2.2.1
  -- Compute `V17 (Jv 11) ≠ 0` and `V17 (Jv 15) = (linK 14 15 / linK 8 11) * V17 (Jv 11)` from `cube 6`!
  have hV17_J11_ne : V17 (Jv 11) ≠ 0 := by
    have h7_11 : pderivFrac 7 (solCoord P 11) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 7 0 (by intro s hs; revert s hs; decide)
    rw [hV17_J]; dsimp only [V17]; rw [h7_11, mul_zero, sub_zero]
    exact mul_ne_zero (hJp_ne 11) (pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 0 (s := 1) (by decide))
  have hV17_J15 : V17 (Jv 15) = (linK 14 15 / linK 8 11) * V17 (Jv 11) := by
    have hprops6 := face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 6
    have hB_lo6 : aeval (fun j ↦ cubeRestrict P 6 (face13LoMap j)) b ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg 6 (by decide) (by decide) hb0
    have hlo6_kill : V17 (aeval (fun j ↦ cubeRestrict P 6 (face13LoMap j)) a /
        aeval (fun j ↦ cubeRestrict P 6 (face13LoMap j)) b) = 0 := by
      dsimp only [V17]
      rw [pderivFrac_aeval_div 1 _ a b hB_lo6, pderivFrac_aeval_div 7 _ a b hB_lo6,
        Fin.sum_univ_four, Fin.sum_univ_four]
      have h3 := hV17_init 3 (by decide); have h6 := hV17_init 6 (by decide)
      have h10 := hV17_init 10 (by decide); have h13 := hV17_13
      dsimp only [V17] at h3 h6 h10 h13
      rw [cubeRestrict_eq_solCoord P 6 (face13LoMap 0) 3 (by decide),
        cubeRestrict_eq_solCoord P 6 (face13LoMap 1) 6 (by decide),
        cubeRestrict_eq_solCoord P 6 (face13LoMap 2) 10 (by decide),
        cubeRestrict_eq_solCoord P 6 (face13LoMap 3) 13 (by decide)]
      field_simp [hB_lo6]
      linear_combination aeval _ (wronsk4 0 a b) * h3 + aeval _ (wronsk4 1 a b) * h6 +
        aeval _ (wronsk4 2 a b) * h10 + aeval _ (wronsk4 3 a b) * h13
    have hmob := (congrArg V17 hprops6.2.2.2.2).trans (hV17_mob _ hlo6_kill)
    dsimp only [V17] at hmob
    rw [pderivFrac_aeval_div 1 _ a b hprops6.2.1, pderivFrac_aeval_div 7 _ a b hprops6.2.1,
      Fin.sum_univ_four, Fin.sum_univ_four] at hmob
    have hmob' := hV17_div_zero _ _ _ hprops6.2.1 hmob
    have hrel6 : aeval (fun j ↦ cubeRestrict P 6 (face13HiMap j)) (wronsk4 1 a b) * V17 (solCoord P 11) +
        aeval (fun j ↦ cubeRestrict P 6 (face13HiMap j)) (wronsk4 3 a b) * V17 (solCoord P 15) = 0 := by
      have h8 := hV17_init 8 (by decide); have h14 := hV17_14
      dsimp only [V17] at h8 h14 ⊢
      rw [cubeRestrict_eq_solCoord P 6 (face13HiMap 0) 8 (by decide),
        cubeRestrict_eq_solCoord P 6 (face13HiMap 1) 11 (by decide),
        cubeRestrict_eq_solCoord P 6 (face13HiMap 2) 14 (by decide),
        cubeRestrict_eq_solCoord P 6 (face13HiMap 3) 15 (by decide)] at hmob'
      linear_combination hmob' - aeval _ (wronsk4 0 a b) * h8 - aeval _ (wronsk4 2 a b) * h14
    have hq6 : aeval (fun j ↦ cubeRestrict P 6 (face13HiMap j)) (wronsk4 1 a b) /
        aeval (fun j ↦ cubeRestrict P 6 (face13HiMap j)) (wronsk4 3 a b) =
        -(linK 14 15 / linK 8 11) * (Jpv 11 / Jpv 15) := by
      rw [← liftEval4to11_slope4 _ (hinj_hi 6), hq_eq]
      simp only [map_mul, map_div₀, map_add, map_neg, map_one, AlgHom.commutes, liftEval4to11_evalUnivar]
      rw [cubeRestrict_eq_solCoord P 6 (face13HiMap 0) 8 (by decide),
        cubeRestrict_eq_solCoord P 6 (face13HiMap 1) 11 (by decide),
        cubeRestrict_eq_solCoord P 6 (face13HiMap 2) 14 (by decide),
        cubeRestrict_eq_solCoord P 6 (face13HiMap 3) 15 (by decide)]
      dsimp only [linK, Jv, Jpv, cKr, dKr]; ring
    rw [hV17_J 15, hV17_J 11]
    have hW3 := hprops6.2.2.1; have h811 := hK_8_11
    have halg : ∀ (w1 w3 v11 v15 l14 l8 j11 j15 : RatF (Fin 11) K),
        w3 ≠ 0 → l8 ≠ 0 → j15 ≠ 0 →
        w1 * v11 + w3 * v15 = 0 → w1 / w3 = -(l14 / l8) * (j11 / j15) →
        j15 * v15 = l14 / l8 * (j11 * v11) := by
      intro w1 w3 v11 v15 l14 l8 j11 j15 hw3 hl8 hj15 hr hq
      field_simp [hw3, hl8, hj15] at hq ⊢
      refine mul_left_cancel₀ hw3 ?_
      linear_combination l8 * j15 * hr - v11 * hq
    exact halg _ _ _ _ _ _ _ _ hW3 h811 (hJp_ne 15) hrel6 hq6
  -- Apply `V17` to `hS_eq`: gives the master `V17`-log equation!
  have hV17_R0 : V17 R0 = 0 := by
    have hJv0 : ∀ w ∈ ({2, 3, 8, 9, 10, 14} : Finset (Fin 16)), V17 (Jv w) = 0 := fun w hw ↦ by
      rw [hV17_J]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hV17_init 2 (by decide), mul_zero]
      · rw [hV17_init 3 (by decide), mul_zero]
      · rw [hV17_init 8 (by decide), mul_zero]
      · rw [hV17_init 9 (by decide), mul_zero]
      · rw [hV17_init 10 (by decide), mul_zero]
      · rw [hV17_14, mul_zero]
    have hV_linK : ∀ u v : Fin 16, V17 (Jv u) = 0 → V17 (Jv v) = 0 → V17 (linK u v) = 0 := fun u v hu hv ↦ by
      dsimp only [linK]; rw [hV17_add, hV17_add, hV17_mul, hV17_C, hV17_C, hu, hv]; simp
    have hV_linM : ∀ u v : Fin 16, V17 (Jv u) = 0 → V17 (Jv v) = 0 → V17 (linM u v) = 0 := fun u v hu hv ↦ by
      dsimp only [linM]; rw [hV17_add, hV17_add, hV17_mul, hV17_C, hV17_C, hu, hv]; simp
    dsimp only [R0]
    rw [hV17_div, hV17_mul, hV17_mul,
      hV_linK 10 14 (hJv0 10 (by decide)) (hJv0 14 (by decide)),
      hV_linM 2 8 (hJv0 2 (by decide)) (hJv0 8 (by decide)),
      hV_linK 3 8 (hJv0 3 (by decide)) (hJv0 8 (by decide)),
      hV_linM 9 14 (hJv0 9 (by decide)) (hJv0 14 (by decide))]; simp
  have hV17_log : (cKr * linM 12 15 - cMr * linK 13 15) * linK 14 15 /
      (linK 13 15 * linM 12 15 * linK 8 11) =
      (cKr * linM 5 11 - cMr * linK 6 11) / (linK 6 11 * linM 5 11) := by
    have hVS := congrArg V17 hS_eq
    have hJv_kill : ∀ w ∈ ({5, 6, 12, 13} : Finset (Fin 16)), V17 (Jv w) = 0 := fun w hw ↦ by
      rw [hV17_J]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [hV17_init 5 (by decide), mul_zero]
      · rw [hV17_init 6 (by decide), mul_zero]
      · rw [hV17_12, mul_zero]
      · rw [hV17_13, mul_zero]
    have hV_linK15 : V17 (linK 13 15) = cKr * ((linK 14 15 / linK 8 11) * V17 (Jv 11)) := by
      change V17 (Jv 13 + cKr * Jv 15 + dKr) = _
      rw [hV17_add, hV17_add, hV17_mul, hV17_C, hV17_C, hJv_kill 13 (by decide), hV17_J15]; ring
    have hV_linM15 : V17 (linM 12 15) = cMr * ((linK 14 15 / linK 8 11) * V17 (Jv 11)) := by
      change V17 (Jv 12 + cMr * Jv 15 + dMr) = _
      rw [hV17_add, hV17_add, hV17_mul, hV17_C, hV17_C, hJv_kill 12 (by decide), hV17_J15]; ring
    have hV_linK11 : V17 (linK 6 11) = cKr * V17 (Jv 11) := by
      change V17 (Jv 6 + cKr * Jv 11 + dKr) = _
      rw [hV17_add, hV17_add, hV17_mul, hV17_C, hV17_C, hJv_kill 6 (by decide)]; ring
    have hV_linM11 : V17 (linM 5 11) = cMr * V17 (Jv 11) := by
      change V17 (Jv 5 + cMr * Jv 11 + dMr) = _
      rw [hV17_add, hV17_add, hV17_mul, hV17_C, hV17_C, hJv_kill 5 (by decide)]; ring
    have hV_lhs : V17 S = (cKr * linM 12 15 - cMr * linK 13 15) * (linK 14 15 / linK 8 11) * V17 (Jv 11) /
        linM 12 15 ^ 2 := by
      change V17 (linK 13 15 / linM 12 15) = _
      rw [hV17_div, hV_linK15, hV_linM15]; ring
    have hV_rhs : V17 (R0 * (linK 6 11 / linM 5 11)) =
        R0 * ((cKr * linM 5 11 - cMr * linK 6 11) * V17 (Jv 11) / linM 5 11 ^ 2) := by
      rw [hV17_mul, hV17_R0, zero_mul, zero_add, hV17_div, hV_linK11, hV_linM11]; ring
    have hVS_div : V17 S / (linK 13 15 / linM 12 15) =
        V17 (R0 * (linK 6 11 / linM 5 11)) / (R0 * (linK 6 11 / linM 5 11)) := by
      change V17 S / S = _; rw [hVS, hS_eq]
    rw [hV_lhs, hV_rhs] at hVS_div
    have halg : ∀ (cK' cM' L13 L12 L14 L8 L6 L5 R0' v11 : RatF (Fin 11) K),
        L6 ≠ 0 → L13 ≠ 0 → L5 ≠ 0 → L12 ≠ 0 → L8 ≠ 0 → R0' ≠ 0 → v11 ≠ 0 →
        ((cK' * L12 - cM' * L13) * (L14 / L8) * v11 / L12 ^ 2) / (L13 / L12) =
          (R0' * ((cK' * L5 - cM' * L6) * v11 / L5 ^ 2)) / (R0' * (L6 / L5)) →
        (cK' * L12 - cM' * L13) * L14 / (L13 * L12 * L8) = (cK' * L5 - cM' * L6) / (L6 * L5) := by
      intro cK' cM' L13 L12 L14 L8 L6 L5 R0' v11 hL6 hL13 hL5 hL12 hL8 hR hv h
      field_simp [hL6, hL13, hL5, hL12, hL8, hR, hv] at h ⊢
      linear_combination h
    exact halg cKr cMr (linK 13 15) (linM 12 15) (linK 14 15) (linK 8 11) (linK 6 11) (linM 5 11)
      R0 (V17 (Jv 11)) hK_6_11 hK_13_15 hM_5_11 hM_12_15 hK_8_11 hR0_ne_top hV17_J11_ne hVS_div
  -- Split into the 3 cases `(cK = 0, cM ≠ 0)`, `(cK ≠ 0, cM = 0)`, `(cK ≠ 0, cM ≠ 0)`!
  have hpd_cKr : ∀ u, pderivFrac u cKr = 0 := fun u ↦ pderivFrac_C u cK
  have hpd_dKr : ∀ u, pderivFrac u dKr = 0 := fun u ↦ pderivFrac_C u dK
  have hpd_cMr : ∀ u, pderivFrac u cMr = 0 := fun u ↦ pderivFrac_C u cM
  have hpd_dMr : ∀ u, pderivFrac u dMr = 0 := fun u ↦ pderivFrac_C u dM
  by_cases hcK0 : cK = 0
  · -- Subcase 1: `cK = 0, cM ≠ 0` → `(J14 + dK)/(J13 + dK)` free of `u = 7` → `∂_7 y_13 = 0`!
    have hcM0 : cM ≠ 0 := hc_ne.resolve_left (not_not.mpr hcK0)
    have hcKr0 : cKr = 0 := by dsimp only [cKr]; rw [hcK0, map_zero]
    have hcMr_ne : cMr ≠ 0 := (map_ne_zero _).mpr hcM0
    rw [hcKr0] at hV17_log
    have hT_eq : linK 14 15 / linK 13 15 = linK 8 11 / (R0 * linK 6 11) := by
      have halg : ∀ (cM' L13 L12 L14 L8 L6 L5 R0' : RatF (Fin 11) K),
          cM' ≠ 0 → L6 ≠ 0 → L13 ≠ 0 → L5 ≠ 0 → L12 ≠ 0 → L8 ≠ 0 → R0' ≠ 0 →
          L13 / L12 = R0' * (L6 / L5) →
          (0 * L12 - cM' * L13) * L14 / (L13 * L12 * L8) = (0 * L5 - cM' * L6) / (L6 * L5) →
          L14 / L13 = L8 / (R0' * L6) := by
        intro cM' L13 L12 L14 L8 L6 L5 R0' hcM hL6 hL13 hL5 hL12 hL8 hR hS hlog
        have hS' : L13 * L5 = R0' * L6 * L12 := by field_simp [hL12, hL5] at hS; linear_combination hS
        have h14_5 : L14 * L5 = L12 * L8 := by
          field_simp [hL6, hL13, hL5, hL12, hL8] at hlog
          have hfac : cM' * L13 * L6 * (L14 * L5 - L12 * L8) = 0 := by linear_combination -hlog
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hcM hL13) hL6))
        field_simp [hL13, hR, hL6]
        refine mul_left_cancel₀ hL5 ?_
        linear_combination R0' * L6 * h14_5 - L8 * hS'
      exact halg cMr (linK 13 15) (linM 12 15) (linK 14 15) (linK 8 11) (linK 6 11) (linM 5 11) R0
        hcMr_ne hK_6_11 hK_13_15 hM_5_11 hM_12_15 hK_8_11 hR0_ne_top hS_eq hV17_log
    -- Note `linK u v = Jv u + dKr` since `cKr = 0`!
    have h7_J : ∀ v ∈ ({2, 3, 6, 8, 9, 10, 14} : Finset (Fin 16)), pderivFrac 7 (Jv v) = 0 := fun v hv ↦ by
      dsimp only [Jv]; rw [pderivFrac_evalUnivar]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [(face13_pderiv_init 7 2 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face13_pderiv_init 7 3 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face13_pderiv_init 7 6 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face13_pderiv_init 7 8 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face13_pderiv_init 7 9 (by decide)).trans (if_neg (by decide)), mul_zero]
      · rw [(face13_pderiv_init 7 10 (by decide)).trans (if_neg (by decide)), mul_zero]
      · have h14 : pderivFrac 7 (solCoord P 14) = 0 :=
          pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
        rw [h14, mul_zero]
    have h7_rhs : pderivFrac 7 (linK 8 11 / (R0 * linK 6 11)) = 0 := by
      have h7_lK : ∀ u v : Fin 16, pderivFrac 7 (Jv u) = 0 → pderivFrac 7 (linK u v) = 0 := fun u v hu ↦ by
        dsimp only [linK]; rw [hcKr0, zero_mul, add_zero, pderivFrac_add, hpd_dKr, hu, add_zero]
      have h7_lM : ∀ u v : Fin 16, pderivFrac 7 (Jv u) = 0 → pderivFrac 7 (Jv v) = 0 →
          pderivFrac 7 (linM u v) = 0 := fun u v hu hv ↦ by
        dsimp only [linM]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cMr, hpd_dMr, hu, hv]; simp
      have h7_R0 : pderivFrac 7 R0 = 0 := by
        dsimp only [R0]
        rw [pderivFrac_div, pderivFrac_mul, pderivFrac_mul,
          h7_lK 10 14 (h7_J 10 (by decide)),
          h7_lM 2 8 (h7_J 2 (by decide)) (h7_J 8 (by decide)),
          h7_lK 3 8 (h7_J 3 (by decide)),
          h7_lM 9 14 (h7_J 9 (by decide)) (h7_J 14 (by decide))]; simp
      rw [pderivFrac_div, pderivFrac_mul, h7_R0, h7_lK 8 11 (h7_J 8 (by decide)),
        h7_lK 6 11 (h7_J 6 (by decide))]; simp
    have h7_lhs := congrArg (pderivFrac 7) hT_eq
    rw [h7_rhs] at h7_lhs
    dsimp only [linK] at h7_lhs; rw [hcKr0] at h7_lhs; simp only [zero_mul, add_zero] at h7_lhs
    rw [pderivFrac_div, pderivFrac_add, pderivFrac_add, hpd_dKr, h7_J 14 (by decide)] at h7_lhs
    have h41' : Jv 13 + dKr ≠ 0 := by
      have := hK_13_15; dsimp only [linK] at this; rw [hcKr0] at this; simpa using this
    have h61' : Jv 14 + dKr ≠ 0 := by
      have := hK_14_15; dsimp only [linK] at this; rw [hcKr0] at this; simpa using this
    have hnum := (div_eq_zero_iff.mp h7_lhs).resolve_right (pow_ne_zero 2 h41')
    have h7_13 : pderivFrac 7 (Jv 13) = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp (by linear_combination hnum))).resolve_left h61'
    dsimp only [Jv] at h7_13; rw [pderivFrac_evalUnivar] at h7_13
    exact pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 5) (by decide)
      ((mul_eq_zero.mp h7_13).resolve_left (hJp_ne 13))
  · by_cases hcM0 : cM = 0
    · -- Subcase 2: `cK ≠ 0, cM = 0` → `(J12 + dM)/(J5 + dM)` free of `u = 5` → `face13_kill_of_J12_div_J5_free5`!
      have hcMr0 : cMr = 0 := by dsimp only [cMr]; rw [hcM0, map_zero]
      have hcKr_ne : cKr ≠ 0 := (map_ne_zero _).mpr hcK0
      rw [hcMr0] at hV17_log
      simp only [zero_mul, sub_zero] at hV17_log
      have hT_eq : linK 14 15 / linK 13 15 = linK 8 11 / linK 6 11 := by
        have halg : ∀ (cK' L13 L12 L14 L8 L6 L5 : RatF (Fin 11) K),
            cK' ≠ 0 → L6 ≠ 0 → L13 ≠ 0 → L5 ≠ 0 → L12 ≠ 0 → L8 ≠ 0 →
            cK' * L12 * L14 / (L13 * L12 * L8) = cK' * L5 / (L6 * L5) →
            L14 / L13 = L8 / L6 := by
          intro cK' L13 L12 L14 L8 L6 L5 hcK hL6 hL13 hL5 hL12 hL8 hlog
          field_simp [hcK, hL6, hL13, hL5, hL12, hL8] at hlog ⊢
          linear_combination hlog
        exact halg cKr (linK 13 15) (linM 12 15) (linK 14 15) (linK 8 11) (linK 6 11) (linM 5 11)
          hcKr_ne hK_6_11 hK_13_15 hM_5_11 hM_12_15 hK_8_11 hV17_log
      -- Subtract 1 and multiply by `hS_eq`: `(Jv 14 - Jv 13)/(Jv 12 + dM) = R0 * (Jv 8 - Jv 6)/(Jv 5 + dM)`!
      have hJ86_ne : Jv 8 - Jv 6 ≠ 0 := fun h0 ↦ by
        have hpd := congrArg (pderivFrac 8) h0
        rw [pderivFrac_zero, pderivFrac_sub, pderivFrac_evalUnivar, pderivFrac_evalUnivar,
          (face13_pderiv_init 8 8 (by decide)).trans (if_pos rfl), (face13_pderiv_init 8 6 (by decide)).trans (if_neg (by decide)),
          mul_one, mul_zero, sub_zero] at hpd
        exact hJp_ne 8 hpd
      have hratio5 : (Jv 12 + dMr) / (Jv 5 + dMr) = (Jv 14 - Jv 13) / (R0 * (Jv 8 - Jv 6)) := by
        have h03' : Jv 5 + dMr ≠ 0 := by
          have := hM_5_11; dsimp only [linM] at this; rw [hcMr0] at this; simpa using this
        have h73' : Jv 12 + dMr ≠ 0 := by
          have := hM_12_15; dsimp only [linM] at this; rw [hcMr0] at this; simpa using this
        have hS' : linK 13 15 * (Jv 5 + dMr) = R0 * linK 6 11 * (Jv 12 + dMr) := by
          have hS0 : linK 13 15 / (Jv 12 + dMr) = R0 * (linK 6 11 / (Jv 5 + dMr)) := by
            dsimp only [S, linM] at hS_eq; rw [hcMr0] at hS_eq; simpa using hS_eq
          have halg : ∀ (a b c d r : RatF (Fin 11) K), b ≠ 0 → d ≠ 0 → a / b = r * (c / d) → a * d = r * c * b := by
            intro a b c d r hb hd h; field_simp [hb, hd] at h; linear_combination h
          exact halg _ _ _ _ _ h73' h03' hS0
        have hT1 : (Jv 14 - Jv 13) * linK 6 11 = (Jv 8 - Jv 6) * linK 13 15 := by
          have hT0 : linK 14 15 * linK 6 11 = linK 8 11 * linK 13 15 :=
            (div_eq_div_iff hK_13_15 hK_6_11).mp hT_eq
          dsimp only [linK] at hT0 ⊢; linear_combination hT0
        have halg : ∀ (j12d j5d d14 d86 L6 L13 R0' : RatF (Fin 11) K),
            j5d ≠ 0 → R0' ≠ 0 → d86 ≠ 0 → L6 ≠ 0 → L13 ≠ 0 →
            L13 * j5d = R0' * L6 * j12d → d14 * L6 = d86 * L13 →
            j12d / j5d = d14 / (R0' * d86) := by
          intro j12d j5d d14 d86 L6 L13 R0' hj5 hR hd86 hL6 _hL13 h1 h2
          field_simp [hj5, hR, hd86]
          refine mul_left_cancel₀ hL6 ?_
          linear_combination -d86 * h1 - j5d * h2
        exact halg (Jv 12 + dMr) (Jv 5 + dMr) (Jv 14 - Jv 13) (Jv 8 - Jv 6) (linK 6 11) (linK 13 15) R0
          h03' hR0_ne_top hJ86_ne hK_6_11 hK_13_15 hS' hT1
      have h5_J : ∀ v ∈ ({2, 3, 6, 8, 9, 10, 13, 14} : Finset (Fin 16)), pderivFrac 5 (Jv v) = 0 := fun v hv ↦ by
        dsimp only [Jv]; rw [pderivFrac_evalUnivar]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        have h13 : pderivFrac 5 (solCoord P 13) = 0 :=
          pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by intro s hs; revert s hs; decide)
        have h14 : pderivFrac 5 (solCoord P 14) = 0 :=
          pderivFrac_solCoord_lower_eq_zero hreg 5 3 (by intro s hs; revert s hs; decide)
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [(face13_pderiv_init 5 2 (by decide)).trans (if_neg (by decide)), mul_zero]
        · rw [(face13_pderiv_init 5 3 (by decide)).trans (if_neg (by decide)), mul_zero]
        · rw [(face13_pderiv_init 5 6 (by decide)).trans (if_neg (by decide)), mul_zero]
        · rw [(face13_pderiv_init 5 8 (by decide)).trans (if_neg (by decide)), mul_zero]
        · rw [(face13_pderiv_init 5 9 (by decide)).trans (if_neg (by decide)), mul_zero]
        · rw [(face13_pderiv_init 5 10 (by decide)).trans (if_neg (by decide)), mul_zero]
        · rw [h13, mul_zero]
        · rw [h14, mul_zero]
      have hfree5 : pderivFrac 5 ((Jv 12 + dMr) / (Jv 5 + dMr)) = 0 := by
        have h5_lK : ∀ u v : Fin 16, pderivFrac 5 (Jv u) = 0 → pderivFrac 5 (Jv v) = 0 →
            pderivFrac 5 (linK u v) = 0 := fun u v hu hv ↦ by
          dsimp only [linK]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cKr, hpd_dKr, hu, hv]; simp
        have h5_lM : ∀ u v : Fin 16, pderivFrac 5 (Jv u) = 0 → pderivFrac 5 (Jv v) = 0 →
            pderivFrac 5 (linM u v) = 0 := fun u v hu hv ↦ by
          dsimp only [linM]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cMr, hpd_dMr, hu, hv]; simp
        have h5_R0 : pderivFrac 5 R0 = 0 := by
          dsimp only [R0]
          rw [pderivFrac_div, pderivFrac_mul, pderivFrac_mul,
            h5_lK 10 14 (h5_J 10 (by decide)) (h5_J 14 (by decide)),
            h5_lM 2 8 (h5_J 2 (by decide)) (h5_J 8 (by decide)),
            h5_lK 3 8 (h5_J 3 (by decide)) (h5_J 8 (by decide)),
            h5_lM 9 14 (h5_J 9 (by decide)) (h5_J 14 (by decide))]; simp
        rw [hratio5, pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_sub,
          h5_R0, h5_J 14 (by decide), h5_J 13 (by decide), h5_J 8 (by decide), h5_J 6 (by decide)]; simp
      exact face13_kill_of_J12_div_J5_free5 hirr hMA hvars hGA ha hb ha0 hb0 hpd_all hdet hκ0 hP
        hjp0 hjq0 hjp_d (by ring) hq_eq_orig hfree5
    · -- Subcase 3: `cK ≠ 0 ∧ cM ≠ 0` → delegate to `face13_km1_subcase3`!
      exact face13_km1_subcase3 hirr hMA hvars hGA hjq0 hjp_d hcK0 hcM0 lam17
        ⟨hK_6_11, hK_13_15, hM_5_11, hM_12_15, hK_8_11, hK_10_14, hM_2_8, hK_3_8, hM_9_14⟩
        hS_eq hV17_12 hV17_13 hV17_J11_ne hV17_log


end

end IntegrableSystems.CubeType.O2DirectPhase3
