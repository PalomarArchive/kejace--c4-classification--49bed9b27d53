/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2_12Case2b

/-!
# O2 Direct-Proof Phase 3 — `Face12RankLE2 P → O2TriRankLE2 P`

Proves directly (zero jet-tower imports, pure-kernel Lean 4) that every irreducible, full-support,
multi-affine, generically agreeing 3D cube rule `P : MvPolynomial (Fin 8) K` over
`[Field K] [IsAlgClosed K] [CharZero K]` with `Face12RankLE2 P` (rank ≤ 2 across `{0,1,2,4}|{3,5,6,7}`)
satisfies **`O2TriRankLE2 P`**.

By `face12_slope_dichotomy` (`FaceRank2Sep.lean`), there are three clean cases:
1. **Case 1** (`p/q` free of `(2,3)` and `r` free of `(0,1)`): `(I3)`, Frobenius `(1,2)`, `(I2)`,
   `∂_6`, and `∂_7` force ALL three slopes `(p4, q4, r4)` to separate with the SAME univariate
   rational function `f` (`p4 = (c_q*c_r)*f(0)/f(3)`, `q4 = c_q*f(1)/f(3)`, `r4 = c_r*f(2)/f(3)`).
   Then `zeroFirstOrderType_of_univar_slopes_and_R3_eq_R4` (with `u = 8` for `R 3 = R 4` and
   `u = 5, k_lo = 1, ℓ_kill = 0`) yields `ZeroFirstOrderType P` → `O2TriRankLE2 P`.
2. **Case 2a** (`q4 = k * F / σ0123 F`, `∂_0 F = 0`): `(I4) / (I3)` immediately gives
   `(p/r)(hi 2) = (p/r)(hi 3)` → `∂_6, ∂_7` force `∂_1 (p/r) = ∂_3 (p/r) = 0` →
   `edge2PairRankLE2_of_face12_slopes` → `Edge2PairRankLE2 P` → `O2TriRankLE2 P`.
3. **Case 2b** (`q4 = k * F / σ0123 F`, `∂_0 F ≠ 0`):
   - `S := r4 * G(0,2) / G(1,3)` satisfies `S(hi 1) = S(hi 6)` from `(I2)` → `∂_6` gives `S_1 = q4*S_3`.
   - Frobenius `(1,2)` cancels `S_3` identically and solves explicitly for `1/S`; plugging into
     `V_1(1/S) = 0` yields `G(x,y) = a_1 * (J(x) + c*J(y) + d) / J'(y)`, `c*(k+1) = 0`, and `S = k`.
   - **Subcase `c = 0`**: `(I4)` differentiated wrt `u = 5` forces `∂_3(P̃ / (J_3+d)) = 0` →
     Frobenius `(0,1)` forces `P̃ = (J_3+d)/(J_0+d)` → `(I4)` gives `(J13+d)(J9+d) = (J14+d)(J7+d)` →
     `∂_1 y_13 = 0`, contradiction!
   - **Subcase `k = -1, c ≠ 0`**: `S_3(Φ) = 0` + `V_1(S_3(J)/W_3^2) = 0` gives `S_3(J) = 0` (so `J` is
     Möbius) and `S_W(F) = 0` → `deg_{u_0} ≤ 1` forces `Φ` to be a constant Möbius transform of
     `W = M_0 / N_0` → `(I4)` makes `J_15 = α * J_12 + β` affine in `J_12` (`∂_5 α = ∂_5 β = 0`),
     and differentiating `cube 7` twice wrt `u = 5` gives `r'*J_4*J_10 - s'*J_10 + p'*J_4 - q' = 0` →
     `r' = s' = 0`, contradicting `p'*s' - q'*r' ≠ 0`!
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3

open MvPolynomial IntegrableSystems.CubeType.O2Direct IntegrableSystems.CubeType.O2DirectPhase2

section

variable {K : Type*} [Field K]

private lemma pderivFrac_two_4' (u : Fin 4) : pderivFrac u (2 : RatF (Fin 4) K) = 0 := by
  rw [← one_add_one_eq_two, pderivFrac_add, pderivFrac_one, add_zero]

private lemma pderivFrac_three_4' (u : Fin 4) : pderivFrac u (3 : RatF (Fin 4) K) = 0 := by
  rw [show (3 : RatF (Fin 4) K) = 2 + 1 from by norm_num, pderivFrac_add, pderivFrac_two_4', pderivFrac_one, add_zero]

private lemma pderivFrac_sq_4' (u : Fin 4) (f : RatF (Fin 4) K) :
    pderivFrac u (f ^ 2) = 2 * f * pderivFrac u f := by
  rw [sq, pderivFrac_mul]; ring

private lemma pderivFrac_cube_4' (u : Fin 4) (f : RatF (Fin 4) K) :
    pderivFrac u (f ^ 3) = 3 * f ^ 2 * pderivFrac u f := by
  rw [show f ^ 3 = f * f ^ 2 by ring, pderivFrac_mul, pderivFrac_sq_4']; ring

private lemma degreeOf_pderiv_le_4 (v : Fin 4) (f : MvPolynomial (Fin 4) K) (w : Fin 4) :
    (pderiv v f).degreeOf w ≤ f.degreeOf w := by
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  have hcoeff : (pderiv v f).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hfc : f.coeff (m + Finsupp.single v 1) ≠ 0 := fun h0 ↦ hcoeff (by rw [h0, zero_mul])
  have hle := MvPolynomial.le_degreeOf_of_mem_support w (mem_support_iff.mpr hfc)
  have hmw : m w ≤ (m + Finsupp.single v 1 : Fin 4 →₀ ℕ) w := by simp
  omega

private lemma pderiv_eq_zero_of_degreeOf_zero_4 {v : Fin 4} {f : MvPolynomial (Fin 4) K}
    (h : f.degreeOf v = 0) : pderiv v f = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hm ↦ by
    obtain ⟨m, hms, hmv⟩ := (mem_vars_iff_mem_support v).mp hm
    have hle := MvPolynomial.le_degreeOf_of_mem_support v hms
    have hpos : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
    omega

private lemma natDegree_linear_4 {α β : K} (hα : α ≠ 0) :
    (Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree = 1 := by
  have h1 : (Polynomial.C α * Polynomial.X : Polynomial K).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hα, Polynomial.natDegree_X]
  by_cases hβ : β = 0
  · simp [hβ, h1]
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [h1, Polynomial.natDegree_C]; omega

/-! ### Subcase `k = -1, c ≠ 0`: Schwarzian rigidity (`Φ = M(W)`) + 5-line `u = 5` `x^2` kill -/

set_option maxHeartbeats 800000 in
/-- Pure 4-variable Schwarzian rigidity: if `a, b` are coprime multiaffine polynomials whose slopes
`q4, r4` match `W = M_0 / N_0` (for `k = -1, c ≠ 0`), then `J` is Möbius and `toRat a / toRat b`
is a CONSTANT Möbius transform `(A0 * W + B0) / (C0 * W + D0)` (`A0 * D0 - B0 * C0 ≠ 0`)! -/
private theorem face12_schwarzian_step1_to_4 [CharZero K]
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hrel : IsRelPrime a b)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {jp jq : Polynomial K} {c d : K}
    (hc0 : c ≠ 0) (hjp0 : jp ≠ 0) (hjq0 : jq ≠ 0) (hjp_d : jp.derivative * jq - jp * jq.derivative ≠ 0)
    (hq_eq : slope4 1 a b = algebraMap K _ (-1 : K) *
      ((evalJ4' jp jq 2 + algebraMap K _ c * evalJ4' jp jq 3 + algebraMap K _ d) /
       (evalJ4' jp jq 0 + algebraMap K _ c * evalJ4' jp jq 1 + algebraMap K _ d)) *
      (evalJp4' jp jq 1 / evalJp4' jp jq 3))
    (hr_eq : slope4 2 a b = algebraMap K _ (-1 : K) *
      ((evalJ4' jp jq 1 + algebraMap K _ c * evalJ4' jp jq 3 + algebraMap K _ d) /
       (evalJ4' jp jq 0 + algebraMap K _ c * evalJ4' jp jq 2 + algebraMap K _ d)) *
      (evalJp4' jp jq 2 / evalJp4' jp jq 3)) :
    let J := evalJ4' jp jq
    let cr : RatF (Fin 4) K := algebraMap K _ c
    let dr : RatF (Fin 4) K := algebraMap K _ d
    let M0 := -(cr ^ 2) * J 0 * J 3 + cr ^ 2 * J 1 * J 2 + (1 - cr) * dr * J 0 + cr * dr * (J 1 + J 2) + dr ^ 2
    let N0 := cr ^ 2 * J 3 + cr * (J 1 + J 2) + J 0 + (cr + 1) * dr
    N0 ≠ 0 ∧ pderivFrac 3 (M0 / N0) ≠ 0 ∧
      (∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧
        ∀ t : Fin 4, J t =
          (algebraMap K _ α * toRat (X t) + algebraMap K _ β) /
          (algebraMap K _ γ * toRat (X t) + algebraMap K _ δ)) ∧
      (∃ A B C D : RatF (Fin 4) K,
        (∀ t : Fin 4, t ≠ 0 → pderivFrac t A = 0 ∧ pderivFrac t B = 0 ∧ pderivFrac t C = 0 ∧ pderivFrac t D = 0) ∧
        A * D - B * C ≠ 0 ∧ C * (M0 / N0) + D ≠ 0 ∧
        toRat a / toRat b = (A * (M0 / N0) + B) / (C * (M0 / N0) + D)) := by
  let J := evalJ4' jp jq
  let Jp := evalJp4' jp jq
  let cr : RatF (Fin 4) K := algebraMap K _ c
  let dr : RatF (Fin 4) K := algebraMap K _ d
  let M0 : RatF (Fin 4) K := -(cr ^ 2) * J 0 * J 3 + cr ^ 2 * J 1 * J 2 + (1 - cr) * dr * J 0 + cr * dr * (J 1 + J 2) + dr ^ 2
  let N0 : RatF (Fin 4) K := cr ^ 2 * J 3 + cr * (J 1 + J 2) + J 0 + (cr + 1) * dr
  change slope4 1 a b = algebraMap K _ (-1 : K) * ((J 2 + cr * J 3 + dr) / (J 0 + cr * J 1 + dr)) * (Jp 1 / Jp 3) at hq_eq
  change slope4 2 a b = algebraMap K _ (-1 : K) * ((J 1 + cr * J 3 + dr) / (J 0 + cr * J 2 + dr)) * (Jp 2 / Jp 3) at hr_eq
  have hcr_ne : cr ≠ 0 := (map_ne_zero _).mpr hc0
  have hJp_ne : ∀ t : Fin 4, Jp t ≠ 0 := fun t ↦
    evalUnivar_ne_zero_of_pderivFrac (u := t)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero)
      hjp_d (pow_ne_zero 2 hjq0)
  have hJ_pd : ∀ t : Fin 4, pderivFrac t (J t) = Jp t := fun t ↦ by
    dsimp only [J, Jp, evalJ4', evalJp4']
    rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one]
  have hJ_pd_ne : ∀ s t : Fin 4, s ≠ t → pderivFrac s (J t) = 0 := fun s t hst ↦ by
    dsimp only [J, evalJ4']; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hst.symm, toRat_zero, mul_zero]
  have hJp_free : ∀ s t : Fin 4, s ≠ t → pderivFrac s (Jp t) = 0 := fun s t hst ↦ by
    dsimp only [Jp, evalJp4']; rw [pderivFrac_evalUnivar, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne hst.symm, toRat_zero, mul_zero]
  have hpd_cr : ∀ u, pderivFrac u cr = 0 := fun u ↦ pderivFrac_C u c
  have hpd_dr : ∀ u, pderivFrac u dr = 0 := fun u ↦ pderivFrac_C u d
  have hN0_ne : N0 ≠ 0 := fun h0 ↦ by
    have h := congrArg (pderivFrac 0) h0
    dsimp only [N0] at h
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_mul, pderivFrac_add, pderivFrac_add, pderivFrac_pow, hpd_cr, hpd_dr, pderivFrac_one,
      hJ_pd 0, hJ_pd_ne 0 1 (by decide), hJ_pd_ne 0 2 (by decide), hJ_pd_ne 0 3 (by decide)] at h
    simp only [zero_mul, mul_zero, add_zero, zero_add] at h
    exact hJp_ne 0 h
  have hlin01_ne : J 0 + cr * J 1 + dr ≠ 0 := fun h0 ↦ by
    have h := congrArg (pderivFrac 0) h0
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cr, hpd_dr,
      hJ_pd 0, hJ_pd_ne 0 1 (by decide)] at h
    simp only [zero_mul, mul_zero, add_zero] at h; exact hJp_ne 0 h
  have hlin02_ne : J 0 + cr * J 2 + dr ≠ 0 := fun h0 ↦ by
    have h := congrArg (pderivFrac 0) h0
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_add, pderivFrac_mul, hpd_cr, hpd_dr,
      hJ_pd 0, hJ_pd_ne 0 2 (by decide)] at h
    simp only [zero_mul, mul_zero, add_zero] at h; exact hJp_ne 0 h
  -- Step 1: Compute derivatives of `W := M0 / N0` and verify `V_1(W) = V_2(W) = 0` and `S_3(W) = S_3(J)`!
  let W : RatF (Fin 4) K := M0 / N0
  have hW3 : pderivFrac 3 W = -(cr ^ 2) * (J 0 + cr * J 1 + dr) * (J 0 + cr * J 2 + dr) * Jp 3 / N0 ^ 2 := by
    dsimp only [W, M0, N0]
    simp only [pderivFrac_div, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg,
      pderivFrac_pow, pderivFrac_one, hpd_cr, hpd_dr, hJ_pd 3,
      hJ_pd_ne 3 0 (by decide), hJ_pd_ne 3 1 (by decide), hJ_pd_ne 3 2 (by decide)]
    ring
  have hW3_ne : pderivFrac 3 W ≠ 0 := by
    rw [hW3]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hcr_ne))
      hlin01_ne) hlin02_ne) (hJp_ne 3)) (pow_ne_zero 2 hN0_ne)
  have hW1 : pderivFrac 1 W = slope4 1 a b * pderivFrac 3 W := by
    rw [hq_eq, hW3]
    dsimp only [W, M0, N0]
    simp only [pderivFrac_div, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg,
      pderivFrac_pow, pderivFrac_one, hpd_cr, hpd_dr, hJ_pd 1,
      hJ_pd_ne 1 0 (by decide), hJ_pd_ne 1 2 (by decide), hJ_pd_ne 1 3 (by decide)]
    rw [map_neg, map_one]; field_simp [hN0_ne, hlin01_ne, hJp_ne 3]; ring
  have hW2 : pderivFrac 2 W = slope4 2 a b * pderivFrac 3 W := by
    rw [hr_eq, hW3]
    dsimp only [W, M0, N0]
    simp only [pderivFrac_div, pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_neg,
      pderivFrac_pow, pderivFrac_one, hpd_cr, hpd_dr, hJ_pd 2,
      hJ_pd_ne 2 0 (by decide), hJ_pd_ne 2 1 (by decide), hJ_pd_ne 2 3 (by decide)]
    rw [map_neg, map_one]; field_simp [hN0_ne, hlin02_ne, hJp_ne 3]; ring
  -- Step 2: Schwarzian `S_3(Φ) = 0` (from `deg_3 ≤ 1`) + `S_3(W) = S_3(J)` + `V_1(S_W(F)) = 0` → `S_3(J) = 0`!
  let Φ : RatF (Fin 4) K := toRat a / toRat b
  have hΦ3_ne : pderivFrac 3 Φ ≠ 0 := hpd_all 3
  have hΦ1 : pderivFrac 1 Φ = slope4 1 a b * pderivFrac 3 Φ := by
    rw [slope4_eq_pderivFrac_div hb0 1]; exact (div_mul_cancel₀ _ hΦ3_ne).symm
  have hΦ2 : pderivFrac 2 Φ = slope4 2 a b * pderivFrac 3 Φ := by
    rw [slope4_eq_pderivFrac_div hb0 2]; exact (div_mul_cancel₀ _ hΦ3_ne).symm
  -- `S_3(Φ) = 0` because `a, b` have `degreeOf 3 ≤ 1`!
  have hS3_Φ : 2 * pderivFrac 3 Φ * pderivFrac 3 (pderivFrac 3 (pderivFrac 3 Φ)) -
      3 * pderivFrac 3 (pderivFrac 3 Φ) ^ 2 = 0 := by
    let a1 := pderiv 3 a; let a0 := a - a1 * X 3
    let b1 := pderiv 3 b; let b0 := b - b1 * X 3
    have ha_lin : a = a0 + a1 * X 3 := by dsimp only [a0]; ring
    have hb_lin : b = b0 + b1 * X 3 := by dsimp only [b0]; ring
    have hpd3_a1 : pderiv 3 a1 = 0 := by
      ext m; rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero]
      have hc0 : a.coeff (m + Finsupp.single 3 1 + Finsupp.single 3 1) = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_degreeOf_of_mem_support 3 (MvPolynomial.mem_support_iff.mpr hne)
        have hge : 2 ≤ (m + Finsupp.single 3 1 + Finsupp.single 3 1 : Fin 4 →₀ ℕ) 3 := by simp
        have := ha 3; omega
      rw [hc0]; simp
    have hpd3_b1 : pderiv 3 b1 = 0 := by
      ext m; rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero]
      have hc0 : b.coeff (m + Finsupp.single 3 1 + Finsupp.single 3 1) = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_degreeOf_of_mem_support 3 (MvPolynomial.mem_support_iff.mpr hne)
        have hge : 2 ≤ (m + Finsupp.single 3 1 + Finsupp.single 3 1 : Fin 4 →₀ ℕ) 3 := by simp
        have := hb 3; omega
      rw [hc0]; simp
    have hpd3_a0 : pderiv 3 a0 = 0 := by
      dsimp only [a0]; rw [map_sub, Derivation.leibniz, pderiv_X, Pi.single_eq_same, hpd3_a1]
      dsimp only [a1]; simp [smul_eq_mul]
    have hpd3_b0 : pderiv 3 b0 = 0 := by
      dsimp only [b0]; rw [map_sub, Derivation.leibniz, pderiv_X, Pi.single_eq_same, hpd3_b1]
      dsimp only [b1]; simp [smul_eq_mul]
    have hΦ_d1 : pderivFrac 3 Φ = toRat (a1 * b0 - a0 * b1) / toRat b ^ 2 := by
      dsimp only [Φ]; rw [pderivFrac_div_toRat 3 a b hb0]
      have hW_eq : pderiv 3 a * b - a * pderiv 3 b = a1 * b0 - a0 * b1 := by
        calc pderiv 3 a * b - a * pderiv 3 b = a1 * (b0 + b1 * X 3) - (a0 + a1 * X 3) * b1 := by rw [← ha_lin, ← hb_lin]
          _ = a1 * b0 - a0 * b1 := by ring
      rw [← toRat_mul, ← toRat_mul, ← toRat_sub, hW_eq]
    have hpd_w : pderivFrac 3 (toRat (a1 * b0 - a0 * b1)) = 0 := by
      rw [pderivFrac_toRat, map_sub, Derivation.leibniz, Derivation.leibniz, hpd3_a1, hpd3_a0, hpd3_b1, hpd3_b0]
      simp [toRat_zero]
    have hpd_b : pderivFrac 3 (toRat b) = toRat b1 := by rw [pderivFrac_toRat]
    have hpd_b1 : pderivFrac 3 (toRat b1) = 0 := by rw [pderivFrac_toRat, hpd3_b1, toRat_zero]
    have hb_ne : toRat b ≠ 0 := toRat_ne_zero_iff.mpr hb0
    have hΦ_d2 : pderivFrac 3 (pderivFrac 3 Φ) = -2 * toRat (a1 * b0 - a0 * b1) * toRat b1 / toRat b ^ 3 := by
      rw [hΦ_d1, pderivFrac_div, hpd_w, pderivFrac_pow, hpd_b]; field_simp [hb_ne]; ring
    have hΦ_d3 : pderivFrac 3 (pderivFrac 3 (pderivFrac 3 Φ)) = 6 * toRat (a1 * b0 - a0 * b1) * toRat b1 ^ 2 / toRat b ^ 4 := by
      rw [hΦ_d2, pderivFrac_div, pderivFrac_mul, pderivFrac_mul, pderivFrac_neg, pderivFrac_two_4', hpd_w, hpd_b1,
        pderivFrac_pow, hpd_b]; field_simp [hb_ne]; ring
    rw [hΦ_d3, hΦ_d2, hΦ_d1]; field_simp [hb_ne]; ring
  -- Schwarzian of `J`: `SJ := 2 * Jp 3 * Jppp3 - 3 * Jpp3^2`!
  let Jpp3 := pderivFrac 3 (Jp 3)
  let Jppp3 := pderivFrac 3 Jpp3
  let SJ : RatF (Fin 4) K := (2 * Jp 3 * Jppp3 - 3 * Jpp3 ^ 2) / (2 * Jp 3 ^ 2)
  have hS3_W : (2 * pderivFrac 3 W * pderivFrac 3 (pderivFrac 3 (pderivFrac 3 W)) -
      3 * pderivFrac 3 (pderivFrac 3 W) ^ 2) / (2 * pderivFrac 3 W ^ 2) = SJ := by
    have h3_N0 : pderivFrac 3 N0 = cr ^ 2 * Jp 3 := by
      dsimp only [N0]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_pow,
        pderivFrac_mul, pderivFrac_add, pderivFrac_mul, pderivFrac_add, pderivFrac_one, hpd_cr, hpd_dr,
        hJ_pd 3, hJ_pd_ne 3 0 (by decide), hJ_pd_ne 3 1 (by decide), hJ_pd_ne 3 2 (by decide)]; ring
    have h3_lin : pderivFrac 3 (-(cr ^ 2) * (J 0 + cr * J 1 + dr) * (J 0 + cr * J 2 + dr)) = 0 := by
      rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_neg, pderivFrac_pow, pderivFrac_add, pderivFrac_add,
        pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, hpd_cr, hpd_dr,
        hJ_pd_ne 3 0 (by decide), hJ_pd_ne 3 1 (by decide), hJ_pd_ne 3 2 (by decide)]; ring
    set K0 := -(cr ^ 2) * (J 0 + cr * J 1 + dr) * (J 0 + cr * J 2 + dr)
    have hK0_ne : K0 ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hcr_ne)) hlin01_ne) hlin02_ne
    have hW_d1 : pderivFrac 3 W = K0 * Jp 3 / N0 ^ 2 := hW3
    have hW_d2 : pderivFrac 3 (pderivFrac 3 W) = K0 * (Jpp3 * N0 - 2 * cr ^ 2 * Jp 3 ^ 2) / N0 ^ 3 := by
      have h1 : pderivFrac 3 (K0 * Jp 3) = K0 * Jpp3 := by rw [pderivFrac_mul, h3_lin, zero_mul, zero_add]
      have h2 : pderivFrac 3 (N0 ^ 2) = 2 * N0 * (cr ^ 2 * Jp 3) := by rw [pderivFrac_sq_4', h3_N0]
      rw [hW_d1, pderivFrac_div, h1, h2]; field_simp [hN0_ne]
    have hW_d3 : pderivFrac 3 (pderivFrac 3 (pderivFrac 3 W)) =
        K0 * (Jppp3 * N0 ^ 2 - 6 * cr ^ 2 * Jp 3 * Jpp3 * N0 + 6 * cr ^ 4 * Jp 3 ^ 3) / N0 ^ 4 := by
      have h1 : pderivFrac 3 (Jpp3 * N0 - 2 * cr ^ 2 * Jp 3 ^ 2) =
          Jppp3 * N0 - 3 * cr ^ 2 * Jp 3 * Jpp3 := by
        rw [pderivFrac_sub, pderivFrac_mul, h3_N0, pderivFrac_mul, pderivFrac_mul, pderivFrac_two_4',
          pderivFrac_sq_4', hpd_cr, pderivFrac_sq_4']
        change Jppp3 * N0 + Jpp3 * (cr ^ 2 * Jp 3) -
          ((0 * cr ^ 2 + 2 * (2 * cr * 0)) * Jp 3 ^ 2 + 2 * cr ^ 2 * (2 * Jp 3 * Jpp3)) = _
        ring
      have h2 : pderivFrac 3 (K0 * (Jpp3 * N0 - 2 * cr ^ 2 * Jp 3 ^ 2)) =
          K0 * (Jppp3 * N0 - 3 * cr ^ 2 * Jp 3 * Jpp3) := by
        rw [pderivFrac_mul, h3_lin, zero_mul, zero_add, h1]
      have h3 : pderivFrac 3 (N0 ^ 3) = 3 * N0 ^ 2 * (cr ^ 2 * Jp 3) := by rw [pderivFrac_cube_4', h3_N0]
      rw [hW_d2, pderivFrac_div, h2, h3]; field_simp [hN0_ne]; ring
    rw [hW_d3, hW_d2, hW_d1]; dsimp only [SJ]
    field_simp [hK0_ne, hN0_ne, hJp_ne 3]; ring
  -- Chain rule: `F_W := Φ_3 / W_3`, `L_W := ∂_3(F_W) / (F_W * W_3)`.
  -- Both `F_W` and `L_W` are killed by `V_1 := ∂_1 - q4 * ∂_3` and `V_2 := ∂_2 - r4 * ∂_3`!
  have hV_kill_quot : ∀ (idx : Fin 4) (s_idx : RatF (Fin 4) K) (f : RatF (Fin 4) K),
      pderivFrac idx W = s_idx * pderivFrac 3 W →
      pderivFrac idx f = s_idx * pderivFrac 3 f →
      pderivFrac idx (pderivFrac 3 f / pderivFrac 3 W) =
        s_idx * pderivFrac 3 (pderivFrac 3 f / pderivFrac 3 W) := by
    intro idx s_idx f hWi hfi
    have hf3 : pderivFrac idx (pderivFrac 3 f) = pderivFrac 3 s_idx * pderivFrac 3 f + s_idx * pderivFrac 3 (pderivFrac 3 f) := by
      rw [pderivFrac_comm idx 3 f, hfi, pderivFrac_mul]
    have hW3i : pderivFrac idx (pderivFrac 3 W) = pderivFrac 3 s_idx * pderivFrac 3 W + s_idx * pderivFrac 3 (pderivFrac 3 W) := by
      rw [pderivFrac_comm idx 3 W, hWi, pderivFrac_mul]
    rw [pderivFrac_div idx (pderivFrac 3 f) (pderivFrac 3 W),
      pderivFrac_div 3 (pderivFrac 3 f) (pderivFrac 3 W), hf3, hW3i]; ring
  let FW : RatF (Fin 4) K := pderivFrac 3 Φ / pderivFrac 3 W
  have hFW_ne : FW ≠ 0 := div_ne_zero hΦ3_ne hW3_ne
  have hFW_V1 : pderivFrac 1 FW = slope4 1 a b * pderivFrac 3 FW := hV_kill_quot 1 _ Φ hW1 hΦ1
  have hFW_V2 : pderivFrac 2 FW = slope4 2 a b * pderivFrac 3 FW := hV_kill_quot 2 _ Φ hW2 hΦ2
  let LW : RatF (Fin 4) K := pderivFrac 3 FW / (FW * pderivFrac 3 W)
  have hLW_eq_div : LW = (pderivFrac 3 FW / pderivFrac 3 W) / FW := by
    dsimp only [LW]; rw [div_div, mul_comm FW]
  have hLW_V1 : pderivFrac 1 LW = slope4 1 a b * pderivFrac 3 LW := by
    rw [hLW_eq_div, pderivFrac_div 1 (pderivFrac 3 FW / pderivFrac 3 W) FW,
      pderivFrac_div 3 (pderivFrac 3 FW / pderivFrac 3 W) FW, hV_kill_quot 1 _ FW hW1 hFW_V1, hFW_V1]; ring
  have hLW_V2 : pderivFrac 2 LW = slope4 2 a b * pderivFrac 3 LW := by
    rw [hLW_eq_div, pderivFrac_div 2 (pderivFrac 3 FW / pderivFrac 3 W) FW,
      pderivFrac_div 3 (pderivFrac 3 FW / pderivFrac 3 W) FW, hV_kill_quot 2 _ FW hW2 hFW_V2, hFW_V2]; ring
  let SWF : RatF (Fin 4) K := pderivFrac 3 LW / pderivFrac 3 W - LW ^ 2 / 2
  have hSWF_V1 : pderivFrac 1 SWF = slope4 1 a b * pderivFrac 3 SWF := by
    dsimp only [SWF]; rw [pderivFrac_sub 1, pderivFrac_sub 3, hV_kill_quot 1 _ LW hW1 hLW_V1,
      pderivFrac_div 1 (LW ^ 2) 2, pderivFrac_div 3 (LW ^ 2) 2, pderivFrac_sq_4' 1 LW,
      pderivFrac_sq_4' 3 LW, pderivFrac_two_4', pderivFrac_two_4', hLW_V1]; ring
  have hSWF_eq : SWF = -SJ / pderivFrac 3 W ^ 2 := by
    -- Chain rule identity `SWF * W_3^2 = S_3(Φ) - S_3(W) = 0 - SJ`!
    have hΦ_eq : pderivFrac 3 Φ = FW * pderivFrac 3 W := (div_mul_cancel₀ _ hW3_ne).symm
    have hFW_d1 : pderivFrac 3 FW = LW * FW * pderivFrac 3 W := by
      dsimp only [LW]; rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hFW_ne hW3_ne)]
    have hΦ_d2 : pderivFrac 3 (pderivFrac 3 Φ) = LW * FW * pderivFrac 3 W ^ 2 + FW * pderivFrac 3 (pderivFrac 3 W) := by
      rw [hΦ_eq, pderivFrac_mul, hFW_d1]; ring
    have hΦ_d3 : pderivFrac 3 (pderivFrac 3 (pderivFrac 3 Φ)) =
        pderivFrac 3 LW * FW * pderivFrac 3 W ^ 2 + LW ^ 2 * FW * pderivFrac 3 W ^ 3 +
        3 * LW * FW * pderivFrac 3 W * pderivFrac 3 (pderivFrac 3 W) + FW * pderivFrac 3 (pderivFrac 3 (pderivFrac 3 W)) := by
      rw [hΦ_d2, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_sq_4', pderivFrac_mul, hFW_d1]; ring
    rw [hΦ_d3, hΦ_d2, hΦ_eq] at hS3_Φ
    have hS3_W' : 2 * pderivFrac 3 W * pderivFrac 3 (pderivFrac 3 (pderivFrac 3 W)) -
        3 * pderivFrac 3 (pderivFrac 3 W) ^ 2 = SJ * (2 * pderivFrac 3 W ^ 2) :=
      (div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hW3_ne))).mp hS3_W
    have hfac : FW ^ 2 * pderivFrac 3 W ^ 2 * (2 * pderivFrac 3 W * pderivFrac 3 LW - LW ^ 2 * pderivFrac 3 W ^ 2 + 2 * SJ) = 0 := by
      linear_combination hS3_Φ - FW ^ 2 * hS3_W'
    have h0 : 2 * pderivFrac 3 W * pderivFrac 3 LW - LW ^ 2 * pderivFrac 3 W ^ 2 + 2 * SJ = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (pow_ne_zero 2 hFW_ne) (pow_ne_zero 2 hW3_ne))
    dsimp only [SWF]
    have h2W2 : (2 : RatF (Fin 4) K) * pderivFrac 3 W ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hW3_ne)
    apply mul_left_cancel₀ h2W2
    calc (2 * pderivFrac 3 W ^ 2) * (pderivFrac 3 LW / pderivFrac 3 W - LW ^ 2 / 2)
        = (2 * pderivFrac 3 W) * (pderivFrac 3 W * (pderivFrac 3 LW / pderivFrac 3 W)) -
          pderivFrac 3 W ^ 2 * (2 * (LW ^ 2 / 2)) := by ring
      _ = 2 * pderivFrac 3 W * pderivFrac 3 LW - LW ^ 2 * pderivFrac 3 W ^ 2 := by
          rw [mul_div_cancel₀ _ hW3_ne, mul_div_cancel₀ _ two_ne_zero]; ring
      _ = -(2 * SJ) := by linear_combination h0
      _ = 2 * pderivFrac 3 W ^ 2 * (-SJ / pderivFrac 3 W ^ 2) := by
          rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hW3_ne)]; ring
  -- From `hSWF_V1` + `hSWF_eq`: `SJ = 0`!
  have hSJ_zero : SJ = 0 := by
    rw [hSWF_eq] at hSWF_V1
    have h1_SJ : pderivFrac 1 SJ = 0 := by
      dsimp only [SJ, Jpp3, Jppp3]
      have h1_Jpp : pderivFrac 1 (pderivFrac 3 (Jp 3)) = 0 := by rw [pderivFrac_comm, hJp_free 1 3 (by decide), pderivFrac_zero]
      have h1_Jppp : pderivFrac 1 (pderivFrac 3 (pderivFrac 3 (Jp 3))) = 0 := by rw [pderivFrac_comm, h1_Jpp, pderivFrac_zero]
      rw [pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_two_4',
        pderivFrac_mul, pderivFrac_three_4', pderivFrac_sq_4', pderivFrac_mul, pderivFrac_two_4', pderivFrac_sq_4',
        hJp_free 1 3 (by decide), h1_Jpp, h1_Jppp]; ring
    have h1_W3 : pderivFrac 1 (pderivFrac 3 W) = pderivFrac 3 (slope4 1 a b) * pderivFrac 3 W +
        slope4 1 a b * pderivFrac 3 (pderivFrac 3 W) := by rw [pderivFrac_comm, hW1, pderivFrac_mul]
    rw [pderivFrac_div 1 (-SJ), pderivFrac_div 3 (-SJ), pderivFrac_neg 1 SJ, pderivFrac_neg 3 SJ,
      h1_SJ, pderivFrac_sq_4' 1 (pderivFrac 3 W), pderivFrac_sq_4' 3 (pderivFrac 3 W), h1_W3] at hSWF_V1
    have hqSJ : 2 * SJ * pderivFrac 3 (slope4 1 a b) + slope4 1 a b * pderivFrac 3 SJ = 0 := by
      have hW4_ne : (pderivFrac 3 W ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hW3_ne)
      have hmul := congrArg (· * (pderivFrac 3 W ^ 2) ^ 2) hSWF_V1
      have hlhs : (-0 * pderivFrac 3 W ^ 2 - -SJ * (2 * pderivFrac 3 W *
          (pderivFrac 3 (slope4 1 a b) * pderivFrac 3 W + slope4 1 a b * pderivFrac 3 (pderivFrac 3 W)))) /
          (pderivFrac 3 W ^ 2) ^ 2 * (pderivFrac 3 W ^ 2) ^ 2 =
          (-0 * pderivFrac 3 W ^ 2 - -SJ * (2 * pderivFrac 3 W *
          (pderivFrac 3 (slope4 1 a b) * pderivFrac 3 W + slope4 1 a b * pderivFrac 3 (pderivFrac 3 W)))) :=
        div_mul_cancel₀ _ hW4_ne
      have hrhs : slope4 1 a b * ((-pderivFrac 3 SJ * pderivFrac 3 W ^ 2 -
          -SJ * (2 * pderivFrac 3 W * pderivFrac 3 (pderivFrac 3 W))) / (pderivFrac 3 W ^ 2) ^ 2) *
          (pderivFrac 3 W ^ 2) ^ 2 =
          slope4 1 a b * (-pderivFrac 3 SJ * pderivFrac 3 W ^ 2 -
          -SJ * (2 * pderivFrac 3 W * pderivFrac 3 (pderivFrac 3 W))) := by
        rw [mul_assoc, div_mul_cancel₀ _ hW4_ne]
      rw [hlhs, hrhs] at hmul
      have hfac : pderivFrac 3 W ^ 2 * (2 * SJ * pderivFrac 3 (slope4 1 a b) + slope4 1 a b * pderivFrac 3 SJ) = 0 := by
        linear_combination hmul
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hW3_ne)
    have hq3 : pderivFrac 3 (slope4 1 a b) =
        -(cr * Jp 3 ^ 2 - (J 2 + cr * J 3 + dr) * Jpp3) * Jp 1 / ((J 0 + cr * J 1 + dr) * Jp 3 ^ 2) := by
      rw [hq_eq, map_neg, map_one, pderivFrac_mul, pderivFrac_mul, pderivFrac_neg, pderivFrac_one,
        pderivFrac_div, pderivFrac_add, pderivFrac_add, pderivFrac_add, pderivFrac_add, pderivFrac_mul,
        pderivFrac_mul, hpd_cr, hpd_dr, hJ_pd 3, hJ_pd_ne 3 0 (by decide), hJ_pd_ne 3 1 (by decide),
        hJ_pd_ne 3 2 (by decide), pderivFrac_div, hJp_free 3 1 (by decide)]
      field_simp [hlin01_ne, hJp_ne 3]; ring
    rw [hq3, hq_eq, map_neg, map_one] at hqSJ
    have hrel_u2 : (J 2 + cr * J 3 + dr) * (pderivFrac 3 SJ * Jp 3 - 2 * SJ * Jpp3) + 2 * cr * SJ * Jp 3 ^ 2 = 0 := by
      have hden_ne : (J 0 + cr * J 1 + dr) * Jp 3 ^ 2 ≠ 0 := mul_ne_zero hlin01_ne (pow_ne_zero 2 (hJp_ne 3))
      have hmul := congrArg (· * ((J 0 + cr * J 1 + dr) * Jp 3 ^ 2)) hqSJ
      have hterm1 : 2 * SJ * (-(cr * Jp 3 ^ 2 - (J 2 + cr * J 3 + dr) * Jpp3) * Jp 1 / ((J 0 + cr * J 1 + dr) * Jp 3 ^ 2)) *
          ((J 0 + cr * J 1 + dr) * Jp 3 ^ 2) =
          2 * SJ * (-(cr * Jp 3 ^ 2 - (J 2 + cr * J 3 + dr) * Jpp3) * Jp 1) := by
        rw [mul_assoc, div_mul_cancel₀ _ hden_ne]
      have hterm2 : -1 * ((J 2 + cr * J 3 + dr) / (J 0 + cr * J 1 + dr)) * (Jp 1 / Jp 3) * pderivFrac 3 SJ *
          ((J 0 + cr * J 1 + dr) * Jp 3 ^ 2) =
          -(J 2 + cr * J 3 + dr) * Jp 1 * Jp 3 * pderivFrac 3 SJ := by
        calc _ = -1 * ((J 2 + cr * J 3 + dr) / (J 0 + cr * J 1 + dr) * (J 0 + cr * J 1 + dr)) *
            (Jp 1 / Jp 3 * Jp 3) * Jp 3 * pderivFrac 3 SJ := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hlin01_ne, div_mul_cancel₀ _ (hJp_ne 3)]; ring
      rw [add_mul, zero_mul, hterm1, hterm2] at hmul
      have hfac : Jp 1 * ((J 2 + cr * J 3 + dr) * (pderivFrac 3 SJ * Jp 3 - 2 * SJ * Jpp3) + 2 * cr * SJ * Jp 3 ^ 2) = 0 := by
        linear_combination -hmul
      exact (mul_eq_zero.mp hfac).resolve_left (hJp_ne 1)
    have h2_SJ : pderivFrac 2 SJ = 0 := by
      dsimp only [SJ, Jpp3, Jppp3]
      have h2_Jpp : pderivFrac 2 (pderivFrac 3 (Jp 3)) = 0 := by rw [pderivFrac_comm, hJp_free 2 3 (by decide), pderivFrac_zero]
      have h2_Jppp : pderivFrac 2 (pderivFrac 3 (pderivFrac 3 (Jp 3))) = 0 := by rw [pderivFrac_comm, h2_Jpp, pderivFrac_zero]
      rw [pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_mul, pderivFrac_two_4',
        pderivFrac_mul, pderivFrac_three_4', pderivFrac_sq_4', pderivFrac_mul, pderivFrac_two_4', pderivFrac_sq_4',
        hJp_free 2 3 (by decide), h2_Jpp, h2_Jppp]; ring
    have h2_rel := congrArg (pderivFrac 2) hrel_u2
    have h2_3SJ : pderivFrac 2 (pderivFrac 3 SJ) = 0 := by rw [pderivFrac_comm, h2_SJ, pderivFrac_zero]
    have h2_Jpp : pderivFrac 2 Jpp3 = 0 := by dsimp only [Jpp3]; rw [pderivFrac_comm, hJp_free 2 3 (by decide), pderivFrac_zero]
    rw [pderivFrac_zero, pderivFrac_add, pderivFrac_mul, pderivFrac_add, pderivFrac_add, pderivFrac_mul,
      hpd_cr, hpd_dr, hJ_pd 2, hJ_pd_ne 2 3 (by decide), pderivFrac_sub, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_mul, pderivFrac_two_4', h2_3SJ, hJp_free 2 3 (by decide), h2_SJ, h2_Jpp,
      pderivFrac_mul, pderivFrac_mul, pderivFrac_mul, pderivFrac_two_4', pderivFrac_sq_4', hpd_cr, h2_SJ,
      hJp_free 2 3 (by decide)] at h2_rel
    simp only [zero_mul, mul_zero, add_zero, zero_add, sub_self] at h2_rel
    have hbr_zero : pderivFrac 3 SJ * Jp 3 - 2 * SJ * Jpp3 = 0 := (mul_eq_zero.mp h2_rel).resolve_left (hJp_ne 2)
    rw [hbr_zero, mul_zero, zero_add] at hrel_u2
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hrel_u2).resolve_right (pow_ne_zero 2 (hJp_ne 3)))).resolve_left
      (mul_ne_zero two_ne_zero hcr_ne))
  -- Step 3: From `SJ = 0`, `J(t) = (αJ * X t + βJ) / (γJ * X t + δJ)` is Möbius!
  have hJ_mob : ∃ αJ βJ γJ δJ : K, αJ * δJ - βJ * γJ ≠ 0 ∧
      ∀ t : Fin 4, J t = (algebraMap K _ αJ * toRat (X t) + algebraMap K _ βJ) /
        (algebraMap K _ γJ * toRat (X t) + algebraMap K _ δJ) := by
    have hJ3_mob : ∃ αJ βJ γJ δJ : K, αJ * δJ - βJ * γJ ≠ 0 ∧
        J 3 = (algebraMap K _ αJ * toRat (X 3) + algebraMap K _ βJ) /
          (algebraMap K _ γJ * toRat (X 3) + algebraMap K _ δJ) := by
      by_cases hJpp : Jpp3 = 0
      · obtain ⟨αJ, hαJ⟩ := exists_const_of_pderivFrac_eq_zero (f := Jp 3) (fun t ↦ by
          by_cases ht3 : t = 3
          · subst ht3; exact hJpp
          · exact hJp_free t 3 ht3)
        obtain ⟨βJ, hβJ⟩ := exists_const_of_pderivFrac_eq_zero (f := J 3 - algebraMap K _ αJ * toRat (X 3)) (fun t ↦ by
          rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_toRat, pderiv_X]
          by_cases ht3 : t = 3
          · subst ht3; rw [hJ_pd 3, Pi.single_eq_same, toRat_one, hαJ]; ring
          · rw [hJ_pd_ne t 3 ht3, Pi.single_eq_of_ne (Ne.symm ht3), toRat_zero]; ring)
        have hα0 : αJ ≠ 0 := fun h0 ↦ hJp_ne 3 (by rw [hαJ, h0, map_zero])
        refine ⟨αJ, βJ, 0, 1, by simpa using hα0, ?_⟩
        rw [map_zero, map_one, zero_mul, zero_add, div_one]; linear_combination hβJ
      · let LJ : RatF (Fin 4) K := Jpp3 / Jp 3
        have hLJ_ne : LJ ≠ 0 := div_ne_zero hJpp (hJp_ne 3)
        have hLJ_inv_pd : ∀ t : Fin 4, pderivFrac t (1 / LJ + toRat (X 3) / 2) = 0 := fun t ↦ by
          by_cases ht3 : t = 3
          · subst ht3
            have hnum : 2 * Jp 3 * Jppp3 - 3 * Jpp3 ^ 2 = 0 :=
              (div_eq_zero_iff.mp hSJ_zero).resolve_right (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hJp_ne 3)))
            dsimp only [LJ]
            rw [pderivFrac_add, pderivFrac_div 3 1, pderivFrac_one, pderivFrac_div 3 Jpp3, pderivFrac_div 3 (toRat (X 3)) 2,
              pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, pderivFrac_two_4']
            field_simp [hJpp, hJp_ne 3]
            dsimp only [Jppp3, Jpp3] at hnum ⊢; linear_combination -2 * hnum
          · dsimp only [LJ, Jpp3]
            have ht_Jpp : pderivFrac t (pderivFrac 3 (Jp 3)) = 0 := by rw [pderivFrac_comm, hJp_free t 3 ht3, pderivFrac_zero]
            rw [pderivFrac_add, pderivFrac_div t 1, pderivFrac_one, pderivFrac_div t _ (Jp 3), pderivFrac_div t (toRat (X 3)) 2, pderivFrac_two_4',
              pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (Ne.symm ht3), toRat_zero, hJp_free t 3 ht3, ht_Jpp]; ring
        obtain ⟨t0, ht0⟩ := exists_const_of_pderivFrac_eq_zero hLJ_inv_pd
        let lin3 : RatF (Fin 4) K := toRat (X 3) - algebraMap K _ (2 * t0)
        have hlin3_ne : lin3 ≠ 0 := fun h0 ↦ by
          have h := congrArg (pderivFrac 3) h0
          dsimp only [lin3] at h; rw [pderivFrac_zero, pderivFrac_sub, pderivFrac_C, pderivFrac_toRat,
            pderiv_X, Pi.single_eq_same, toRat_one, sub_zero] at h
          exact one_ne_zero h
        have hLJ_eq : LJ = -2 / lin3 := by
          field_simp [hLJ_ne, hlin3_ne] at ht0 ⊢
          dsimp only [lin3]; rw [map_mul, map_ofNat]; linear_combination ht0
        obtain ⟨c1, hc1⟩ := exists_const_of_pderivFrac_eq_zero (f := lin3 ^ 2 * Jp 3) (fun t ↦ by
          by_cases ht3 : t = 3
          · subst ht3
            rw [pderivFrac_mul, pderivFrac_sq_4']
            have h3_lin3 : pderivFrac 3 lin3 = 1 := by
              dsimp only [lin3]; rw [pderivFrac_sub, pderivFrac_C, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, sub_zero]
            rw [h3_lin3]
            have hJpp_eq : Jpp3 = -2 * Jp 3 / lin3 := by
              have : Jpp3 / Jp 3 = -2 / lin3 := hLJ_eq
              field_simp [hJp_ne 3, hlin3_ne] at this ⊢; linear_combination this
            change 2 * lin3 * 1 * Jp 3 + lin3 ^ 2 * Jpp3 = 0
            rw [hJpp_eq]; field_simp [hlin3_ne]; ring
          · have ht_lin3 : pderivFrac t lin3 = 0 := by
              dsimp only [lin3]; rw [pderivFrac_sub, pderivFrac_C, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (Ne.symm ht3), toRat_zero, sub_zero]
            rw [pderivFrac_mul, pderivFrac_sq_4', ht_lin3, hJp_free t 3 ht3]; ring)
        have hc1_ne : c1 ≠ 0 := fun h0 ↦ mul_ne_zero (pow_ne_zero 2 hlin3_ne) (hJp_ne 3) (by rw [hc1, h0, map_zero])
        obtain ⟨c2, hc2⟩ := exists_const_of_pderivFrac_eq_zero (f := J 3 + algebraMap K _ c1 / lin3) (fun t ↦ by
          by_cases ht3 : t = 3
          · subst ht3
            have h3_lin3 : pderivFrac 3 lin3 = 1 := by
              dsimp only [lin3]; rw [pderivFrac_sub, pderivFrac_C, pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, sub_zero]
            rw [pderivFrac_add, hJ_pd 3, pderivFrac_div, pderivFrac_C, h3_lin3]
            have hJp_eq : Jp 3 = algebraMap K _ c1 / lin3 ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hlin3_ne) (by rw [mul_comm]; exact hc1)
            rw [hJp_eq]; field_simp [hlin3_ne]; ring
          · have ht_lin3 : pderivFrac t lin3 = 0 := by
              dsimp only [lin3]; rw [pderivFrac_sub, pderivFrac_C, pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (Ne.symm ht3), toRat_zero, sub_zero]
            rw [pderivFrac_add, hJ_pd_ne t 3 ht3, pderivFrac_div, pderivFrac_C, ht_lin3]; ring)
        refine ⟨c2, -(2 * t0 * c2 + c1), 1, -(2 * t0), by ring_nf; exact hc1_ne, ?_⟩
        have hlin_eq : algebraMap K (RatF (Fin 4) K) 1 * toRat (X 3) + algebraMap K _ (-(2 * t0)) = lin3 := by
          dsimp only [lin3]; rw [map_one, one_mul, map_neg]; ring
        rw [hlin_eq]
        field_simp [hlin3_ne] at hc2 ⊢
        dsimp only [lin3] at hc2 ⊢
        simp only [map_neg, map_add, map_mul, map_ofNat] at hc2 ⊢
        linear_combination hc2
    obtain ⟨αJ, βJ, γJ, δJ, hdetJ, hJ3⟩ := hJ3_mob
    refine ⟨αJ, βJ, γJ, δJ, hdetJ, fun t ↦ ?_⟩
    have h := congrArg (rat4Swap (Equiv.swap 3 t)) hJ3
    dsimp only [J, evalJ4'] at h ⊢
    rw [rat4Swap_evalUnivar, map_div₀, map_add, map_add, map_mul, map_mul,
      AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      rat4Swap_toRat, rename_X, Equiv.swap_apply_left] at h
    exact h
  -- Step 4: From `SWF = 0`, `Φ = (A(u_0) * W + B(u_0)) / (C(u_0) * W + D(u_0))`!
  have hSWF0 : SWF = 0 := by rw [hSWF_eq, hSJ_zero, neg_zero, zero_div]
  have hΦ_mob_u0 : ∃ A B C D : RatF (Fin 4) K,
      (∀ t : Fin 4, t ≠ 0 → pderivFrac t A = 0 ∧ pderivFrac t B = 0 ∧ pderivFrac t C = 0 ∧ pderivFrac t D = 0) ∧
      A * D - B * C ≠ 0 ∧ C * W + D ≠ 0 ∧ Φ = (A * W + B) / (C * W + D) := by
    have hfree_of_V : ∀ f : RatF (Fin 4) K,
        pderivFrac 3 f = 0 → pderivFrac 1 f = slope4 1 a b * pderivFrac 3 f →
        pderivFrac 2 f = slope4 2 a b * pderivFrac 3 f →
        ∀ t : Fin 4, t ≠ 0 → pderivFrac t f = 0 := fun f h3 h1 h2 t ht0 ↦ by
      match t with
      | 0 => exact absurd rfl ht0
      | 1 => rw [h1, h3, mul_zero]
      | 2 => rw [h2, h3, mul_zero]
      | 3 => exact h3
    by_cases hLW0 : LW = 0
    · have hFW3 : pderivFrac 3 FW = 0 := by
        have : pderivFrac 3 FW / (FW * pderivFrac 3 W) = 0 := hLW0
        exact (div_eq_zero_iff.mp this).resolve_right (mul_ne_zero hFW_ne hW3_ne)
      have hFW_f := hfree_of_V FW hFW3 hFW_V1 hFW_V2
      let B0 : RatF (Fin 4) K := Φ - FW * W
      have hB0_3 : pderivFrac 3 B0 = 0 := by
        dsimp only [B0]; rw [pderivFrac_sub, pderivFrac_mul, hFW3, zero_mul, zero_add]
        dsimp only [FW]; rw [div_mul_cancel₀ _ hW3_ne, sub_self]
      have hB0_1 : pderivFrac 1 B0 = slope4 1 a b * pderivFrac 3 B0 := by
        rw [hB0_3, mul_zero]; dsimp only [B0]; rw [pderivFrac_sub, pderivFrac_mul, hFW_V1, hW1, hΦ1, hFW3]
        dsimp only [FW]; rw [mul_zero, zero_mul, zero_add, ← mul_assoc, mul_comm _ (slope4 1 a b), mul_assoc, div_mul_cancel₀ _ hW3_ne, sub_self]
      have hB0_2 : pderivFrac 2 B0 = slope4 2 a b * pderivFrac 3 B0 := by
        rw [hB0_3, mul_zero]; dsimp only [B0]; rw [pderivFrac_sub, pderivFrac_mul, hFW_V2, hW2, hΦ2, hFW3]
        dsimp only [FW]; rw [mul_zero, zero_mul, zero_add, ← mul_assoc, mul_comm _ (slope4 2 a b), mul_assoc, div_mul_cancel₀ _ hW3_ne, sub_self]
      have hB0_f := hfree_of_V B0 hB0_3 hB0_1 hB0_2
      refine ⟨FW, B0, 0, 1, fun t ht0 ↦ ⟨hFW_f t ht0, hB0_f t ht0, pderivFrac_zero t, pderivFrac_one t⟩,
        by simpa using hFW_ne, by simp, ?_⟩
      dsimp only [B0]; simp
    · let t0 : RatF (Fin 4) K := 2 / LW + W
      have hLW3 : pderivFrac 3 LW = LW ^ 2 * pderivFrac 3 W / 2 := by
        have h1 : pderivFrac 3 LW / pderivFrac 3 W = LW ^ 2 / 2 := sub_eq_zero.mp hSWF0
        rw [(div_eq_iff hW3_ne).mp h1]; ring
      have ht0_3 : pderivFrac 3 t0 = 0 := by
        dsimp only [t0]
        rw [pderivFrac_add, pderivFrac_div 3 2 LW, pderivFrac_two_4', hLW3]
        have h1 : (0 * LW - 2 * (LW ^ 2 * pderivFrac 3 W / 2)) / LW ^ 2 = -pderivFrac 3 W := by
          rw [zero_mul, zero_sub, mul_div_cancel₀ _ two_ne_zero, neg_div,
            show LW ^ 2 * pderivFrac 3 W / LW ^ 2 = pderivFrac 3 W from by
              rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hLW0)]]
        rw [h1, neg_add_cancel]
      have ht0_1 : pderivFrac 1 t0 = slope4 1 a b * pderivFrac 3 t0 := by
        dsimp only [t0]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_div 1 2 LW, pderivFrac_div 3 2 LW, pderivFrac_two_4', pderivFrac_two_4', hLW_V1, hW1]; ring
      have ht0_2 : pderivFrac 2 t0 = slope4 2 a b * pderivFrac 3 t0 := by
        dsimp only [t0]; rw [pderivFrac_add, pderivFrac_add, pderivFrac_div 2 2 LW, pderivFrac_div 3 2 LW, pderivFrac_two_4', pderivFrac_two_4', hLW_V2, hW2]; ring
      have ht0_f := hfree_of_V t0 ht0_3 ht0_1 ht0_2
      have hWt0_ne : W - t0 ≠ 0 := by
        have : W - t0 = -2 / LW := by dsimp only [t0]; ring
        rw [this]; exact div_ne_zero (neg_ne_zero.mpr two_ne_zero) hLW0
      have hFW3 : pderivFrac 3 FW = LW * FW * pderivFrac 3 W := by
        dsimp only [LW]; rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hFW_ne hW3_ne)]
      have hLW_eq : LW * (W - t0) = -2 := by
        have h1 : W - t0 = -2 / LW := by dsimp only [t0]; ring
        rw [h1, mul_div_cancel₀ _ hLW0]
      let c1 : RatF (Fin 4) K := (W - t0) ^ 2 * FW
      have hc1_3 : pderivFrac 3 c1 = 0 := by
        dsimp only [c1]; rw [pderivFrac_mul, pderivFrac_sq_4', pderivFrac_sub, ht0_3, sub_zero, hFW3]
        linear_combination (W - t0) * FW * pderivFrac 3 W * hLW_eq
      have hc1_1 : pderivFrac 1 c1 = slope4 1 a b * pderivFrac 3 c1 := by
        rw [hc1_3, mul_zero]; dsimp only [c1]; rw [pderivFrac_mul, pderivFrac_sq_4', pderivFrac_sub, ht0_f 1 (by decide), hW1, hFW_V1, hFW3]
        linear_combination slope4 1 a b * (W - t0) * FW * pderivFrac 3 W * hLW_eq
      have hc1_2 : pderivFrac 2 c1 = slope4 2 a b * pderivFrac 3 c1 := by
        rw [hc1_3, mul_zero]; dsimp only [c1]; rw [pderivFrac_mul, pderivFrac_sq_4', pderivFrac_sub, ht0_f 2 (by decide), hW2, hFW_V2, hFW3]
        linear_combination slope4 2 a b * (W - t0) * FW * pderivFrac 3 W * hLW_eq
      have hc1_f := hfree_of_V c1 hc1_3 hc1_1 hc1_2
      have hc1_ne : c1 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hWt0_ne) hFW_ne
      let c2 : RatF (Fin 4) K := Φ + c1 / (W - t0)
      have h2_Φ : pderivFrac 3 Φ = FW * pderivFrac 3 W := (div_mul_cancel₀ _ hW3_ne).symm
      have hc1_div : c1 / (W - t0) ^ 2 = FW := by
        dsimp only [c1]; rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hWt0_ne)]
      have hc2_3 : pderivFrac 3 c2 = 0 := by
        dsimp only [c2]; rw [pderivFrac_add 3 Φ, pderivFrac_div 3 c1 (W - t0), hc1_3, pderivFrac_sub 3 W t0, ht0_3]
        rw [zero_mul, sub_zero, zero_sub, neg_div, mul_div_right_comm, hc1_div, h2_Φ, add_neg_cancel]
      have hc2_1 : pderivFrac 1 c2 = slope4 1 a b * pderivFrac 3 c2 := by
        rw [hc2_3, mul_zero]; dsimp only [c2]
        rw [pderivFrac_add 1 Φ, pderivFrac_div 1 c1 (W - t0), hc1_f 1 (by decide), pderivFrac_sub 1 W t0, ht0_f 1 (by decide), hΦ1, hW1]
        have hterm : (0 * (W - t0) - c1 * (slope4 1 a b * pderivFrac 3 W - 0)) / (W - t0) ^ 2 =
            -(slope4 1 a b * FW * pderivFrac 3 W) := by
          rw [zero_mul, sub_zero, zero_sub, neg_div, ← mul_assoc, mul_comm c1, mul_assoc, mul_div_assoc, mul_div_right_comm, hc1_div]; ring
        rw [hterm, h2_Φ]; ring
      have hc2_2 : pderivFrac 2 c2 = slope4 2 a b * pderivFrac 3 c2 := by
        rw [hc2_3, mul_zero]; dsimp only [c2]
        rw [pderivFrac_add 2 Φ, pderivFrac_div 2 c1 (W - t0), hc1_f 2 (by decide), pderivFrac_sub 2 W t0, ht0_f 2 (by decide), hΦ2, hW2]
        have hterm : (0 * (W - t0) - c1 * (slope4 2 a b * pderivFrac 3 W - 0)) / (W - t0) ^ 2 =
            -(slope4 2 a b * FW * pderivFrac 3 W) := by
          rw [zero_mul, sub_zero, zero_sub, neg_div, ← mul_assoc, mul_comm c1, mul_assoc, mul_div_assoc, mul_div_right_comm, hc1_div]; ring
        rw [hterm, h2_Φ]; ring
      have hc2_f := hfree_of_V c2 hc2_3 hc2_1 hc2_2
      refine ⟨c2, -(t0 * c2 + c1), 1, -t0, fun t ht0 ↦ ⟨hc2_f t ht0, by
        rw [pderivFrac_neg, pderivFrac_add, pderivFrac_mul, ht0_f t ht0, hc2_f t ht0, hc1_f t ht0]; ring,
        pderivFrac_one t, by rw [pderivFrac_neg, ht0_f t ht0, neg_zero]⟩,
        by ring_nf; exact hc1_ne, by simpa [sub_eq_add_neg] using hWt0_ne, ?_⟩
      rw [one_mul, ← sub_eq_add_neg W t0, eq_div_iff hWt0_ne]; dsimp only [c2]
      have hmul : (c1 / (W - t0)) * (W - t0) = c1 := div_mul_cancel₀ _ hWt0_ne
      linear_combination -hmul
  exact ⟨hN0_ne, hW3_ne, hJ_mob, hΦ_mob_u0⟩

/-! ### Step 5 (extracted for fast elaboration): degree bound in `X 0` forces constant Möbius `Φ = M(W)` -/

set_option maxHeartbeats 600000 in
theorem face12_schwarzian_mobius [CharZero K]
    {a b : MvPolynomial (Fin 4) K}
    (ha : ∀ j : Fin 4, a.degreeOf j ≤ 1) (hb : ∀ j : Fin 4, b.degreeOf j ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hrel : IsRelPrime a b)
    (hpd_all : ∀ j : Fin 4, pderivFrac j (toRat a / toRat b) ≠ 0)
    {jp jq : Polynomial K} {c d : K}
    (hc0 : c ≠ 0) (hjp0 : jp ≠ 0) (hjq0 : jq ≠ 0) (hjp_d : jp.derivative * jq - jp * jq.derivative ≠ 0)
    (hq_eq : slope4 1 a b = algebraMap K _ (-1 : K) *
      ((evalJ4' jp jq 2 + algebraMap K _ c * evalJ4' jp jq 3 + algebraMap K _ d) /
       (evalJ4' jp jq 0 + algebraMap K _ c * evalJ4' jp jq 1 + algebraMap K _ d)) *
      (evalJp4' jp jq 1 / evalJp4' jp jq 3))
    (hr_eq : slope4 2 a b = algebraMap K _ (-1 : K) *
      ((evalJ4' jp jq 1 + algebraMap K _ c * evalJ4' jp jq 3 + algebraMap K _ d) /
       (evalJ4' jp jq 0 + algebraMap K _ c * evalJ4' jp jq 2 + algebraMap K _ d)) *
      (evalJp4' jp jq 2 / evalJp4' jp jq 3)) :
    let J := evalJ4' jp jq
    let cr : RatF (Fin 4) K := algebraMap K _ c
    let dr : RatF (Fin 4) K := algebraMap K _ d
    let M0 := -(cr ^ 2) * J 0 * J 3 + cr ^ 2 * J 1 * J 2 + (1 - cr) * dr * J 0 + cr * dr * (J 1 + J 2) + dr ^ 2
    let N0 := cr ^ 2 * J 3 + cr * (J 1 + J 2) + J 0 + (cr + 1) * dr
    N0 ≠ 0 ∧ ∃ (A0 B0 C0 D0 : K), A0 * D0 - B0 * C0 ≠ 0 ∧
      algebraMap K (RatF (Fin 4) K) C0 * (M0 / N0) + algebraMap K _ D0 ≠ 0 ∧
      toRat a / toRat b =
        (algebraMap K _ A0 * (M0 / N0) + algebraMap K _ B0) /
        (algebraMap K _ C0 * (M0 / N0) + algebraMap K _ D0) := by
  classical
  have ⟨hN0_ne, hW3_ne, hJ_mob, hΦ_mob_u0⟩ :=
    face12_schwarzian_step1_to_4 ha hb ha0 hb0 hrel hpd_all hc0 hjp0 hjq0 hjp_d hq_eq hr_eq
  let J := evalJ4' jp jq
  let cr : RatF (Fin 4) K := algebraMap K _ c
  let dr : RatF (Fin 4) K := algebraMap K _ d
  let M0 : RatF (Fin 4) K := -(cr ^ 2) * J 0 * J 3 + cr ^ 2 * J 1 * J 2 + (1 - cr) * dr * J 0 + cr * dr * (J 1 + J 2) + dr ^ 2
  let N0 : RatF (Fin 4) K := cr ^ 2 * J 3 + cr * (J 1 + J 2) + J 0 + (cr + 1) * dr
  let W : RatF (Fin 4) K := M0 / N0
  have hW3_ne' : pderivFrac 3 W ≠ 0 := hW3_ne
  obtain ⟨αJ, βJ, γJ, δJ, hdetJ, hJ_eq⟩ := hJ_mob
  obtain ⟨A_u, B_u, C_u, D_u, hABCD_f, hdetABCD, hdenW, hΦ_eq⟩ := hΦ_mob_u0
  have hdenW' : C_u * W + D_u ≠ 0 := hdenW
  have hΦ_eq' : toRat a / toRat b = (A_u * W + B_u) / (C_u * W + D_u) := hΦ_eq
  -- Express `A_u, B_u, C_u, D_u` as polynomials in `X 0` over a common denominator, then divide out `gcd`!
  have hex_poly : ∀ f : RatF (Fin 4) K, (∀ t : Fin 4, t ≠ 0 → pderivFrac t f = 0) →
      ∃ p q : Polynomial K, q ≠ 0 ∧ f = evalUnivar p q (toRat (X 0 : MvPolynomial (Fin 4) K)) := fun f hf ↦ by
    by_cases hf0 : f = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hf0, evalUnivar]⟩
    · obtain ⟨p, q, _, hq0, heq⟩ := exists_univar_rat4 0 hf0 hf
      exact ⟨p, q, hq0, heq⟩
  obtain ⟨pA, qA, hqA0, hA_u⟩ := hex_poly A_u (fun t ht ↦ (hABCD_f t ht).1)
  obtain ⟨pB, qB, hqB0, hB_u⟩ := hex_poly B_u (fun t ht ↦ (hABCD_f t ht).2.1)
  obtain ⟨pC, qC, hqC0, hC_u⟩ := hex_poly C_u (fun t ht ↦ (hABCD_f t ht).2.2.1)
  obtain ⟨pD, qD, hqD0, hD_u⟩ := hex_poly D_u (fun t ht ↦ (hABCD_f t ht).2.2.2)
  let A1 : Polynomial K := pA * qB * qC * qD
  let B1 : Polynomial K := pB * qA * qC * qD
  let C1 : Polynomial K := pC * qA * qB * qD
  let D1 : Polynomial K := pD * qA * qB * qC
  let g0 : Polynomial K := EuclideanDomain.gcd (EuclideanDomain.gcd A1 B1) (EuclideanDomain.gcd C1 D1)
  have hg0_ne : g0 ≠ 0 := fun h0 ↦ by
    have hA1 : A1 = 0 := zero_dvd_iff.mp (h0 ▸ dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
    have hB1 : B1 = 0 := zero_dvd_iff.mp (h0 ▸ dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
    have hC1 : C1 = 0 := zero_dvd_iff.mp (h0 ▸ dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
    have hD1 : D1 = 0 := zero_dvd_iff.mp (h0 ▸ dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
    have hpA0 : pA = 0 := by
      rcases mul_eq_zero.mp hA1 with h1 | h4
      · rcases mul_eq_zero.mp h1 with h2 | h3
        · exact (mul_eq_zero.mp h2).resolve_right hqB0
        · exact absurd h3 hqC0
      · exact absurd h4 hqD0
    have hpB0 : pB = 0 := by
      rcases mul_eq_zero.mp hB1 with h1 | h4
      · rcases mul_eq_zero.mp h1 with h2 | h3
        · exact (mul_eq_zero.mp h2).resolve_right hqA0
        · exact absurd h3 hqC0
      · exact absurd h4 hqD0
    apply hdetABCD
    rw [hA_u, hB_u, hpA0, hpB0]; simp [evalUnivar]
  let Ap := A1 / g0; let Bp := B1 / g0; let Cp := C1 / g0; let Dp := D1 / g0
  have hAp_mul : g0 * Ap = A1 := EuclideanDomain.mul_div_cancel' hg0_ne (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
  have hBp_mul : g0 * Bp = B1 := EuclideanDomain.mul_div_cancel' hg0_ne (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  have hCp_mul : g0 * Cp = C1 := EuclideanDomain.mul_div_cancel' hg0_ne (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
  have hDp_mul : g0 * Dp = D1 := EuclideanDomain.mul_div_cancel' hg0_ne (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
  have hcop_ABCD : ∀ r : Polynomial K, r ∣ Ap → r ∣ Bp → r ∣ Cp → r ∣ Dp → IsUnit r := by
    intro r hrA hrB hrC hrD
    have hrg : g0 * r ∣ g0 := by
      refine EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd ?_ ?_) (EuclideanDomain.dvd_gcd ?_ ?_)
      · rw [← hAp_mul]; exact mul_dvd_mul_left g0 hrA
      · rw [← hBp_mul]; exact mul_dvd_mul_left g0 hrB
      · rw [← hCp_mul]; exact mul_dvd_mul_left g0 hrC
      · rw [← hDp_mul]; exact mul_dvd_mul_left g0 hrD
    obtain ⟨u, hu⟩ := hrg
    have hu1 : r * u = 1 := mul_left_cancel₀ hg0_ne (by linear_combination -hu)
    exact isUnit_iff_exists_inv.mpr ⟨u, hu1⟩
  -- Build cleared-denominator multi-affine `M_poly, N_poly : MvPolynomial (Fin 4) K` for `W = M0 / N0`!
  let linN : Fin 4 → MvPolynomial (Fin 4) K := fun t ↦ C αJ * X t + C βJ
  let linD : Fin 4 → MvPolynomial (Fin 4) K := fun t ↦ C γJ * X t + C δJ
  let M_poly : MvPolynomial (Fin 4) K :=
    -(C (c ^ 2)) * linN 0 * linD 1 * linD 2 * linN 3 +
    C (c ^ 2) * linD 0 * linN 1 * linN 2 * linD 3 +
    C ((1 - c) * d) * linN 0 * linD 1 * linD 2 * linD 3 +
    C (c * d) * linD 0 * (linN 1 * linD 2 + linD 1 * linN 2) * linD 3 +
    C (d ^ 2) * linD 0 * linD 1 * linD 2 * linD 3
  let N_poly : MvPolynomial (Fin 4) K :=
    C (c ^ 2) * linD 0 * linD 1 * linD 2 * linN 3 +
    C c * linD 0 * (linN 1 * linD 2 + linD 1 * linN 2) * linD 3 +
    linN 0 * linD 1 * linD 2 * linD 3 +
    C ((c + 1) * d) * linD 0 * linD 1 * linD 2 * linD 3
  have hlinD_ne : ∀ t : Fin 4, toRat (linD t) ≠ 0 := fun t h0 ↦ by
    have h1 := congrArg (pderivFrac t) h0
    dsimp only [linD] at h1
    rw [pderivFrac_zero, pderivFrac_toRat, map_add, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same] at h1
    have hγ0 : γJ = 0 := by
      have : toRat (C γJ : MvPolynomial (Fin 4) K) = 0 := by simpa using h1
      exact (algebraMap K (RatF (Fin 4) K)).injective (this.trans (map_zero _).symm)
    have hδ0 : δJ = 0 := by
      dsimp only [linD] at h0; rw [hγ0, map_zero, zero_mul, zero_add] at h0
      exact (algebraMap K (RatF (Fin 4) K)).injective (h0.trans (map_zero _).symm)
    exact hdetJ (by rw [hγ0, hδ0]; ring)
  have hW_poly : W = toRat M_poly / toRat N_poly := by
    have htoC : ∀ k : K, toRat (C k : MvPolynomial (Fin 4) K) = algebraMap K (RatF (Fin 4) K) k := fun _ ↦ rfl
    have hJ_eq' : ∀ t : Fin 4, J t = toRat (linN t) / toRat (linD t) := fun t ↦ by
      dsimp only [J]; rw [hJ_eq t]; dsimp only [linN, linD]; simp only [toRat_add, toRat_mul, htoC]
    have hM_rat : toRat M_poly = toRat (linD 0) * toRat (linD 1) * toRat (linD 2) * toRat (linD 3) * M0 := by
      dsimp only [M_poly, M0, cr, dr]
      simp only [toRat_add, toRat_mul, map_neg, htoC, map_pow, map_sub, map_one, map_mul, hJ_eq']
      field_simp [hlinD_ne 0, hlinD_ne 1, hlinD_ne 2, hlinD_ne 3]
    have hN_rat : toRat N_poly = toRat (linD 0) * toRat (linD 1) * toRat (linD 2) * toRat (linD 3) * N0 := by
      dsimp only [N_poly, N0, cr, dr]
      simp only [toRat_add, toRat_mul, htoC, map_pow, map_add, map_one, map_mul, hJ_eq']
      field_simp [hlinD_ne 0, hlinD_ne 1, hlinD_ne 2, hlinD_ne 3]
    dsimp only [W]
    rw [hM_rat, hN_rat]
    have hprod := mul_ne_zero (mul_ne_zero (mul_ne_zero (hlinD_ne 0) (hlinD_ne 1)) (hlinD_ne 2)) (hlinD_ne 3)
    exact (mul_div_mul_left M0 N0 hprod).symm
  -- Cross-multiplied polynomial identity `a * (Cp(X0)*M + Dp(X0)*N) = b * (Ap(X0)*M + Bp(X0)*N)`!
  let ev0 : Polynomial K →ₐ[K] MvPolynomial (Fin 4) K := Polynomial.aeval (X 0 : MvPolynomial (Fin 4) K)
  have hae_toRat : ∀ p0 : Polynomial K,
      Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 4) K)) p0 = toRat (ev0 p0) := fun p0 ↦ by
    induction p0 using Polynomial.induction_on' with
    | add x y hx hy => rw [map_add, map_add, hx, hy, toRat_add]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, toRat_mul]
      have hpow : toRat ((X 0 : MvPolynomial (Fin 4) K) ^ n) = toRat (X 0) ^ n :=
        map_pow (algebraMap (MvPolynomial (Fin 4) K) (RatF (Fin 4) K)) (X 0) n
      rw [hpow]; rfl
  have hq_ne_ev0 : ∀ p0 : Polynomial K, p0 ≠ 0 → toRat (ev0 p0) ≠ 0 := fun p0 hp0 h0 ↦ by
    have hae : Polynomial.aeval (toRat (X 0 : MvPolynomial (Fin 4) K)) p0 = 0 := by rw [hae_toRat, h0]
    exact poly_aeval_ne_zero_of_pderivFrac (u := 0)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero) hp0 hae
  have hcross : a * (ev0 Cp * M_poly + ev0 Dp * N_poly) = b * (ev0 Ap * M_poly + ev0 Bp * N_poly) := by
    have hNpoly_ne : toRat N_poly ≠ 0 := by
      have : toRat M_poly / toRat N_poly = W := hW_poly.symm
      intro h0; rw [h0, div_zero] at this
      exact hW3_ne' (by rw [← this, pderivFrac_zero])
    have hrat_eq : toRat a / toRat b =
        (toRat (ev0 Ap) * toRat M_poly + toRat (ev0 Bp) * toRat N_poly) /
        (toRat (ev0 Cp) * toRat M_poly + toRat (ev0 Dp) * toRat N_poly) := by
      rw [hΦ_eq', hA_u, hB_u, hC_u, hD_u, hW_poly]
      unfold evalUnivar
      rw [hae_toRat pA, hae_toRat qA, hae_toRat pB, hae_toRat qB,
        hae_toRat pC, hae_toRat qC, hae_toRat pD, hae_toRat qD]
      have hAp_r : toRat (ev0 g0) * toRat (ev0 Ap) = toRat (ev0 pA) * toRat (ev0 qB) * toRat (ev0 qC) * toRat (ev0 qD) := by
        rw [← toRat_mul, ← map_mul, hAp_mul]; dsimp only [A1]; simp [map_mul]
      have hBp_r : toRat (ev0 g0) * toRat (ev0 Bp) = toRat (ev0 pB) * toRat (ev0 qA) * toRat (ev0 qC) * toRat (ev0 qD) := by
        rw [← toRat_mul, ← map_mul, hBp_mul]; dsimp only [B1]; simp [map_mul]
      have hCp_r : toRat (ev0 g0) * toRat (ev0 Cp) = toRat (ev0 pC) * toRat (ev0 qA) * toRat (ev0 qB) * toRat (ev0 qD) := by
        rw [← toRat_mul, ← map_mul, hCp_mul]; dsimp only [C1]; simp [map_mul]
      have hDp_r : toRat (ev0 g0) * toRat (ev0 Dp) = toRat (ev0 pD) * toRat (ev0 qA) * toRat (ev0 qB) * toRat (ev0 qC) := by
        rw [← toRat_mul, ← map_mul, hDp_mul]; dsimp only [D1]; simp [map_mul]
      have hden_ne' : toRat (ev0 Cp) * toRat M_poly + toRat (ev0 Dp) * toRat N_poly ≠ 0 := fun h0 ↦ hdenW' (by
        rw [hC_u, hD_u, hW_poly]; unfold evalUnivar
        rw [hae_toRat pC, hae_toRat qC, hae_toRat pD, hae_toRat qD]
        have hqC' := hq_ne_ev0 qC hqC0; have hqD' := hq_ne_ev0 qD hqD0
        have hqA' := hq_ne_ev0 qA hqA0; have hqB' := hq_ne_ev0 qB hqB0
        field_simp [hqC', hqD', hNpoly_ne]
        refine mul_left_cancel₀ (mul_ne_zero hqA' hqB') ?_
        linear_combination toRat M_poly * (-hCp_r) + toRat N_poly * (-hDp_r) + toRat (ev0 g0) * h0)
      have hden_orig : toRat (ev0 pC) / toRat (ev0 qC) * (toRat M_poly / toRat N_poly) +
          toRat (ev0 pD) / toRat (ev0 qD) ≠ 0 := by
        have := hdenW'; rw [hC_u, hD_u, hW_poly] at this; unfold evalUnivar at this
        rwa [hae_toRat pC, hae_toRat qC, hae_toRat pD, hae_toRat qD] at this
      have hqA' := hq_ne_ev0 qA hqA0; have hqB' := hq_ne_ev0 qB hqB0; have hqC' := hq_ne_ev0 qC hqC0; have hqD' := hq_ne_ev0 qD hqD0
      rw [div_eq_div_iff hden_orig hden_ne']
      field_simp [hqA', hqB', hqC', hqD', hNpoly_ne]
      linear_combination
        (toRat (ev0 Cp) * toRat M_poly + toRat (ev0 Dp) * toRat N_poly) * (toRat M_poly * (-hAp_r) + toRat N_poly * (-hBp_r)) -
        (toRat (ev0 Ap) * toRat M_poly + toRat (ev0 Bp) * toRat N_poly) * (toRat M_poly * (-hCp_r) + toRat N_poly * (-hDp_r))
    have hden_ne'' : toRat (ev0 Cp * M_poly + ev0 Dp * N_poly) ≠ 0 := fun h0 ↦ by
      rw [toRat_add, toRat_mul, toRat_mul] at h0
      rw [h0, div_zero] at hrat_eq
      exact hpd_all 3 (by rw [hrat_eq, pderivFrac_zero])
    have hnum_eq : toRat (ev0 Ap * M_poly + ev0 Bp * N_poly) =
        toRat (ev0 Ap) * toRat M_poly + toRat (ev0 Bp) * toRat N_poly := by
      rw [toRat_add, toRat_mul, toRat_mul]
    have hden_eq : toRat (ev0 Cp * M_poly + ev0 Dp * N_poly) =
        toRat (ev0 Cp) * toRat M_poly + toRat (ev0 Dp) * toRat N_poly := by
      rw [toRat_add, toRat_mul, toRat_mul]
    rw [← hnum_eq, ← hden_eq] at hrat_eq
    have hcross_rat : toRat a * toRat (ev0 Cp * M_poly + ev0 Dp * N_poly) =
        toRat (ev0 Ap * M_poly + ev0 Bp * N_poly) * toRat b :=
      (div_eq_div_iff (toRat_ne_zero_iff.mpr hb0) hden_ne'').mp hrat_eq
    rw [← toRat_mul, ← toRat_mul] at hcross_rat
    exact toRat_injective (by rw [mul_comm b]; exact hcross_rat)
  -- Since `IsRelPrime a b`, `ev0 Ap * M_poly + ev0 Bp * N_poly = q * a` and `ev0 Cp * M_poly + ev0 Dp * N_poly = q * b`!
  obtain ⟨q, hq_a0⟩ : a ∣ ev0 Ap * M_poly + ev0 Bp * N_poly :=
    hrel.dvd_of_dvd_mul_left ⟨ev0 Cp * M_poly + ev0 Dp * N_poly, hcross.symm⟩
  have hq_a : ev0 Ap * M_poly + ev0 Bp * N_poly = q * a := by rw [hq_a0, mul_comm]
  have hq_b' : ev0 Cp * M_poly + ev0 Dp * N_poly = q * b := by
    have h1 : a * (ev0 Cp * M_poly + ev0 Dp * N_poly) = a * (q * b) := by
      rw [hcross, hq_a]; ring
    exact mul_left_cancel₀ ha0 h1
  -- Show `q` has `degreeOf j = 0` for `j = 1, 2, 3`, so `q = ev0 qp`, and deduce `Ap, Bp, Cp, Dp` have `natDegree = 0`!
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hq_b'
    have : ev0 Cp * M_poly + ev0 Dp * N_poly = 0 := hq_b'
    have hzero : C_u * W + D_u = 0 := by
      have hNpoly_ne : toRat N_poly ≠ 0 := fun h0' ↦ hW3_ne' (by rw [hW_poly, h0', div_zero, pderivFrac_zero])
      rw [hC_u, hD_u, hW_poly]; unfold evalUnivar
      rw [hae_toRat pC, hae_toRat qC, hae_toRat pD, hae_toRat qD]
      have hCp_r : toRat (ev0 g0) * toRat (ev0 Cp) = toRat (ev0 pC) * toRat (ev0 qA) * toRat (ev0 qB) * toRat (ev0 qD) := by
        rw [← toRat_mul, ← map_mul, hCp_mul]; dsimp only [C1]; simp [map_mul]
      have hDp_r : toRat (ev0 g0) * toRat (ev0 Dp) = toRat (ev0 pD) * toRat (ev0 qA) * toRat (ev0 qB) * toRat (ev0 qC) := by
        rw [← toRat_mul, ← map_mul, hDp_mul]; dsimp only [D1]; simp [map_mul]
      have hthis : toRat (ev0 Cp) * toRat M_poly + toRat (ev0 Dp) * toRat N_poly = 0 := by
        rw [← toRat_mul, ← toRat_mul, ← toRat_add, this, toRat_zero]
      field_simp [hq_ne_ev0 qC hqC0, hq_ne_ev0 qD hqD0, hNpoly_ne]
      refine mul_left_cancel₀ (mul_ne_zero (hq_ne_ev0 qA hqA0) (hq_ne_ev0 qB hqB0)) ?_
      linear_combination -toRat M_poly * hCp_r - toRat N_poly * hDp_r + toRat (ev0 g0) * hthis
    exact hdenW' hzero
  -- Check `M_poly` and `N_poly` have `degreeOf j ≤ 1` for `j = 1, 2, 3`:
  have hlin_deg : ∀ (t j : Fin 4), (linN t).degreeOf j ≤ (if t = j then 1 else 0) ∧
      (linD t).degreeOf j ≤ (if t = j then 1 else 0) := fun t j ↦ by
    constructor <;> {
      dsimp only [linN, linD]
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by simp))
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      by_cases htj : t = j
      · subst htj; simp
      · simp [htj, Ne.symm htj, degreeOf_X] }
  have hMN_deg : ∀ j : Fin 4, j ≠ 0 → M_poly.degreeOf j ≤ 1 ∧ N_poly.degreeOf j ≤ 1 := fun j hj0 ↦ by
    have hterm5 : ∀ (s0 p0 p1 p2 p3 : MvPolynomial (Fin 4) K),
        s0.degreeOf j = 0 → p0.degreeOf j + p1.degreeOf j + p2.degreeOf j + p3.degreeOf j ≤ 1 →
        (s0 * p0 * p1 * p2 * p3).degreeOf j ≤ 1 := fun s0 p0 p1 p2 p3 hs hsum ↦ by
      have h1 := degreeOf_mul_le j (s0 * p0 * p1 * p2) p3
      have h2 := degreeOf_mul_le j (s0 * p0 * p1) p2
      have h3 := degreeOf_mul_le j (s0 * p0) p1
      have h4 := degreeOf_mul_le j s0 p0
      omega
    have hdN := fun t ↦ (hlin_deg t j).1
    have hdD := fun t ↦ (hlin_deg t j).2
    have hsum_le : ∀ (b0 b1 b2 b3 : Bool),
        (if b0 then linN 0 else linD 0).degreeOf j + (if b1 then linN 1 else linD 1).degreeOf j +
        (if b2 then linN 2 else linD 2).degreeOf j + (if b3 then linN 3 else linD 3).degreeOf j ≤ 1 := by
      intro b0 b1 b2 b3
      have h0 : (if b0 then linN 0 else linD 0).degreeOf j ≤ if (0 : Fin 4) = j then 1 else 0 := by cases b0 <;> simp [hdN, hdD]
      have h1 : (if b1 then linN 1 else linD 1).degreeOf j ≤ if (1 : Fin 4) = j then 1 else 0 := by cases b1 <;> simp [hdN, hdD]
      have h2 : (if b2 then linN 2 else linD 2).degreeOf j ≤ if (2 : Fin 4) = j then 1 else 0 := by cases b2 <;> simp [hdN, hdD]
      have h3 : (if b3 then linN 3 else linD 3).degreeOf j ≤ if (3 : Fin 4) = j then 1 else 0 := by cases b3 <;> simp [hdN, hdD]
      match j with
      | 0 => exact absurd rfl hj0
      | 1 => simp at h0 h1 h2 h3; omega
      | 2 => simp at h0 h1 h2 h3; omega
      | 3 => simp at h0 h1 h2 h3; omega
    have hsum12 : (linN 1 * linD 2 + linD 1 * linN 2).degreeOf j + (linD 0).degreeOf j + (linD 3).degreeOf j ≤ 1 := by
      have ha1 := degreeOf_add_le j (linN 1 * linD 2) (linD 1 * linN 2)
      have hm1 := degreeOf_mul_le j (linN 1) (linD 2)
      have hm2 := degreeOf_mul_le j (linD 1) (linN 2)
      have hN1 := hdN 1; have hD2 := hdD 2; have hD1 := hdD 1; have hN2 := hdN 2; have hD0 := hdD 0; have hD3 := hdD 3
      match j with
      | 0 => exact absurd rfl hj0
      | 1 => simp at hN1 hD2 hD1 hN2 hD0 hD3; omega
      | 2 => simp at hN1 hD2 hD1 hN2 hD0 hD3; omega
      | 3 => simp at hN1 hD2 hD1 hN2 hD0 hD3; omega
    have hterm_mid : ∀ (k0 : K), (C k0 * linD 0 * (linN 1 * linD 2 + linD 1 * linN 2) * linD 3).degreeOf j ≤ 1 := fun k0 ↦ by
      have h1 := degreeOf_mul_le j (C k0 * linD 0 * (linN 1 * linD 2 + linD 1 * linN 2)) (linD 3)
      have h2 := degreeOf_mul_le j (C k0 * linD 0) (linN 1 * linD 2 + linD 1 * linN 2)
      have h3 := degreeOf_mul_le j (C k0) (linD 0)
      rw [degreeOf_C] at h3; omega
    constructor
    · dsimp only [M_poly]
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (hterm5 _ _ _ _ _ (degreeOf_C _ _) (hsum_le false false false false)))
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (hterm_mid _))
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (hterm5 _ _ _ _ _ (degreeOf_C _ _) (hsum_le true false false false)))
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (hterm5 _ _ _ _ _ (degreeOf_C _ _) (hsum_le false true true false)))
      exact hterm5 _ _ _ _ _ (by rw [degreeOf_neg, degreeOf_C]) (hsum_le true false false true)
    · dsimp only [N_poly]
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (hterm5 _ _ _ _ _ (degreeOf_C _ _) (hsum_le false false false false)))
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)
      · refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (hterm_mid _))
        exact hterm5 _ _ _ _ _ (degreeOf_C _ _) (hsum_le false false false true)
      · have h1 := degreeOf_mul_le j (linN 0 * linD 1 * linD 2) (linD 3)
        have h2 := degreeOf_mul_le j (linN 0 * linD 1) (linD 2)
        have h3 := degreeOf_mul_le j (linN 0) (linD 1)
        have := hsum_le true false false false; simp at this; omega
  have hev0_deg : ∀ (p0 : Polynomial K) (j : Fin 4), j ≠ 0 → (ev0 p0).degreeOf j = 0 := fun p0 j hj0 ↦ by
    induction p0 using Polynomial.induction_on' with
    | add x y hx hy =>
      have := degreeOf_add_le j (ev0 x) (ev0 y)
      rw [map_add]; omega
    | monomial n a =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      have h1 := degreeOf_mul_le j (C a : MvPolynomial (Fin 4) K) (X 0 ^ n)
      have h2 := degreeOf_pow_le j (X 0 : MvPolynomial (Fin 4) K) n
      rw [degreeOf_C, zero_add] at h1
      rw [degreeOf_X, if_neg hj0, mul_zero] at h2
      omega
  have hq_deg : ∀ j : Fin 4, j ≠ 0 → q.degreeOf j = 0 := fun j hj0 ↦ by
    have hdeg_a_or_b : a.degreeOf j = 1 ∨ b.degreeOf j = 1 := by
      by_contra h
      push_neg at h
      have ha_z : a.degreeOf j = 0 := by have := ha j; omega
      have hb_z : b.degreeOf j = 0 := by have := hb j; omega
      apply hpd_all j
      rw [pderivFrac_div_toRat j a b hb0,
        pderiv_eq_zero_of_degreeOf_zero_4 ha_z,
        pderiv_eq_zero_of_degreeOf_zero_4 hb_z, toRat_zero]; ring
    have hLHS_a : (ev0 Ap * M_poly + ev0 Bp * N_poly).degreeOf j ≤ 1 := by
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)
      · exact le_trans (degreeOf_mul_le _ _ _) (by rw [hev0_deg Ap j hj0, zero_add]; exact (hMN_deg j hj0).1)
      · exact le_trans (degreeOf_mul_le _ _ _) (by rw [hev0_deg Bp j hj0, zero_add]; exact (hMN_deg j hj0).2)
    have hLHS_b : (ev0 Cp * M_poly + ev0 Dp * N_poly).degreeOf j ≤ 1 := by
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)
      · exact le_trans (degreeOf_mul_le _ _ _) (by rw [hev0_deg Cp j hj0, zero_add]; exact (hMN_deg j hj0).1)
      · exact le_trans (degreeOf_mul_le _ _ _) (by rw [hev0_deg Dp j hj0, zero_add]; exact (hMN_deg j hj0).2)
    rcases hdeg_a_or_b with ha1 | hb1
    · rw [hq_a, degreeOf_mul_eq hq_ne ha0] at hLHS_a; omega
    · rw [hq_b', degreeOf_mul_eq hq_ne hb0] at hLHS_b; omega
  -- Extract `qp : Polynomial K` with `q = ev0 qp`!
  have hq_vars : q.vars ⊆ {0} := fun j hj ↦ by
    by_contra hj0; simp at hj0
    obtain ⟨m, hms, hmj⟩ := (mem_vars_iff_mem_support j).mp hj
    have hle := MvPolynomial.le_degreeOf_of_mem_support j hms
    have hpos : 1 ≤ m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmj)
    have := hq_deg j hj0; omega
  let qp : Polynomial K := aeval (fun j : Fin 4 ↦ if j = 0 then Polynomial.X else 0) q
  have hq_eq_ev0 : q = ev0 qp := by
    have hsub : q ∈ supported K (↑({0} : Finset (Fin 4)) : Set (Fin 4)) := mem_supported.mpr (by exact_mod_cast hq_vars)
    rw [supported_eq_adjoin_X] at hsub
    refine Algebra.adjoin_induction (p := fun r _ ↦ r = ev0 (aeval (fun j : Fin 4 ↦ if j = 0 then Polynomial.X else 0) r)) ?_ ?_ ?_ ?_ hsub
    · rintro _ ⟨u, hu, rfl⟩
      have hu0 : u = 0 := by simpa using hu
      subst hu0; simp [ev0]
    · intro r; simp [ev0, MvPolynomial.algebraMap_eq]
    · intro x y _ _ hx hy; rw [map_add, map_add, ← hx, ← hy]
    · intro x y _ _ hx hy; rw [map_mul, map_mul, ← hx, ← hy]
  -- Change variables `(X 1, X 2, X 3)` to read off the 3 basis components of `ev0 U * M_poly + ev0 V * N_poly`!
  -- Specifically, apply the `K[X 0]`-algebra map `Ψ : MvPolynomial (Fin 4) K → Polynomial K`
  -- sending `X 0 ↦ Polynomial.X`, `X 1, X 2, X 3 ↦ (s1, s2, s3)`!
  -- Even cleaner: map `X 0 ↦ Polynomial.X`, `X j ↦ Polynomial.C (u_j)` for `j = 1, 2, 3`,
  -- OR use the dual linear functionals `L_N(f) = δJ * coeff_1 - γJ * coeff_0`, `L_D(f) = -βJ * coeff_1 + αJ * coeff_0`!
  -- Actually, in `Polynomial (MvPolynomial (Fin 3) K)` or via `MvPolynomial (Fin 4) K → MvPolynomial (Fin 3) (Polynomial K)`:
  -- Let `ev_p : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) (Polynomial K)` send
  -- `X 0 ↦ C Polynomial.X`, `X 1 ↦ X 0`, `X 2 ↦ X 1`, `X 3 ↦ X 2`, composed with the inverse linear change
  -- `(X 0, X 1, X 2) ↦ (δJ*X0 - βJ, ...)`!
  -- Wait: EVEN SIMPLER! Just apply `MvPolynomial.aeval` into `Polynomial K` at 3 explicit points `(s1, s2, s3)`?
  -- No, `αJ*s + βJ` and `γJ*s + δJ` are ALWAYS invertible as a 2x2 matrix `[[αJ, βJ], [γJ, δJ]]`!
  -- Define `φ_ch : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) (Polynomial K)` sending:
  -- `X 0 ↦ C Polynomial.X`
  -- `X 1 ↦ C (C ((δJ * ...)))` — NO! Just map `X 1 ↦ C (C (δJ / detJ)) * X 0 - C (C (βJ / detJ))`?
  -- Wait: if we map `X (j+1) ↦ (δJ * Y_j - βJ) / (-γJ * Y_j + αJ)` that's rational;
  -- INSTEAD use **polynomial substitution** `X 1 ↦ δJ * X 0 - βJ * X 1`... no, `linN(t)` and `linD(t)` are LINEAR in `X t`:
  -- Apply `eval_lin : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) (Polynomial K)`?
  -- Even simpler: take `deriv_lin` directly using `pderiv 1`, `pderiv 2`, `pderiv 3` and evaluation at `0`!
  -- LOOK HOW SHORT THAT IS!
  -- For ANY `f : MvPolynomial (Fin 4) K` of `degreeOf j ≤ 1` (`j = 1,2,3`), write `f` in `{1, X_1} ⊗ {1, X_2} ⊗ {1, X_3}`
  -- with coefficients in `Polynomial K` (`evalAt (e1, e2, e3)`)!
  -- Define `L1(f) := aeval ![Polynomial.X, C (e1), C (e2), C (e3)] f`!
  --Wait: we just need TWO linear combinations of `(eval at 0, pderiv)` in each variable `j = 1, 2, 3`!
  let π0 : MvPolynomial (Fin 4) K →ₐ[K] Polynomial K :=
    aeval ![Polynomial.X, 0, 0, 0]
  have hπ0_ev0 : ∀ p0 : Polynomial K, π0 (ev0 p0) = p0 := fun p0 ↦ by
    induction p0 using Polynomial.induction_on' with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | monomial n a =>
      simp only [π0, ev0, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
        aeval_C, aeval_X, Matrix.cons_val_zero, Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
  let opN : Fin 4 → MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K :=
    fun j f ↦ C δJ * pderiv j f - C γJ * (f - X j * pderiv j f)
  let opD : Fin 4 → MvPolynomial (Fin 4) K → MvPolynomial (Fin 4) K :=
    fun j f ↦ -C βJ * pderiv j f + C αJ * (f - X j * pderiv j f)
  have hopN_mul : ∀ (j : Fin 4) (u f : MvPolynomial (Fin 4) K), pderiv j u = 0 →
      opN j (u * f) = u * opN j f := fun j u f hu ↦ by
    dsimp only [opN]; rw [Derivation.leibniz, hu]; simp; ring
  have hopD_mul : ∀ (j : Fin 4) (u f : MvPolynomial (Fin 4) K), pderiv j u = 0 →
      opD j (u * f) = u * opD j f := fun j u f hu ↦ by
    dsimp only [opD]; rw [Derivation.leibniz, hu]; simp; ring
  have hopN_add : ∀ j f g, opN j (f + g) = opN j f + opN j g := fun j f g ↦ by
    dsimp only [opN]; rw [map_add]; ring
  have hopD_add : ∀ j f g, opD j (f + g) = opD j f + opD j g := fun j f g ↦ by
    dsimp only [opD]; rw [map_add]; ring
  have hopN_linN : ∀ j, opN j (linN j) = C (αJ * δJ - βJ * γJ) := fun j ↦ by
    dsimp only [opN, linN]; simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same, smul_eq_mul, map_sub, map_mul]; ring
  have hopN_linD : ∀ j, opN j (linD j) = 0 := fun j ↦ by
    dsimp only [opN, linD]; simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same, smul_eq_mul]; ring
  have hopD_linN : ∀ j, opD j (linN j) = 0 := fun j ↦ by
    dsimp only [opD, linN]; simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same, smul_eq_mul]; ring
  have hopD_linD : ∀ j, opD j (linD j) = C (αJ * δJ - βJ * γJ) := fun j ↦ by
    dsimp only [opD, linD]; simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_same, smul_eq_mul, map_sub, map_mul]; ring
  have hpd_ev0 : ∀ (p0 : Polynomial K) (j : Fin 4), j ≠ 0 → pderiv j (ev0 p0) = 0 := fun p0 j hj0 ↦
    pderiv_eq_zero_of_degreeOf_zero_4 (hev0_deg p0 j hj0)
  -- Apply the 3 composite operators `F1 := π0 ∘ opD 3 ∘ opN 2 ∘ opN 1`,
  -- `F2 := π0 ∘ opN 3 ∘ opD 2 ∘ opD 1`, `F3 := π0 ∘ opD 3 ∘ opD 2 ∘ opD 1`!
  let F1 : MvPolynomial (Fin 4) K → Polynomial K := fun f ↦ π0 (opD 3 (opN 2 (opN 1 f)))
  let F2 : MvPolynomial (Fin 4) K → Polynomial K := fun f ↦ π0 (opN 3 (opD 2 (opD 1 f)))
  let F3 : MvPolynomial (Fin 4) K → Polynomial K := fun f ↦ π0 (opD 3 (opD 2 (opD 1 f)))
  let det3 : K := (αJ * δJ - βJ * γJ) ^ 3
  have hdet3_ne : det3 ≠ 0 := pow_ne_zero 3 hdetJ
  let lN0 : Polynomial K := Polynomial.C αJ * Polynomial.X + Polynomial.C βJ
  let lD0 : Polynomial K := Polynomial.C γJ * Polynomial.X + Polynomial.C δJ
  have hπ0_lin0 : π0 (linN 0) = lN0 ∧ π0 (linD 0) = lD0 := by
    constructor <;> simp [π0, linN, linD, lN0, lD0]
  have hF_ev0 : ∀ (p0 : Polynomial K) (f : MvPolynomial (Fin 4) K),
      F1 (ev0 p0 * f) = p0 * F1 f ∧ F2 (ev0 p0 * f) = p0 * F2 f ∧ F3 (ev0 p0 * f) = p0 * F3 f := fun p0 f ↦ by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [F1]; rw [hopN_mul 1 _ _ (hpd_ev0 p0 1 (by decide)), hopN_mul 2 _ _ (hpd_ev0 p0 2 (by decide)),
        hopD_mul 3 _ _ (hpd_ev0 p0 3 (by decide)), map_mul, hπ0_ev0]
    · dsimp only [F2]; rw [hopD_mul 1 _ _ (hpd_ev0 p0 1 (by decide)), hopD_mul 2 _ _ (hpd_ev0 p0 2 (by decide)),
        hopN_mul 3 _ _ (hpd_ev0 p0 3 (by decide)), map_mul, hπ0_ev0]
    · dsimp only [F3]; rw [hopD_mul 1 _ _ (hpd_ev0 p0 1 (by decide)), hopD_mul 2 _ _ (hpd_ev0 p0 2 (by decide)),
        hopD_mul 3 _ _ (hpd_ev0 p0 3 (by decide)), map_mul, hπ0_ev0]
  have hF_add : ∀ f g, F1 (f + g) = F1 f + F1 g ∧ F2 (f + g) = F2 f + F2 g ∧ F3 (f + g) = F3 f + F3 g := fun f g ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [F1, F2, F3, hopN_add, hopD_add, map_add]
  have hpd_lin_ne : ∀ (s t : Fin 4), s ≠ t → pderiv s (linN t) = 0 ∧ pderiv s (linD t) = 0 := fun s t hst ↦ by
    constructor <;> { dsimp only [linN, linD]; rw [map_add, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_eq_of_ne hst.symm]; simp }
  -- Compute `(F1, F2, F3)` on `M_poly` and `N_poly`!
  have hop_zero : ∀ j, opN j 0 = 0 ∧ opD j 0 = 0 := fun j ↦ by
    constructor <;> simp [opN, opD]
  have hF_term : ∀ (u : MvPolynomial (Fin 4) K) (b1 b2 b3 : Bool),
      pderiv 1 u = 0 → pderiv 2 u = 0 → pderiv 3 u = 0 →
      F1 (u * (if b1 then linN 1 else linD 1) * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3)) =
        (if b1 && b2 && !b3 then Polynomial.C det3 * π0 u else 0) ∧
      F2 (u * (if b1 then linN 1 else linD 1) * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3)) =
        (if !b1 && !b2 && b3 then Polynomial.C det3 * π0 u else 0) ∧
      F3 (u * (if b1 then linN 1 else linD 1) * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3)) =
        (if !b1 && !b2 && !b3 then Polynomial.C det3 * π0 u else 0) := by
    intro u b1 b2 b3 hu1 hu2 hu3
    have h1_2 : ∀ b : Bool, pderiv 1 (if b then linN 2 else linD 2) = 0 := fun b ↦ by cases b <;> simp [hpd_lin_ne 1 2 (by decide)]
    have h1_3 : ∀ b : Bool, pderiv 1 (if b then linN 3 else linD 3) = 0 := fun b ↦ by cases b <;> simp [hpd_lin_ne 1 3 (by decide)]
    have h2_3 : ∀ b : Bool, pderiv 2 (if b then linN 3 else linD 3) = 0 := fun b ↦ by cases b <;> simp [hpd_lin_ne 2 3 (by decide)]
    have h1_u23 : pderiv 1 (u * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3)) = 0 := by
      rw [Derivation.leibniz, Derivation.leibniz, hu1, h1_2, h1_3]; simp
    have h2_u3C : pderiv 2 (u * (if b3 then linN 3 else linD 3) * C (αJ * δJ - βJ * γJ)) = 0 := by
      rw [Derivation.leibniz, Derivation.leibniz, hu2, h2_3, pderiv_C]; simp
    have h3_uCC : pderiv 3 (u * C (αJ * δJ - βJ * γJ) * C (αJ * δJ - βJ * γJ)) = 0 := by
      rw [Derivation.leibniz, Derivation.leibniz, hu3, pderiv_C]; simp
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [F1]
      have h1 : u * (if b1 then linN 1 else linD 1) * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3) =
          (u * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3)) * (if b1 then linN 1 else linD 1) := by ring
      rw [h1, hopN_mul 1 _ _ h1_u23]
      cases b1
      · simp [hopN_linD, hop_zero]
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hopN_linN]
        have h2 : u * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3) * C (αJ * δJ - βJ * γJ) =
            (u * (if b3 then linN 3 else linD 3) * C (αJ * δJ - βJ * γJ)) * (if b2 then linN 2 else linD 2) := by ring
        rw [h2, hopN_mul 2 _ _ h2_u3C]
        cases b2
        · simp [hopN_linD, hop_zero]
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hopN_linN]
          have h3 : u * (if b3 then linN 3 else linD 3) * C (αJ * δJ - βJ * γJ) * C (αJ * δJ - βJ * γJ) =
              (u * C (αJ * δJ - βJ * γJ) * C (αJ * δJ - βJ * γJ)) * (if b3 then linN 3 else linD 3) := by ring
          rw [h3, hopD_mul 3 _ _ h3_uCC]
          cases b3
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hopD_linD]; simp [det3, map_pow]; ring
          · simp [hopD_linN]
    · dsimp only [F2]
      have h1 : u * (if b1 then linN 1 else linD 1) * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3) =
          (u * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3)) * (if b1 then linN 1 else linD 1) := by ring
      rw [h1, hopD_mul 1 _ _ h1_u23]
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hopD_linD]
        have h2 : u * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3) * C (αJ * δJ - βJ * γJ) =
            (u * (if b3 then linN 3 else linD 3) * C (αJ * δJ - βJ * γJ)) * (if b2 then linN 2 else linD 2) := by ring
        rw [h2, hopD_mul 2 _ _ h2_u3C]
        cases b2
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hopD_linD]
          have h3 : u * (if b3 then linN 3 else linD 3) * C (αJ * δJ - βJ * γJ) * C (αJ * δJ - βJ * γJ) =
              (u * C (αJ * δJ - βJ * γJ) * C (αJ * δJ - βJ * γJ)) * (if b3 then linN 3 else linD 3) := by ring
          rw [h3, hopN_mul 3 _ _ h3_uCC]
          cases b3
          · simp [hopN_linD]
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hopN_linN]; simp [det3, map_pow]; ring
        · simp [hopD_linN, hop_zero]
      · simp [hopD_linN, hop_zero]
    · dsimp only [F3]
      have h1 : u * (if b1 then linN 1 else linD 1) * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3) =
          (u * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3)) * (if b1 then linN 1 else linD 1) := by ring
      rw [h1, hopD_mul 1 _ _ h1_u23]
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hopD_linD]
        have h2 : u * (if b2 then linN 2 else linD 2) * (if b3 then linN 3 else linD 3) * C (αJ * δJ - βJ * γJ) =
            (u * (if b3 then linN 3 else linD 3) * C (αJ * δJ - βJ * γJ)) * (if b2 then linN 2 else linD 2) := by ring
        rw [h2, hopD_mul 2 _ _ h2_u3C]
        cases b2
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hopD_linD]
          have h3 : u * (if b3 then linN 3 else linD 3) * C (αJ * δJ - βJ * γJ) * C (αJ * δJ - βJ * γJ) =
              (u * C (αJ * δJ - βJ * γJ) * C (αJ * δJ - βJ * γJ)) * (if b3 then linN 3 else linD 3) := by ring
          rw [h3, hopD_mul 3 _ _ h3_uCC]
          cases b3
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hopD_linD]; simp [det3, map_pow]; ring
          · simp [hopD_linN]
        · simp [hopD_linN, hop_zero]
      · simp [hopD_linN, hop_zero]
  have hFM : F1 M_poly = Polynomial.C (c ^ 2 * det3) * lD0 ∧
      F2 M_poly = Polynomial.C (-(c ^ 2) * det3) * lN0 ∧
      F3 M_poly = Polynomial.C det3 * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) := by
    have hM_exp : M_poly =
        (-(C (c ^ 2)) * linN 0) * linD 1 * linD 2 * linN 3 +
        (C (c ^ 2) * linD 0) * linN 1 * linN 2 * linD 3 +
        (C ((1 - c) * d) * linN 0) * linD 1 * linD 2 * linD 3 +
        (C (c * d) * linD 0) * linN 1 * linD 2 * linD 3 +
        (C (c * d) * linD 0) * linD 1 * linN 2 * linD 3 +
        (C (d ^ 2) * linD 0) * linD 1 * linD 2 * linD 3 := by dsimp only [M_poly]; ring
    have hfree0 : ∀ (k0 : K) (b0 : Bool) (j : Fin 4), j ≠ 0 →
        pderiv j (C k0 * (if b0 then linN 0 else linD 0)) = 0 := fun k0 b0 j hj ↦ by
      rw [Derivation.leibniz, pderiv_C]; cases b0 <;> simp [(hpd_lin_ne j 0 hj).1, (hpd_lin_ne j 0 hj).2]
    have hfree0n : ∀ (k0 : K) (j : Fin 4), j ≠ 0 → pderiv j (-(C k0) * linN 0) = 0 := fun k0 j hj ↦ by
      rw [Derivation.leibniz, map_neg, pderiv_C, (hpd_lin_ne j 0 hj).1]; simp
    have ht1 := hF_term (-(C (c ^ 2)) * linN 0) false false true (hfree0n _ 1 (by decide)) (hfree0n _ 2 (by decide)) (hfree0n _ 3 (by decide))
    have ht2 := hF_term (C (c ^ 2) * linD 0) true true false (hfree0 _ false 1 (by decide)) (hfree0 _ false 2 (by decide)) (hfree0 _ false 3 (by decide))
    have ht3 := hF_term (C ((1 - c) * d) * linN 0) false false false (hfree0 _ true 1 (by decide)) (hfree0 _ true 2 (by decide)) (hfree0 _ true 3 (by decide))
    have ht4 := hF_term (C (c * d) * linD 0) true false false (hfree0 _ false 1 (by decide)) (hfree0 _ false 2 (by decide)) (hfree0 _ false 3 (by decide))
    have ht5 := hF_term (C (c * d) * linD 0) false true false (hfree0 _ false 1 (by decide)) (hfree0 _ false 2 (by decide)) (hfree0 _ false 3 (by decide))
    have ht6 := hF_term (C (d ^ 2) * linD 0) false false false (hfree0 _ false 1 (by decide)) (hfree0 _ false 2 (by decide)) (hfree0 _ false 3 (by decide))
    simp only [Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_and, Bool.not_true, Bool.not_false, ↓reduceIte] at ht1 ht2 ht3 ht4 ht5 ht6
    rw [hM_exp]
    simp only [(hF_add _ _).1, (hF_add _ _).2.1, (hF_add _ _).2.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [ht1.1, ht2.1, ht3.1, ht4.1, ht5.1, ht6.1]; simp [hπ0_lin0.2]; ring
    · rw [ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1, ht5.2.1, ht6.2.1]; simp [hπ0_lin0.1]; ring
    · rw [ht1.2.2, ht2.2.2, ht3.2.2, ht4.2.2, ht5.2.2, ht6.2.2]; simp [hπ0_lin0.1, hπ0_lin0.2]; ring
  have hFN : F1 N_poly = 0 ∧
      F2 N_poly = Polynomial.C (c ^ 2 * det3) * lD0 ∧
      F3 N_poly = Polynomial.C det3 * (lN0 + Polynomial.C ((c + 1) * d) * lD0) := by
    have hN_exp : N_poly =
        (C (c ^ 2) * linD 0) * linD 1 * linD 2 * linN 3 +
        (C c * linD 0) * linN 1 * linD 2 * linD 3 +
        (C c * linD 0) * linD 1 * linN 2 * linD 3 +
        linN 0 * linD 1 * linD 2 * linD 3 +
        (C ((c + 1) * d) * linD 0) * linD 1 * linD 2 * linD 3 := by dsimp only [N_poly]; ring
    have hfree0 : ∀ (k0 : K) (j : Fin 4), j ≠ 0 → pderiv j (C k0 * linD 0) = 0 := fun k0 j hj ↦ by
      rw [Derivation.leibniz, pderiv_C, (hpd_lin_ne j 0 hj).2]; simp
    have ht1 := hF_term (C (c ^ 2) * linD 0) false false true (hfree0 _ 1 (by decide)) (hfree0 _ 2 (by decide)) (hfree0 _ 3 (by decide))
    have ht2 := hF_term (C c * linD 0) true false false (hfree0 _ 1 (by decide)) (hfree0 _ 2 (by decide)) (hfree0 _ 3 (by decide))
    have ht3 := hF_term (C c * linD 0) false true false (hfree0 _ 1 (by decide)) (hfree0 _ 2 (by decide)) (hfree0 _ 3 (by decide))
    have ht4 := hF_term (linN 0) false false false (hpd_lin_ne 1 0 (by decide)).1 (hpd_lin_ne 2 0 (by decide)).1 (hpd_lin_ne 3 0 (by decide)).1
    have ht5 := hF_term (C ((c + 1) * d) * linD 0) false false false (hfree0 _ 1 (by decide)) (hfree0 _ 2 (by decide)) (hfree0 _ 3 (by decide))
    simp only [Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_and, Bool.not_true, Bool.not_false, ↓reduceIte] at ht1 ht2 ht3 ht4 ht5
    rw [hN_exp]
    simp only [(hF_add _ _).1, (hF_add _ _).2.1, (hF_add _ _).2.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [ht1.1, ht2.1, ht3.1, ht4.1, ht5.1]; simp
    · rw [ht1.2.1, ht2.2.1, ht3.2.1, ht4.2.1, ht5.2.1]; simp [hπ0_lin0.2]; ring
    · rw [ht1.2.2, ht2.2.2, ht3.2.2, ht4.2.2, ht5.2.2]; simp [hπ0_lin0.1, hπ0_lin0.2]; ring
  -- Deduce `IsUnit qp` from `(F1, F2, F3)` applied to `hq_a` and `hq_b'`!
  have hdvd_pair : ∀ (U V : Polynomial K) (h : MvPolynomial (Fin 4) K),
      ev0 U * M_poly + ev0 V * N_poly = ev0 qp * h →
      qp ∣ U * lD0 ∧ qp ∣ (-U * lN0 + V * lD0) ∧
      qp ∣ (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) + V * (lN0 + Polynomial.C ((c + 1) * d) * lD0)) := by
    intro U V h heq
    have hc2d_ne : c ^ 2 * det3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc0) hdet3_ne
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congrArg F1 heq
      rw [(hF_add _ _).1, (hF_ev0 U M_poly).1, (hF_ev0 V N_poly).1, (hF_ev0 qp h).1, hFM.1, hFN.1, mul_zero, add_zero] at h1
      refine ⟨Polynomial.C (c ^ 2 * det3)⁻¹ * F1 h, ?_⟩
      calc U * lD0 = Polynomial.C (c ^ 2 * det3)⁻¹ * (U * (Polynomial.C (c ^ 2 * det3) * lD0)) := by
            rw [mul_left_comm U, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc2d_ne, map_one, one_mul]
        _ = Polynomial.C (c ^ 2 * det3)⁻¹ * (qp * F1 h) := by rw [h1]
        _ = qp * (Polynomial.C (c ^ 2 * det3)⁻¹ * F1 h) := by ring
    · have h2 := congrArg F2 heq
      rw [(hF_add _ _).2.1, (hF_ev0 U M_poly).2.1, (hF_ev0 V N_poly).2.1, (hF_ev0 qp h).2.1, hFM.2.1, hFN.2.1] at h2
      refine ⟨Polynomial.C (c ^ 2 * det3)⁻¹ * F2 h, ?_⟩
      have h2' : Polynomial.C (c ^ 2 * det3) * (-U * lN0 + V * lD0) = qp * F2 h := by
        rw [← h2]; simp only [map_neg, map_mul]; ring
      calc -U * lN0 + V * lD0 = Polynomial.C (c ^ 2 * det3)⁻¹ * (Polynomial.C (c ^ 2 * det3) * (-U * lN0 + V * lD0)) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc2d_ne, map_one, one_mul]
        _ = Polynomial.C (c ^ 2 * det3)⁻¹ * (qp * F2 h) := by rw [h2']
        _ = qp * (Polynomial.C (c ^ 2 * det3)⁻¹ * F2 h) := by ring
    · have h3 := congrArg F3 heq
      rw [(hF_add _ _).2.2, (hF_ev0 U M_poly).2.2, (hF_ev0 V N_poly).2.2, (hF_ev0 qp h).2.2, hFM.2.2, hFN.2.2] at h3
      refine ⟨Polynomial.C det3⁻¹ * F3 h, ?_⟩
      have h3' : Polynomial.C det3 * (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
          V * (lN0 + Polynomial.C ((c + 1) * d) * lD0)) = qp * F3 h := by rw [← h3]; ring
      calc _ = Polynomial.C det3⁻¹ * (Polynomial.C det3 * _) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet3_ne, map_one, one_mul]
        _ = Polynomial.C det3⁻¹ * (qp * F3 h) := by rw [h3']
        _ = qp * (Polynomial.C det3⁻¹ * F3 h) := by ring
  have hcop_ND : IsRelPrime lN0 lD0 := by
    intro r hrN hrD
    have hcomb : r ∣ Polynomial.C (αJ * δJ - βJ * γJ) := by
      have h1 : Polynomial.C δJ * lN0 - Polynomial.C βJ * lD0 = Polynomial.C (αJ * δJ - βJ * γJ) * Polynomial.X := by
        dsimp only [lN0, lD0]; simp only [map_sub, map_mul]; ring
      have h2 : Polynomial.C αJ * lD0 - Polynomial.C γJ * lN0 = Polynomial.C (αJ * δJ - βJ * γJ) := by
        dsimp only [lN0, lD0]; simp only [map_sub, map_mul]; ring
      rw [← h2]; exact dvd_sub (dvd_mul_of_dvd_right hrD _) (dvd_mul_of_dvd_right hrN _)
    exact isUnit_of_dvd_unit hcomb (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hdetJ))
  have hqp_unit : IsUnit qp := by
    have hAB := hdvd_pair Ap Bp a (by rw [← hq_eq_ev0]; exact hq_a)
    have hCD := hdvd_pair Cp Dp b (by rw [← hq_eq_ev0]; exact hq_b')
    -- Every irreducible factor `r ∣ qp` divides `Ap, Bp, Cp, Dp`!
    by_contra hnotu
    have hqp_ne : qp ≠ 0 := fun h0 ↦ hq_ne (by rw [hq_eq_ev0, h0, map_zero])
    obtain ⟨r, hrirr, hrqp⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hqp_ne
    have hprime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hrirr
    have hdiv_UV : ∀ U V : Polynomial K,
        qp ∣ U * lD0 → qp ∣ (-U * lN0 + V * lD0) →
        qp ∣ (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) + V * (lN0 + Polynomial.C ((c + 1) * d) * lD0)) →
        r ∣ U ∧ r ∣ V := fun U V h1 h2 h3 ↦ by
      have hr1 := dvd_trans hrqp h1; have hr2 := dvd_trans hrqp h2; have hr3 := dvd_trans hrqp h3
      rcases hprime.dvd_or_dvd hr1 with hrU | hrD
      · refine ⟨hrU, ?_⟩
        have hrVD : r ∣ V * lD0 := by
          have : V * lD0 = (-U * lN0 + V * lD0) + U * lN0 := by ring
          rw [this]; exact dvd_add hr2 (dvd_mul_of_dvd_left hrU _)
        rcases hprime.dvd_or_dvd hrVD with hrV | hrD
        · exact hrV
        · have hrVN : r ∣ V * lN0 := by
            have : V * lN0 = (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
                V * (lN0 + Polynomial.C ((c + 1) * d) * lD0)) -
                U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) -
                V * Polynomial.C ((c + 1) * d) * lD0 := by ring
            rw [this]
            exact dvd_sub (dvd_sub hr3 (dvd_mul_of_dvd_left hrU _)) (dvd_mul_of_dvd_right hrD _)
          rcases hprime.dvd_or_dvd hrVN with hrV | hrN
          · exact hrV
          · exact absurd (hcop_ND hrN hrD) hrirr.not_isUnit
      · have hrUN : r ∣ U * lN0 := by
          have : U * lN0 = V * lD0 - (-U * lN0 + V * lD0) := by ring
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hrD _) hr2
        have hrU : r ∣ U := (hprime.dvd_or_dvd hrUN).resolve_right (fun hrN ↦ hrirr.not_isUnit (hcop_ND hrN hrD))
        have hrVN : r ∣ V * lN0 := by
          have : V * lN0 = (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
              V * (lN0 + Polynomial.C ((c + 1) * d) * lD0)) -
              U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) -
              V * Polynomial.C ((c + 1) * d) * lD0 := by ring
          rw [this]
          exact dvd_sub (dvd_sub hr3 (dvd_mul_of_dvd_left hrU _)) (dvd_mul_of_dvd_right hrD _)
        have hrV : r ∣ V := (hprime.dvd_or_dvd hrVN).resolve_right (fun hrN ↦ hrirr.not_isUnit (hcop_ND hrN hrD))
        exact ⟨hrU, hrV⟩
    have ⟨hrA, hrB⟩ := hdiv_UV Ap Bp hAB.1 hAB.2.1 hAB.2.2
    have ⟨hrC, hrD⟩ := hdiv_UV Cp Dp hCD.1 hCD.2.1 hCD.2.2
    exact hrirr.not_isUnit (hcop_ABCD r hrA hrB hrC hrD)
  -- Since `IsUnit qp`, `F_i(ev0 U * M_poly + ev0 V * N_poly) = qp * F_i(h)` has `natDegree ≤ 1`!
  have hdeg_F_le1 : ∀ h : MvPolynomial (Fin 4) K, h.degreeOf 0 ≤ 1 →
      (F1 h).natDegree ≤ 1 ∧ (F2 h).natDegree ≤ 1 ∧ (F3 h).natDegree ≤ 1 := by
    intro h hh0
    have hop_deg0 : ∀ (j : Fin 4) (f : MvPolynomial (Fin 4) K), j ≠ 0 → f.degreeOf 0 ≤ 1 →
        (opN j f).degreeOf 0 ≤ 1 ∧ (opD j f).degreeOf 0 ≤ 1 := fun j f hj0 hf0 ↦ by
      have hpd0 : (pderiv j f).degreeOf 0 ≤ 1 := le_trans (degreeOf_pderiv_le_4 _ _ _) hf0
      have hX0 : (X j : MvPolynomial (Fin 4) K).degreeOf 0 = 0 := by
        rw [degreeOf_X]; split_ifs with h
        · exact absurd h.symm hj0
        · rfl
      have hsub0 : (f - X j * pderiv j f).degreeOf 0 ≤ 1 :=
        le_trans (degreeOf_sub_le _ _ _) (max_le hf0 (le_trans (degreeOf_mul_le _ _ _) (by rw [hX0, zero_add]; exact hpd0)))
      constructor
      · dsimp only [opN]
        refine le_trans (degreeOf_sub_le _ _ _) (max_le ?_ ?_)
        · exact le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_C, zero_add]; exact hpd0)
        · exact le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_C, zero_add]; exact hsub0)
      · dsimp only [opD]
        refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)
        · exact le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_neg, degreeOf_C, zero_add]; exact hpd0)
        · exact le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_C, zero_add]; exact hsub0)
    have hπ0_deg : ∀ f : MvPolynomial (Fin 4) K, f.degreeOf 0 ≤ 1 → (π0 f).natDegree ≤ 1 := fun f hf0 ↦ by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      dsimp only [π0]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm0 : m 0 ≤ 1 := by
        have hle := degreeOf_eq_sup 0 f
        have := Finset.le_sup (f := fun m : Fin 4 →₀ ℕ ↦ m 0) hm
        omega
      have hprod : (∏ i : Fin 4, (![Polynomial.X, (0 : Polynomial K), 0, 0] i) ^ m i) =
          if m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 then Polynomial.X ^ m 0 else 0 := by
        rw [Fin.prod_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
        by_cases h1 : m 1 = 0 <;> by_cases h2 : m 2 = 0 <;> by_cases h3 : m 3 = 0 <;> simp [h1, h2, h3, zero_pow]
      rw [hprod]
      split_ifs with h0
      · rw [Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      · simp
    exact ⟨hπ0_deg _ (hop_deg0 3 _ (by decide) (hop_deg0 2 _ (by decide) (hop_deg0 1 h (by decide) hh0).1).1).2,
      hπ0_deg _ (hop_deg0 3 _ (by decide) (hop_deg0 2 _ (by decide) (hop_deg0 1 h (by decide) hh0).2).2).1,
      hπ0_deg _ (hop_deg0 3 _ (by decide) (hop_deg0 2 _ (by decide) (hop_deg0 1 h (by decide) hh0).2).2).2⟩
  have hconst_UV : ∀ (U V : Polynomial K) (h : MvPolynomial (Fin 4) K),
      h.degreeOf 0 ≤ 1 → ev0 U * M_poly + ev0 V * N_poly = ev0 qp * h →
      U.natDegree = 0 ∧ V.natDegree = 0 := by
    intro U V h hh0 heq
    obtain ⟨q0, hq0_ne, hqp_C⟩ : ∃ q0 : K, q0 ≠ 0 ∧ qp = Polynomial.C q0 := by
      obtain ⟨q0, hq0⟩ := Polynomial.isUnit_iff.mp hqp_unit
      exact ⟨q0, hq0.1.ne_zero, hq0.2.symm⟩
    have hc2d_ne : c ^ 2 * det3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc0) hdet3_ne
    have hlin_deg : ∀ {u v : K}, u ≠ 0 → (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree = 1 :=
      fun {u v} hu ↦ by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_C_mul hu, Polynomial.natDegree_X]
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hu, Polynomial.natDegree_X]; exact Nat.zero_lt_one
    have hdeg1 : (U * lD0).natDegree ≤ 1 := by
      have h1 := congrArg F1 heq
      rw [(hF_add _ _).1, (hF_ev0 U M_poly).1, (hF_ev0 V N_poly).1, (hF_ev0 qp h).1, hFM.1, hFN.1, mul_zero, add_zero, hqp_C] at h1
      have h1' : U * lD0 = Polynomial.C ((c ^ 2 * det3)⁻¹ * q0) * F1 h := by
        have h1'' : Polynomial.C (c ^ 2 * det3) * (U * lD0) = Polynomial.C q0 * F1 h := by rw [← h1]; ring
        calc U * lD0 = Polynomial.C (c ^ 2 * det3)⁻¹ * (Polynomial.C (c ^ 2 * det3) * (U * lD0)) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc2d_ne, map_one, one_mul]
          _ = Polynomial.C (c ^ 2 * det3)⁻¹ * (Polynomial.C q0 * F1 h) := by rw [h1'']
          _ = Polynomial.C ((c ^ 2 * det3)⁻¹ * q0) * F1 h := by rw [map_mul]; ring
      rw [h1']; exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hdeg_F_le1 h hh0).1
    have hdeg2 : (-U * lN0 + V * lD0).natDegree ≤ 1 := by
      have h2 := congrArg F2 heq
      rw [(hF_add _ _).2.1, (hF_ev0 U M_poly).2.1, (hF_ev0 V N_poly).2.1, (hF_ev0 qp h).2.1, hFM.2.1, hFN.2.1, hqp_C] at h2
      have h2' : -U * lN0 + V * lD0 = Polynomial.C ((c ^ 2 * det3)⁻¹ * q0) * F2 h := by
        have h2'' : Polynomial.C (c ^ 2 * det3) * (-U * lN0 + V * lD0) = Polynomial.C q0 * F2 h := by
          rw [← h2]; simp only [map_neg, map_mul]; ring
        calc _ = Polynomial.C (c ^ 2 * det3)⁻¹ * (Polynomial.C (c ^ 2 * det3) * _) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc2d_ne, map_one, one_mul]
          _ = Polynomial.C (c ^ 2 * det3)⁻¹ * (Polynomial.C q0 * F2 h) := by rw [h2'']
          _ = Polynomial.C ((c ^ 2 * det3)⁻¹ * q0) * F2 h := by rw [map_mul]; ring
      rw [h2']; exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hdeg_F_le1 h hh0).2.1
    have hdeg3 : (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
        V * (lN0 + Polynomial.C ((c + 1) * d) * lD0)).natDegree ≤ 1 := by
      have h3 := congrArg F3 heq
      rw [(hF_add _ _).2.2, (hF_ev0 U M_poly).2.2, (hF_ev0 V N_poly).2.2, (hF_ev0 qp h).2.2, hFM.2.2, hFN.2.2, hqp_C] at h3
      have h3' : U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
          V * (lN0 + Polynomial.C ((c + 1) * d) * lD0) = Polynomial.C (det3⁻¹ * q0) * F3 h := by
        have h3'' : Polynomial.C det3 * (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
            V * (lN0 + Polynomial.C ((c + 1) * d) * lD0)) = Polynomial.C q0 * F3 h := by rw [← h3]; ring
        calc _ = Polynomial.C det3⁻¹ * (Polynomial.C det3 * (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
                V * (lN0 + Polynomial.C ((c + 1) * d) * lD0))) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet3_ne, map_one, one_mul]
          _ = Polynomial.C det3⁻¹ * (Polynomial.C q0 * F3 h) := by rw [h3'']
          _ = Polynomial.C (det3⁻¹ * q0) * F3 h := by rw [map_mul]; ring
      rw [h3']; exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hdeg_F_le1 h hh0).2.2
    -- Split on `γJ = 0` vs `γJ ≠ 0`!
    by_cases hγ : γJ = 0
    · have hδ_ne : δJ ≠ 0 := fun h0 ↦ hdetJ (by rw [hγ, h0]; ring)
      have hα_ne : αJ ≠ 0 := fun h0 ↦ hdetJ (by rw [hγ, h0]; ring)
      have hlD_eq : lD0 = Polynomial.C δJ := by dsimp only [lD0]; rw [hγ, map_zero, zero_mul, zero_add]
      have hlN_deg : lN0.natDegree = 1 := by dsimp only [lN0]; exact hlin_deg hα_ne
      have hlN_ne : lN0 ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hlN_deg; omega
      have hU_le1 : U.natDegree ≤ 1 := by
        rw [hlD_eq] at hdeg1
        by_cases hU0 : U = 0
        · simp [hU0]
        · rwa [Polynomial.natDegree_mul hU0 (Polynomial.C_ne_zero.mpr hδ_ne), Polynomial.natDegree_C, add_zero] at hdeg1
      have hV_deg : V.natDegree ≤ U.natDegree + 1 := by
        have hV_eq : V * Polynomial.C δJ = (-U * lN0 + V * lD0) + U * lN0 := by rw [hlD_eq]; ring
        have h1 : (V * Polynomial.C δJ).natDegree ≤ max 1 (U.natDegree + 1) := by
          rw [hV_eq]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans hdeg2 (le_max_left _ _)) ?_)
          exact le_trans (le_trans Polynomial.natDegree_mul_le (by rw [hlN_deg])) (le_max_right _ _)
        by_cases hV0 : V = 0
        · simp [hV0]
        · rw [Polynomial.natDegree_mul hV0 (Polynomial.C_ne_zero.mpr hδ_ne), Polynomial.natDegree_C, add_zero] at h1
          omega
      have hU0_deg : U.natDegree = 0 := by
        by_contra hU_ne0
        have hU1 : U.natDegree = 1 := by omega
        have hU_ne : U ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hU1; omega
        have hV2 : V.natDegree = 2 := by
          have hUL : (U * lN0).natDegree = 2 := by rw [Polynomial.natDegree_mul hU_ne hlN_ne, hU1, hlN_deg]
          have hVD : (V * Polynomial.C δJ).natDegree = 2 := by
            have hsum : V * Polynomial.C δJ = (-U * lN0 + V * lD0) + U * lN0 := by rw [hlD_eq]; ring
            rw [hsum, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega)]; exact hUL
          by_cases hV0 : V = 0
          · simp [hV0] at hVD
          · rwa [Polynomial.natDegree_mul hV0 (Polynomial.C_ne_zero.mpr hδ_ne), Polynomial.natDegree_C, add_zero] at hVD
        have hV_ne : V ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hV2; omega
        -- In `hdeg3`, `V * lN0` has degree `3`, while every other term has degree `≤ 2`!
        have h3_deg : (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
            V * (lN0 + Polynomial.C ((c + 1) * d) * lD0)).natDegree = 3 := by
          have hsplit : U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
              V * (lN0 + Polynomial.C ((c + 1) * d) * lD0) =
              (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
                V * (Polynomial.C ((c + 1) * d) * lD0)) + V * lN0 := by ring
          rw [hsplit, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
          · rw [Polynomial.natDegree_mul hV_ne hlN_ne, hV2, hlN_deg]
          · rw [Polynomial.natDegree_mul hV_ne hlN_ne, hV2, hlN_deg]
            refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
            · refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
              have hle : (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0).natDegree ≤ 1 := by
                refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
                · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [hlN_deg])
                · rw [hlD_eq, ← map_mul, Polynomial.natDegree_C]; omega
              omega
            · rw [hlD_eq, ← map_mul]
              have hle : (V * Polynomial.C ((c + 1) * d * δJ)).natDegree ≤ 2 :=
                le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, add_zero, hV2])
              omega
        omega
      refine ⟨hU0_deg, ?_⟩
      by_contra hV_ne0
      have hV1 : V.natDegree = 1 := by omega
      have hV_ne : V ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hV1; omega
      have h3_deg : (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
          V * (lN0 + Polynomial.C ((c + 1) * d) * lD0)).natDegree = 2 := by
        have hsplit : U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
            V * (lN0 + Polynomial.C ((c + 1) * d) * lD0) =
            (U * (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0) +
              V * (Polynomial.C ((c + 1) * d) * lD0)) + V * lN0 := by ring
        rw [hsplit, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
        · rw [Polynomial.natDegree_mul hV_ne hlN_ne, hV1, hlN_deg]
        · rw [Polynomial.natDegree_mul hV_ne hlN_ne, hV1, hlN_deg]
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
          · refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
            have hle : (Polynomial.C ((1 - c) * d) * lN0 + Polynomial.C (d ^ 2) * lD0).natDegree ≤ 1 := by
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
              · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [hlN_deg])
              · rw [hlD_eq, ← map_mul, Polynomial.natDegree_C]; omega
            omega
          · rw [hlD_eq, ← map_mul]
            have hle : (V * Polynomial.C ((c + 1) * d * δJ)).natDegree ≤ 1 :=
              le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, add_zero, hV1])
            omega
      omega
    · have hlD_deg : lD0.natDegree = 1 := by dsimp only [lD0]; exact hlin_deg hγ
      have hlD_ne : lD0 ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hlD_deg; omega
      have hU0_deg : U.natDegree = 0 := by
        by_cases hU0 : U = 0
        · simp [hU0]
        · rw [Polynomial.natDegree_mul hU0 hlD_ne, hlD_deg] at hdeg1; omega
      have hV0_deg : V.natDegree = 0 := by
        by_cases hV0 : V = 0
        · simp [hV0]
        · have hUL_le1 : (-U * lN0).natDegree ≤ 1 := by
            have hlN_le1 : lN0.natDegree ≤ 1 := by
              dsimp only [lN0]; refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
              exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
            refine le_trans Polynomial.natDegree_mul_le ?_
            rw [Polynomial.natDegree_neg, hU0_deg, zero_add]; exact hlN_le1
          have hVD_le1 : (V * lD0).natDegree ≤ 1 := by
            have : V * lD0 = (-U * lN0 + V * lD0) - (-U * lN0) := by ring
            rw [this]; exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg2 hUL_le1)
          rw [Polynomial.natDegree_mul hV0 hlD_ne, hlD_deg] at hVD_le1; omega
      exact ⟨hU0_deg, hV0_deg⟩
  have ⟨hAp0, hBp0⟩ := hconst_UV Ap Bp a (ha 0) (by rw [← hq_eq_ev0]; exact hq_a)
  have ⟨hCp0, hDp0⟩ := hconst_UV Cp Dp b (hb 0) (by rw [← hq_eq_ev0]; exact hq_b')
  let A0 := Ap.coeff 0; let B0 := Bp.coeff 0; let C0 := Cp.coeff 0; let D0 := Dp.coeff 0
  have hAp_C : Ap = Polynomial.C A0 := Polynomial.eq_C_of_natDegree_eq_zero hAp0
  have hBp_C : Bp = Polynomial.C B0 := Polynomial.eq_C_of_natDegree_eq_zero hBp0
  have hCp_C : Cp = Polynomial.C C0 := Polynomial.eq_C_of_natDegree_eq_zero hCp0
  have hDp_C : Dp = Polynomial.C D0 := Polynomial.eq_C_of_natDegree_eq_zero hDp0
  have hN_ne_rat : toRat N_poly ≠ 0 := fun h ↦ hW3_ne' (by rw [hW_poly, h, div_zero, pderivFrac_zero])
  have hdet0 : A0 * D0 - B0 * C0 ≠ 0 := fun h0 ↦ hpd_all 3 (by
    have hcross' := hcross
    rw [hAp_C, hBp_C, hCp_C, hDp_C] at hcross'
    simp only [ev0, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hcross'
    have hrel_rat : toRat a / toRat b =
        (algebraMap K _ A0 * W + algebraMap K _ B0) / (algebraMap K _ C0 * W + algebraMap K _ D0) := by
      have hden_ne : algebraMap K (RatF (Fin 4) K) C0 * W + algebraMap K _ D0 ≠ 0 := fun hd0 ↦ by
        have hpol0 : C C0 * M_poly + C D0 * N_poly = 0 := by
          apply toRat_injective
          rw [toRat_add, toRat_mul, toRat_mul, toRat_zero]
          rw [hW_poly] at hd0; field_simp [hN_ne_rat] at hd0
          change algebraMap K (RatF (Fin 4) K) C0 * toRat M_poly + algebraMap K _ D0 * toRat N_poly = 0
          linear_combination hd0
        have := hq_b'
        rw [hCp_C, hDp_C] at this; simp only [ev0, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at this
        rw [hpol0] at this; exact mul_ne_zero hq_ne hb0 this.symm
      rw [div_eq_div_iff (toRat_ne_zero_iff.mpr hb0) hden_ne, hW_poly]
      field_simp [hN_ne_rat]
      have h := congrArg toRat hcross'
      simp only [toRat_mul, toRat_add] at h
      change toRat a * (algebraMap K _ C0 * toRat M_poly + algebraMap K _ D0 * toRat N_poly) =
        toRat b * (algebraMap K _ A0 * toRat M_poly + algebraMap K _ B0 * toRat N_poly) at h
      linear_combination h
    rw [hrel_rat, pderivFrac_div, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
      pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_C]
    have hdet_r : algebraMap K (RatF (Fin 4) K) A0 * algebraMap K _ D0 -
        algebraMap K _ B0 * algebraMap K _ C0 = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub, h0, map_zero]
    have hnum0 : (0 * W + algebraMap K _ A0 * pderivFrac 3 W + 0) * (algebraMap K _ C0 * W + algebraMap K _ D0) -
        (algebraMap K _ A0 * W + algebraMap K _ B0) * (0 * W + algebraMap K _ C0 * pderivFrac 3 W + 0) = 0 := by
      linear_combination pderivFrac 3 W * hdet_r
    rw [hnum0, zero_div])
  have hden0 : algebraMap K (RatF (Fin 4) K) C0 * (M0 / N0) + algebraMap K _ D0 ≠ 0 := fun hd0 ↦ by
    have hpol0 : C C0 * M_poly + C D0 * N_poly = 0 := by
      apply toRat_injective; rw [toRat_add, toRat_mul, toRat_mul, toRat_zero]
      have hd0' : algebraMap K (RatF (Fin 4) K) C0 * (toRat M_poly / toRat N_poly) + algebraMap K _ D0 = 0 := by
        rw [← hW_poly]; exact hd0
      field_simp [hN_ne_rat] at hd0'
      change algebraMap K (RatF (Fin 4) K) C0 * toRat M_poly + algebraMap K _ D0 * toRat N_poly = 0
      linear_combination hd0'
    have := hq_b'
    rw [hCp_C, hDp_C] at this; simp only [ev0, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at this
    rw [hpol0] at this; exact mul_ne_zero hq_ne hb0 this.symm
  refine ⟨hN0_ne, A0, B0, C0, D0, hdet0, hden0, ?_⟩
  rw [div_eq_div_iff (toRat_ne_zero_iff.mpr hb0) hden0]
  have hW_eq : M0 / N0 = toRat M_poly / toRat N_poly := hW_poly
  rw [hW_eq]; field_simp [hN_ne_rat]
  have h := congrArg toRat hcross
  rw [hAp_C, hBp_C, hCp_C, hDp_C] at h
  simp only [ev0, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, toRat_mul, toRat_add] at h
  change toRat a * (algebraMap K _ C0 * toRat M_poly + algebraMap K _ D0 * toRat N_poly) =
    toRat b * (algebraMap K _ A0 * toRat M_poly + algebraMap K _ B0 * toRat N_poly) at h
  linear_combination h


end

end IntegrableSystems.CubeType.O2DirectPhase3
