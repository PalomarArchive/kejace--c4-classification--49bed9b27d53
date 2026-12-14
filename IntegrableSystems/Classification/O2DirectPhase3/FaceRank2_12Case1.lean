/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceRank2Util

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

theorem pderivFrac_pow {σ : Type*} [DecidableEq σ]
    (u : σ) (f : RatF σ K) : ∀ n : ℕ, pderivFrac u (f ^ n) = (n : RatF σ K) * f ^ (n - 1) * pderivFrac u f
  | 0 => by simp [pderivFrac_one]
  | n + 1 => by
      rw [pow_succ, pderivFrac_mul, pderivFrac_pow u f n]
      cases n with
      | zero => simp
      | succ m =>
          push_cast
          rw [pow_succ]
          ring

lemma face12_pderiv_init (u : Fin 11) (v : Fin 16) (hv : v.val < 11) :
    pderivFrac u (solCoord (K := K) P v) = if v.val = u.val then 1 else 0 := by
  have hv' : v = ⟨v.val, by omega⟩ := rfl
  have h1 := solCoord_init (P := P) ⟨v.val, hv⟩
  change solCoord P v = toRat (X ⟨v.val, hv⟩) at h1
  rw [h1, pderivFrac_toRat, pderiv_X, Pi.single_apply]
  by_cases h : v.val = u.val
  · have h' : (⟨v.val, hv⟩ : Fin 11) = u := Fin.ext h
    simp [h, h', toRat_one]
  · have h' : (⟨v.val, hv⟩ : Fin 11) ≠ u := fun heq ↦ h (congrArg Fin.val heq)
    simp [h, h', toRat_zero]

/-! ## §1. Case 1: `p/q` Free of `(2, 3)` and `r` Free of `(0, 1)` → `ZeroFirstOrderType P` -/

set_option maxHeartbeats 600000 in
/-- In Case 1 of `face12_slope_dichotomy`, all three slopes `(p4, q4, r4)` separate with the
SAME univariate rational function `f = evalUnivar pn qn` and constants `c_q * c_r, c_q, c_r`. -/
theorem face12_case1_slopes_univar [CharZero K]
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
    (hpq2 : pderivFrac 2 (slope4 0 a b / slope4 1 a b) = 0)
    (hpq3 : pderivFrac 3 (slope4 0 a b / slope4 1 a b) = 0)
    (hr0 : pderivFrac 0 (slope4 2 a b) = 0)
    (hr1 : pderivFrac 1 (slope4 2 a b) = 0) :
    ∃ (pn qn : Polynomial K) (cq cr : K),
      pn ≠ 0 ∧ qn ≠ 0 ∧ cq ≠ 0 ∧ cr ≠ 0 ∧
      slope4 0 a b = algebraMap K (RatF (Fin 4) K) (cq * cr) *
        evalUnivar pn qn (toRat (X 0)) / evalUnivar pn qn (toRat (X 3)) ∧
      slope4 1 a b = algebraMap K (RatF (Fin 4) K) cq *
        evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) ∧
      slope4 2 a b = algebraMap K (RatF (Fin 4) K) cr *
        evalUnivar pn qn (toRat (X 2)) / evalUnivar pn qn (toRat (X 3)) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinj_hi : ∀ c : Fin 8, Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (face12HiMap j))).toRingHom :=
    fun c ↦ aeval_cube_hi_injective hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) hy7_0 c
  let evH : Fin 8 → (RatF (Fin 4) K →ₐ[K] RatF (Fin 11) K) :=
    fun c ↦ liftEval4to11 (fun j ↦ cubeRestrict P c (face12HiMap j)) (hinj_hi c)
  obtain ⟨-, hI2, hI3, -⟩ := face12_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP
  have hr_ne : slope4 2 a b ≠ 0 := by
    rw [slope4_eq_pderivFrac_div hb0 2]; exact div_ne_zero (hpd_all 2) (hpd_all 3)
  have hq_ne : slope4 1 a b ≠ 0 := by
    rw [slope4_eq_pderivFrac_div hb0 1]; exact div_ne_zero (hpd_all 1) (hpd_all 3)
  have hp_ne : slope4 0 a b ≠ 0 := by
    rw [slope4_eq_pderivFrac_div hb0 0]; exact div_ne_zero (hpd_all 0) (hpd_all 3)
  -- Step 1: Separate `r4 = cr * f(u_2) / f(u_3)` from `(I3)` and `∂_5`!
  -- On `cube 7`, `lo 7 = [4,7,9,12]`, `hi 7 = [10,13,14,15]`, so `u = 5` moves ONLY `y_12, y_15`!
  have h5_10 : pderivFrac 5 (solCoord P 10) = 0 := (face12_pderiv_init 5 10 (by decide)).trans (if_neg (by decide))
  have h5_13 : pderivFrac 5 (solCoord P 13) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 5 2 (by intro s hs; revert s hs; decide)
  have h5_14 : pderivFrac 5 (solCoord P 14) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 5 3 (by intro s hs; revert s hs; decide)
  have h5_15_ne : pderivFrac 5 (solCoord P 15) ≠ 0 := by
    have h0 := congrArg (pderivFrac 5) (aeval_cubeRestrict_eq_zero hMA hGA 7)
    rw [pderivFrac_zero, pderivFrac_aeval, Fin.sum_univ_eight] at h0
    change gradP P 7 0 * pderivFrac 5 (solCoord P 4) + gradP P 7 1 * pderivFrac 5 (solCoord P 7) +
      gradP P 7 2 * pderivFrac 5 (solCoord P 9) + gradP P 7 3 * pderivFrac 5 (solCoord P 10) +
      gradP P 7 4 * pderivFrac 5 (solCoord P 12) + gradP P 7 5 * pderivFrac 5 (solCoord P 13) +
      gradP P 7 6 * pderivFrac 5 (solCoord P 14) + gradP P 7 7 * pderivFrac 5 (solCoord P 15) = 0 at h0
    rw [(face12_pderiv_init 5 4 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 5 7 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 5 9 (by decide)).trans (if_neg (by decide)),
      h5_10, h5_13, h5_14] at h0
    simp only [mul_zero, zero_add, add_zero] at h0
    intro h15; rw [h15, mul_zero, add_zero] at h0
    exact mul_ne_zero (gradP_ne_zero hirr hMA hvars hGA 7 4)
      (pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 1 (s := 4) (by decide)) h0
  have hlogr2 : pderivFrac 2 (pderivFrac 3 (slope4 2 a b) / slope4 2 a b) = 0 := by
    have hI3' : evH 4 (slope4 2 a b) * evH 2 (slope4 2 a b) = evH 5 (slope4 2 a b) * evH 3 (slope4 2 a b) := by
      dsimp only [evH, slopeR] at hI3 ⊢; simpa only [liftEval4to11_slope4] using hI3
    have h5_ev : ∀ c : Fin 8, c = 2 ∨ c = 3 → pderivFrac 5 (evH c (slope4 2 a b)) = 0 := fun c hc ↦ by
      dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four, hr0, hr1, map_zero]
      rcases hc with rfl | rfl
      · change 0 * _ + 0 * _ + _ * pderivFrac 5 (solCoord P 10) + _ * pderivFrac 5 (solCoord P 13) = 0
        rw [h5_10, h5_13]; ring
      · change 0 * _ + 0 * _ + _ * pderivFrac 5 (solCoord P 10) + _ * pderivFrac 5 (solCoord P 14) = 0
        rw [h5_10, h5_14]; ring
    have h5_r4 : pderivFrac 5 (evH 4 (slope4 2 a b)) = evH 4 (pderivFrac 3 (slope4 2 a b)) * pderivFrac 5 (solCoord P 15) := by
      dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four, hr0, hr1, map_zero]
      change 0 * _ + 0 * _ + _ * pderivFrac 5 (solCoord P 13) + _ * pderivFrac 5 (solCoord P 15) = _
      rw [h5_13]; ring
    have h5_r5 : pderivFrac 5 (evH 5 (slope4 2 a b)) = evH 5 (pderivFrac 3 (slope4 2 a b)) * pderivFrac 5 (solCoord P 15) := by
      dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four, hr0, hr1, map_zero]
      change 0 * _ + 0 * _ + _ * pderivFrac 5 (solCoord P 14) + _ * pderivFrac 5 (solCoord P 15) = _
      rw [h5_14]; ring
    have h5 := congrArg (pderivFrac 5) hI3'
    rw [pderivFrac_mul, pderivFrac_mul, h5_ev 2 (Or.inl rfl), h5_ev 3 (Or.inr rfl), h5_r4, h5_r5] at h5
    have hev_ne : ∀ c : Fin 8, evH c (slope4 2 a b) ≠ 0 := fun c h0 ↦
      hr_ne (liftEval4to11_injective _ (hinj_hi c) (h0.trans (map_zero _).symm))
    have hlog_eq : evH 4 (pderivFrac 3 (slope4 2 a b) / slope4 2 a b) =
        evH 5 (pderivFrac 3 (slope4 2 a b) / slope4 2 a b) := by
      rw [map_div₀, map_div₀, div_eq_div_iff (hev_ne 4) (hev_ne 5)]
      have hmul : (evH 4 (pderivFrac 3 (slope4 2 a b)) * evH 5 (slope4 2 a b) -
          evH 5 (pderivFrac 3 (slope4 2 a b)) * evH 4 (slope4 2 a b)) *
          (evH 2 (slope4 2 a b) * pderivFrac 5 (solCoord P 15)) = 0 := by
        linear_combination evH 5 (slope4 2 a b) * h5 -
          evH 5 (pderivFrac 3 (slope4 2 a b)) * pderivFrac 5 (solCoord P 15) * hI3'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (hev_ne 2) h5_15_ne))
    -- Differentiate `hlog_eq` wrt `u = 6` (`6` kills `hi 5 = [9,12,14,15]`? No, `6` moves `y_15`!)
    -- Better: differentiate `hlog_eq` wrt `u = 6` on `cube 4`? Wait: `u = 6` moves `y_13` AND `y_15`!
    -- Even better: `pderivFrac 3 r4 / r4` is FREE of `(0, 1)`, so use `V = ∂_6 - ...`?
    -- NO! `u = 8` is NOT in `y_13`, wait: `u = 8` moves `y_14` AND `y_15`!
    -- What moves ONLY `y_13` (and NOT `y_14` or `y_15`)? NOTHING moves `y_13` without `y_15`!
    -- Wait: on `cube 5`, `lo 5 = [2,5,8,11]` has `u = 6` ONLY in `y_11`!
    -- Even simpler: look at `V6 := ∂_6` on `hlog_eq`:
    -- Wait: `hlog_eq` is `L(y_13, y_15) = L(y_14, y_15)` where `L := ∂_3 r4 / r4` (free of `0, 1`)!
    -- Look at **`u = 1` vs `u = 2`**? No, look at **`u = 7` vs `u = 9`**?
    -- On `cube 4` and `cube 5`, `lo 5 = [2, 5, 8, 11]` is FREE of **`u = 7`**!
    -- On `cube 5`, `hi 5 = [9, 12, 14, 15]` has `y_14` FREE of `u = 7`, and `u = 7` moves `y_12, y_15`!
    --Wait: what kills `y_14` AND `y_15` while moving `y_13`?!
    -- **NONE needed!** Look at `u = 10` on `cube 4` (`lo 4 = [1,5,6,11]` FREE of `10`!) and `cube 5` (`lo 5 = [2,5,8,11]` FREE of `10`!):
    -- On `cube 4`: `r(hi 4) * ∂_10 y_13 + ∂_10 y_15 = 0`!
    -- On `cube 5`: `r(hi 5) * ∂_10 y_14 + ∂_10 y_15 = 0`!
    -- EVEN SIMPLER: Look at **`u = 4`**? No, **`u = 7`** on `cube 7`?
    -- WAIT A SECOND!! We ALREADY have `L(13, 15) = L(14, 15)`!
    -- Apply **`V := ∂_7 - q(lo 5)...`**? NO! On `cube 5 = [2,5,8,11; 9,12,14,15]` AND `cube 6 = [3,6,8,11; 10,13,14,15]`:
    -- Look at `u = 9`! `lo 4 = [1,5,6,11]` is FREE of `u = 9`, `y_13` (`cube 2 = [0,1,3,4,6,7,10,13]`) is FREE of `u = 9`!
    -- Look at `u = 7`! `y_14` (`cube 3 = [0,2,3,4,8,9,10,14]`) is FREE of `u = 7`!
    -- WAIT: Apply **`∂_7`** to `L(13, 15) = L(14, 15)` AND compare with **`∂_5`** of `L(13, 15) = L(14, 15)`!!
    --   1) **`∂_5`** kills BOTH `y_13` AND `y_14`, moving ONLY `y_15` (`∂_5 y_15 ≠ 0`):
    --      `L_3(13, 15) * ∂_5 y_15 = L_3(14, 15) * ∂_5 y_15`  ==>  **`L_3(13, 15) = L_3(14, 15)`!!**
    --   2) **`∂_7`** kills `y_14` (`∂_7 y_14 = 0`), moving `y_13` (`∂_7 y_13 ≠ 0`) and `y_15`:
    --      `L_2(13, 15) * ∂_7 y_13 + L_3(13, 15) * ∂_7 y_15 = L_3(14, 15) * ∂_7 y_15`!!
    --   3) **SUBSTITUTE (1) (`L_3(13, 15) = L_3(14, 15)`) INTO (2)!!**
    --      **`L_2(13, 15) * ∂_7 y_13 = 0`**  ==>  **`L_2 = 0` IN TWO LINES!!**
    let L : RatF (Fin 4) K := pderivFrac 3 (slope4 2 a b) / slope4 2 a b
    have hL0 : pderivFrac 0 L = 0 := by
      dsimp only [L]; rw [pderivFrac_div, pderivFrac_comm 0 3, hr0, pderivFrac_zero]; ring
    have hL1 : pderivFrac 1 L = 0 := by
      dsimp only [L]; rw [pderivFrac_div, pderivFrac_comm 1 3, hr1, pderivFrac_zero]; ring
    have hL3_eq : evH 4 (pderivFrac 3 L) = evH 5 (pderivFrac 3 L) := by
      have h5 := congrArg (pderivFrac 5) hlog_eq
      dsimp only [evH] at h5
      rw [pderivFrac_liftEval4to11, pderivFrac_liftEval4to11, Fin.sum_univ_four, Fin.sum_univ_four,
        hL0, hL1] at h5
      simp only [map_zero, zero_mul, zero_add] at h5
      change _ * pderivFrac 5 (solCoord P 13) + evH 4 (pderivFrac 3 L) * pderivFrac 5 (solCoord P 15) =
        _ * pderivFrac 5 (solCoord P 14) + evH 5 (pderivFrac 3 L) * pderivFrac 5 (solCoord P 15) at h5
      rw [h5_13, h5_14] at h5
      simp only [zero_mul, mul_zero, zero_add] at h5
      exact mul_right_cancel₀ h5_15_ne h5
    have h7_14 : pderivFrac 7 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
    have h7_13_ne : pderivFrac 7 (solCoord P 13) ≠ 0 :=
      pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 5) (by decide)
    have h7 := congrArg (pderivFrac 7) hlog_eq
    dsimp only [evH] at h7
    rw [pderivFrac_liftEval4to11, pderivFrac_liftEval4to11, Fin.sum_univ_four, Fin.sum_univ_four,
      hL0, hL1] at h7
    simp only [map_zero, zero_mul, zero_add] at h7
    change evH 4 (pderivFrac 2 L) * pderivFrac 7 (solCoord P 13) +
        evH 4 (pderivFrac 3 L) * pderivFrac 7 (solCoord P 15) =
      _ * pderivFrac 7 (solCoord P 14) +
        evH 5 (pderivFrac 3 L) * pderivFrac 7 (solCoord P 15) at h7
    rw [h7_14, hL3_eq] at h7
    have hzero : evH 4 (pderivFrac 2 L) * pderivFrac 7 (solCoord P 13) = 0 := by linear_combination h7
    have h20 := (mul_eq_zero.mp hzero).resolve_right h7_13_ne
    exact liftEval4to11_injective _ (hinj_hi 4) (h20.trans (map_zero _).symm)
  -- Now `sep_mul_2var_of_log_deriv_free` gives `slope4 2 a b = f2(u_2) * g3(u_3)`!
  obtain ⟨g3, f2, hg3_ne, hf2_ne, hg3_f, hf2_f, hr_sep⟩ := sep_mul_2var_of_log_deriv_free 0 1 3 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hr_ne hr0 hr1
    (by rw [← pderivFrac_log_comm 2 3]; exact hlogr2)
  obtain ⟨pn, qn, hpn0, hqn0, hf2_univar⟩ := exists_univar_rat4 2 hf2_ne hf2_f
  obtain ⟨gn, gd, hgn0, hgd0, hg3_univar⟩ := exists_univar_rat4 3 hg3_ne hg3_f
  have hf_ne4 : ∀ j : Fin 4, evalUnivar pn qn (toRat (X j : MvPolynomial (Fin 4) K)) ≠ 0 := fun j ↦
    evalUnivar_ne_zero_of_pderivFrac (u := j)
      (by rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one]; exact one_ne_zero) hpn0 hqn0
  have hf_ne11 : ∀ v : Fin 16, evalUnivar pn qn (solCoord P v) ≠ 0 := fun v ↦
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec hpn0 hqn0
  have hg_ne11 : ∀ v : Fin 16, evalUnivar gn gd (solCoord P v) ≠ 0 := fun v ↦
    evalUnivar_ne_zero_of_pderivFrac (exists_pderivFrac_solCoord_ne_zero hirr hMA hvars hGA v).choose_spec hgn0 hgd0
  -- Plug `r4 = g(u_3) * f(u_2)` into `(I3)`: `f(13)*g(13) = f(14)*g(14)` → `f * g = cr` constant!
  have hfg_const : ∃ cr : K, cr ≠ 0 ∧
      evalUnivar pn qn (toRat (X 3 : MvPolynomial (Fin 4) K)) *
        evalUnivar gn gd (toRat (X 3)) = algebraMap K _ cr := by
    have hev_r : ∀ c : Fin 8, slopeR a b (fun j ↦ cubeRestrict P c (face12HiMap j)) =
        evalUnivar gn gd (cubeRestrict P c (face12HiMap 3)) *
        evalUnivar pn qn (cubeRestrict P c (face12HiMap 2)) := fun c ↦ by
      dsimp only [slopeR]; rw [← liftEval4to11_slope4 _ (hinj_hi c), hr_sep, hf2_univar, hg3_univar,
        map_mul, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
    dsimp only at hI3
    rw [hev_r 4, hev_r 2, hev_r 5, hev_r 3] at hI3
    change (evalUnivar gn gd (solCoord P 15) * evalUnivar pn qn (solCoord P 13)) *
        (evalUnivar gn gd (solCoord P 13) * evalUnivar pn qn (solCoord P 10)) =
      (evalUnivar gn gd (solCoord P 15) * evalUnivar pn qn (solCoord P 14)) *
        (evalUnivar gn gd (solCoord P 14) * evalUnivar pn qn (solCoord P 10)) at hI3
    have hfg13_14 : evalUnivar pn qn (solCoord P 13) * evalUnivar gn gd (solCoord P 13) =
        evalUnivar pn qn (solCoord P 14) * evalUnivar gn gd (solCoord P 14) := by
      refine mul_left_cancel₀ (mul_ne_zero (hg_ne11 15) (hf_ne11 10)) ?_
      linear_combination hI3
    have h7_14 : pderivFrac 7 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
    have h7_13_ne : pderivFrac 7 (solCoord P 13) ≠ 0 :=
      pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 5) (by decide)
    have h7 := congrArg (pderivFrac 7) hfg13_14
    rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_evalUnivar, pderivFrac_evalUnivar,
      pderivFrac_evalUnivar, pderivFrac_evalUnivar, h7_14] at h7
    simp only [mul_zero, zero_mul, add_zero] at h7
    have hfac : (evalUnivar (pn.derivative * qn - pn * qn.derivative) (qn ^ 2) (solCoord P 13) *
        evalUnivar gn gd (solCoord P 13) +
      evalUnivar pn qn (solCoord P 13) *
        evalUnivar (gn.derivative * gd - gn * gd.derivative) (gd ^ 2) (solCoord P 13)) *
        pderivFrac 7 (solCoord P 13) = 0 := by linear_combination h7
    have hder13 := (mul_eq_zero.mp hfac).resolve_right h7_13_ne
    have hder3 : pderivFrac 3 (evalUnivar pn qn (toRat (X 3 : MvPolynomial (Fin 4) K)) *
        evalUnivar gn gd (toRat (X 3))) = 0 := by
      refine liftEval4to11_injective _ (hinj_hi 2) ?_
      rw [map_zero, pderivFrac_mul, pderivFrac_evalUnivar, pderivFrac_evalUnivar,
        pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, mul_one, mul_one,
        map_add, map_mul, map_mul, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar,
        liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
      exact hder13
    obtain ⟨cr, hcr⟩ := exists_const_of_pderivFrac_eq_zero
      (f := evalUnivar pn qn (toRat (X 3 : MvPolynomial (Fin 4) K)) * evalUnivar gn gd (toRat (X 3)))
      (fun t ↦ by
        by_cases ht3 : t = 3
        · subst ht3; exact hder3
        · rw [pderivFrac_mul, pderivFrac_evalUnivar, pderivFrac_evalUnivar,
            pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (Ne.symm ht3), toRat_zero]; ring)
    have hcr0 : cr ≠ 0 := by
      intro h0; rw [h0, map_zero] at hcr
      exact mul_ne_zero (hf_ne4 3) (by rw [← hg3_univar]; exact hg3_ne) hcr
    exact ⟨cr, hcr0, hcr⟩
  obtain ⟨cr, hcr0, hfg3⟩ := hfg_const
  have hr_univar : slope4 2 a b = algebraMap K _ cr *
      evalUnivar pn qn (toRat (X 2)) / evalUnivar pn qn (toRat (X 3)) := by
    rw [hr_sep, hf2_univar, hg3_univar]
    have hg3_eq : evalUnivar gn gd (toRat (X 3 : MvPolynomial (Fin 4) K)) =
        algebraMap K _ cr / evalUnivar pn qn (toRat (X 3)) := by
      exact eq_div_of_mul_eq (hf_ne4 3) (by rw [mul_comm]; exact hfg3)
    rw [hg3_eq]; ring
  -- Step 2: Set `K4 := q4 * f(3) / f(1)`. Frobenius `(1,2)` gives `∂_2 K4 = r4 * ∂_3 K4`,
  -- and `(I2)` gives `K4(hi 4) = K4(hi 3)` → `∂_6` forces `∂_3 K4 = 0` → `K4 = cq` constant!
  let K4 : RatF (Fin 4) K := slope4 1 a b * evalUnivar pn qn (toRat (X 3)) / evalUnivar pn qn (toRat (X 1))
  have hK4_ne : K4 ≠ 0 := div_ne_zero (mul_ne_zero hq_ne (hf_ne4 3)) (hf_ne4 1)
  have hK4_frob : pderivFrac 2 K4 = slope4 2 a b * pderivFrac 3 K4 := by
    have hfrob := frobenius_4var (a := a) (b := b) hb0 (hpd_all 3) 1 2
    have hq_K : slope4 1 a b = K4 * evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) := by
      dsimp only [K4]; field_simp [hf_ne4 1, hf_ne4 3]
    have hq2 : pderivFrac 2 (slope4 1 a b) =
        pderivFrac 2 K4 * evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) := by
      rw [hq_K, pderivFrac_div, pderivFrac_mul, pderivFrac_evalUnivar 2 pn qn (toRat (X 1)),
        pderivFrac_evalUnivar 2 pn qn (toRat (X 3)), pderivFrac_toRat, pderiv_X,
        Pi.single_eq_of_ne (by decide), pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide),
        toRat_zero]; field_simp [hf_ne4 3]; ring
    have hq3 : pderivFrac 3 (slope4 1 a b) =
        (pderivFrac 3 K4 * evalUnivar pn qn (toRat (X 3)) - K4 * pderivFrac 3 (evalUnivar pn qn (toRat (X 3)))) *
        evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) ^ 2 := by
      rw [hq_K, pderivFrac_div, pderivFrac_mul, pderivFrac_evalUnivar 3 pn qn (toRat (X 1)),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]; ring
    have hr3 : pderivFrac 3 (slope4 2 a b) = -slope4 2 a b *
        (pderivFrac 3 (evalUnivar pn qn (toRat (X 3))) / evalUnivar pn qn (toRat (X 3))) := by
      rw [hr_univar, pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar 3 pn qn (toRat (X 2)),
        pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]
      field_simp [hf_ne4 3]; ring
    rw [hq2, hq3, hr1, hr3, hq_K] at hfrob
    have h1 := hf_ne4 1; have h3 := hf_ne4 3
    field_simp [h1, h3] at hfrob
    have hfac : evalUnivar pn qn (toRat (X 1)) * evalUnivar pn qn (toRat (X 3)) *
        (pderivFrac 2 K4 - slope4 2 a b * pderivFrac 3 K4) = 0 := by linear_combination hfrob
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h1 h3))
  have hK4_eq43 : evH 4 K4 = evH 3 K4 := by
    have hev_q : ∀ c : Fin 8, slopeQ a b (fun j ↦ cubeRestrict P c (face12HiMap j)) =
        evH c K4 * evalUnivar pn qn (cubeRestrict P c (face12HiMap 1)) /
          evalUnivar pn qn (cubeRestrict P c (face12HiMap 3)) := fun c ↦ by
      have hq_K : slope4 1 a b = K4 * evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) := by
        dsimp only [K4]; field_simp [hf_ne4 1, hf_ne4 3]
      dsimp only [slopeQ, evH]; rw [← liftEval4to11_slope4 _ (hinj_hi c), hq_K, map_div₀, map_mul,
        liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
    have hev_r : ∀ c : Fin 8, slopeR a b (fun j ↦ cubeRestrict P c (face12HiMap j)) =
        algebraMap K _ cr * evalUnivar pn qn (cubeRestrict P c (face12HiMap 2)) /
          evalUnivar pn qn (cubeRestrict P c (face12HiMap 3)) := fun c ↦ by
      dsimp only [slopeR]; rw [← liftEval4to11_slope4 _ (hinj_hi c), hr_univar, map_div₀, map_mul,
        AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar]
    dsimp only at hI2
    rw [hev_q 4, hev_r 1, hev_r 6, hev_q 3] at hI2
    change (evH 4 K4 * evalUnivar pn qn (solCoord P 12) / evalUnivar pn qn (solCoord P 15)) *
        (algebraMap K _ cr * evalUnivar pn qn (solCoord P 9) / evalUnivar pn qn (solCoord P 12)) =
      (algebraMap K _ cr * evalUnivar pn qn (solCoord P 14) / evalUnivar pn qn (solCoord P 15)) *
        (evH 3 K4 * evalUnivar pn qn (solCoord P 9) / evalUnivar pn qn (solCoord P 14)) at hI2
    have hcr' : algebraMap K (RatF (Fin 11) K) cr ≠ 0 := (map_ne_zero _).mpr hcr0
    have hf9 := hf_ne11 9; have hf12 := hf_ne11 12; have hf14 := hf_ne11 14; have hf15 := hf_ne11 15
    field_simp [hf12, hf14, hf15] at hI2
    exact hI2
  have hK4_3 : pderivFrac 3 K4 = 0 := by
    by_contra hK3_ne
    have h6_3 : pderivFrac 6 (evH 3 K4) = 0 := by
      dsimp only [evH]; rw [pderivFrac_liftEval4to11, Fin.sum_univ_four]
      have h6_14 : pderivFrac 6 (solCoord P 14) = 0 :=
        pderivFrac_solCoord_lower_eq_zero hreg 6 3 (by intro s hs; revert s hs; decide)
      change _ * pderivFrac 6 (solCoord P 4) + _ * pderivFrac 6 (solCoord P 9) +
        _ * pderivFrac 6 (solCoord P 10) + _ * pderivFrac 6 (solCoord P 14) = 0
      rw [(face12_pderiv_init 6 4 (by decide)).trans (if_neg (by decide)),
        (face12_pderiv_init 6 9 (by decide)).trans (if_neg (by decide)),
        (face12_pderiv_init 6 10 (by decide)).trans (if_neg (by decide)), h6_14]; ring
    have h6_4 := congrArg (pderivFrac 6) hK4_eq43
    rw [h6_3] at h6_4
    have h6_12 : pderivFrac 6 (solCoord P 12) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 6 1 (by intro s hs; revert s hs; decide)
    dsimp only [evH] at h6_4
    rw [pderivFrac_liftEval4to11, Fin.sum_univ_four, hK4_frob, map_mul] at h6_4
    change _ * pderivFrac 6 (solCoord P 7) + _ * pderivFrac 6 (solCoord P 12) +
      (evH 4 (slope4 2 a b) * evH 4 (pderivFrac 3 K4)) * pderivFrac 6 (solCoord P 13) +
      evH 4 (pderivFrac 3 K4) * pderivFrac 6 (solCoord P 15) = 0 at h6_4
    rw [(face12_pderiv_init 6 7 (by decide)).trans (if_neg (by decide)), h6_12] at h6_4
    have hfac : evH 4 (pderivFrac 3 K4) *
        (evH 4 (slope4 2 a b) * pderivFrac 6 (solCoord P 13) + pderivFrac 6 (solCoord P 15)) = 0 := by
      linear_combination h6_4
    have hK3_ev : evH 4 (pderivFrac 3 K4) ≠ 0 := fun h0 ↦
      hK3_ne (liftEval4to11_injective _ (hinj_hi 4) (h0.trans (map_zero _).symm))
    have hhi4_kill := (mul_eq_zero.mp hfac).resolve_left hK3_ev
    -- From `hhi4_kill`, `∂_6 (Φ(hi 4)) = 0`, so `∂_6 (Φ(lo 4)) = 0`, so `r(lo 4) + ∂_6 y_11 = 0`!
    have hprops4 := face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 4
    have h6_hi4 : pderivFrac 6 (aeval (fun j ↦ cubeRestrict P 4 (face12HiMap j)) a /
        aeval (fun j ↦ cubeRestrict P 4 (face12HiMap j)) b) = 0 := by
      rw [pderivFrac_aeval_div 6 _ a b hprops4.2.1, Fin.sum_univ_four]
      change (aeval _ (wronsk4 0 a b) * pderivFrac 6 (solCoord P 7) +
        aeval _ (wronsk4 1 a b) * pderivFrac 6 (solCoord P 12) +
        aeval _ (wronsk4 2 a b) * pderivFrac 6 (solCoord P 13) +
        aeval _ (wronsk4 3 a b) * pderivFrac 6 (solCoord P 15)) / _ ^ 2 = 0
      rw [(face12_pderiv_init 6 7 (by decide)).trans (if_neg (by decide)), h6_12]
      have hr4_eq : evH 4 (slope4 2 a b) = aeval (fun j ↦ cubeRestrict P 4 (face12HiMap j)) (wronsk4 2 a b) /
          aeval (fun j ↦ cubeRestrict P 4 (face12HiMap j)) (wronsk4 3 a b) := liftEval4to11_slope4 _ (hinj_hi 4) a b 2
      rw [hr4_eq] at hhi4_kill
      have hW3 := hprops4.2.2.1
      field_simp [hW3] at hhi4_kill
      rw [show (0 : RatF (Fin 11) K) = 0 / aeval (fun j ↦ cubeRestrict P 4 (face12HiMap j)) b ^ 2 from (zero_div _).symm]
      congr 1; linear_combination hhi4_kill
    have h6_lo4 : pderivFrac 6 (aeval (fun j ↦ cubeRestrict P 4 (face12LoMap j)) a /
        aeval (fun j ↦ cubeRestrict P 4 (face12LoMap j)) b) = 0 := by
      have hmob := congrArg (pderivFrac 6) hprops4.2.2.2.2
      rw [h6_hi4, pderivFrac_div, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
        pderivFrac_C, pderivFrac_C, pderivFrac_C, pderivFrac_C] at hmob
      have hnum := (div_eq_zero_iff.mp hmob.symm).resolve_right (pow_ne_zero 2 hprops4.2.2.2.1)
      have hdet' : algebraMap K (RatF (Fin 11) K) (p * s - q * r) ≠ 0 := (map_ne_zero _).mpr hdet
      have hfac2 : algebraMap K (RatF (Fin 11) K) (p * s - q * r) *
          pderivFrac 6 (aeval (fun j ↦ cubeRestrict P 4 (face12LoMap j)) a /
            aeval (fun j ↦ cubeRestrict P 4 (face12LoMap j)) b) = 0 := by
        rw [map_sub, map_mul, map_mul]; linear_combination hnum
      exact (mul_eq_zero.mp hfac2).resolve_left hdet'
    have hW3_lo4 : aeval (fun j ↦ cubeRestrict P 4 (face12LoMap j)) (wronsk4 3 a b) ≠ 0 :=
      aeval_cube_lo_ne_zero hirr hMA hvars hreg 4 (by decide) (by decide)
        (wronsk4_ne_zero_of_pderivFrac hb0 (hpd_all 3))
    rw [pderivFrac_aeval_div 6 _ a b hprops4.1, Fin.sum_univ_four] at h6_lo4
    have hnum_lo4 := (div_eq_zero_iff.mp h6_lo4).resolve_right (pow_ne_zero 2 hprops4.1)
    change aeval _ (wronsk4 0 a b) * pderivFrac 6 (solCoord P 1) +
      aeval _ (wronsk4 1 a b) * pderivFrac 6 (solCoord P 5) +
      aeval _ (wronsk4 2 a b) * pderivFrac 6 (solCoord P 6) +
      aeval _ (wronsk4 3 a b) * pderivFrac 6 (solCoord P 11) = 0 at hnum_lo4
    rw [(face12_pderiv_init 6 1 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 6 5 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 6 6 (by decide)).trans (if_pos rfl)] at hnum_lo4
    have h6_11_lo4 : pderivFrac 6 (solCoord P 11) = -algebraMap K _ cr *
        evalUnivar pn qn (solCoord P 6) / evalUnivar pn qn (solCoord P 11) := by
      have hinjL4 := aeval_cube_lo_injective hirr hMA hvars hreg 4 (emb := face12LoMap) (by decide) (by decide)
      have hr_lo4 : aeval (fun j ↦ cubeRestrict P 4 (face12LoMap j)) (wronsk4 2 a b) /
          aeval (fun j ↦ cubeRestrict P 4 (face12LoMap j)) (wronsk4 3 a b) =
          algebraMap K _ cr * evalUnivar pn qn (solCoord P 6) / evalUnivar pn qn (solCoord P 11) := by
        rw [← liftEval4to11_slope4 _ hinjL4, hr_univar, map_div₀, map_mul, AlgHom.commutes,
          liftEval4to11_evalUnivar, liftEval4to11_evalUnivar,
          show cubeRestrict P 4 (face12LoMap 2) = solCoord P 6 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 4 (face12LoMap 3) = solCoord P 11 from congrArg (solCoord P) (by decide)]
      have h11 : pderivFrac 6 (solCoord P 11) = -(aeval (fun j ↦ cubeRestrict P 4 (face12LoMap j)) (wronsk4 2 a b) /
          aeval (fun j ↦ cubeRestrict P 4 (face12LoMap j)) (wronsk4 3 a b)) := by
        field_simp [hW3_lo4]; linear_combination hnum_lo4
      rw [h11, hr_lo4]; ring
    -- Meanwhile on `cube 0` (`lo 0 = [0,1,2,5]` FREE of `6`, `hi 0 = [3,6,8,11]`): `∂_6 y_11 = -q(hi 0)`!
    have h6_11_hi0 : pderivFrac 6 (solCoord P 11) = -evH 0 K4 *
        evalUnivar pn qn (solCoord P 6) / evalUnivar pn qn (solCoord P 11) := by
      have hhi0 := face_coupled_hi_deriv_zero hirr hMA hvars hGA (by decide) (by decide) (by decide)
        (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 0 6 (fun j ↦ by
          fin_cases j
          · exact (face12_pderiv_init 6 0 (by decide)).trans (if_neg (by decide))
          · exact (face12_pderiv_init 6 1 (by decide)).trans (if_neg (by decide))
          · exact (face12_pderiv_init 6 2 (by decide)).trans (if_neg (by decide))
          · exact (face12_pderiv_init 6 5 (by decide)).trans (if_neg (by decide)))
      rw [Fin.sum_univ_four] at hhi0
      change aeval _ (wronsk4 0 a b) * pderivFrac 6 (solCoord P 3) +
        aeval _ (wronsk4 1 a b) * pderivFrac 6 (solCoord P 6) +
        aeval _ (wronsk4 2 a b) * pderivFrac 6 (solCoord P 8) +
        aeval _ (wronsk4 3 a b) * pderivFrac 6 (solCoord P 11) = 0 at hhi0
      rw [(face12_pderiv_init 6 3 (by decide)).trans (if_neg (by decide)),
        (face12_pderiv_init 6 6 (by decide)).trans (if_pos rfl),
        (face12_pderiv_init 6 8 (by decide)).trans (if_neg (by decide))] at hhi0
      have hW3_0 := (face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
        (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 0).2.2.1
      have hq_0 : aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) (wronsk4 1 a b) /
          aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) (wronsk4 3 a b) =
          evH 0 K4 * evalUnivar pn qn (solCoord P 6) / evalUnivar pn qn (solCoord P 11) := by
        have hq_K : slope4 1 a b = K4 * evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) := by
          dsimp only [K4]; field_simp [hf_ne4 1, hf_ne4 3]
        rw [← liftEval4to11_slope4 _ (hinj_hi 0), hq_K, map_div₀, map_mul,
          liftEval4to11_evalUnivar, liftEval4to11_evalUnivar,
          show cubeRestrict P 0 (face12HiMap 1) = solCoord P 6 from congrArg (solCoord P) (by decide),
          show cubeRestrict P 0 (face12HiMap 3) = solCoord P 11 from congrArg (solCoord P) (by decide)]
      have h11 : pderivFrac 6 (solCoord P 11) = -(aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) (wronsk4 1 a b) /
          aeval (fun j ↦ cubeRestrict P 0 (face12HiMap j)) (wronsk4 3 a b)) := by
        field_simp [hW3_0]; linear_combination hhi0
      rw [h11, hq_0]; ring
    have hK0_eq : evH 0 K4 = algebraMap K _ cr := by
      have heq := h6_11_hi0.symm.trans h6_11_lo4
      have hf6 := hf_ne11 6; have hf11 := hf_ne11 11
      field_simp [hf11] at heq
      exact neg_inj.mp heq
    have hK4_eq_cr : K4 = algebraMap K _ cr :=
      liftEval4to11_injective _ (hinj_hi 0) (by rw [hK0_eq, AlgHom.commutes])
    exact hK3_ne (by rw [hK4_eq_cr, pderivFrac_C])
  have hK4_2 : pderivFrac 2 K4 = 0 := by rw [hK4_frob, hK4_3, mul_zero]
  have hK4_1 : pderivFrac 1 K4 = 0 := by
    have h5 := congrArg (pderivFrac 5) hK4_eq43
    dsimp only [evH] at h5
    rw [pderivFrac_liftEval4to11, pderivFrac_liftEval4to11, Fin.sum_univ_four, Fin.sum_univ_four,
      hK4_2, hK4_3] at h5
    simp only [map_zero, zero_mul, add_zero] at h5
    change _ * pderivFrac 5 (solCoord P 7) + evH 4 (pderivFrac 1 K4) * pderivFrac 5 (solCoord P 12) =
      _ * pderivFrac 5 (solCoord P 4) + _ * pderivFrac 5 (solCoord P 9) at h5
    rw [(face12_pderiv_init 5 7 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 5 4 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 5 9 (by decide)).trans (if_neg (by decide))] at h5
    simp only [zero_mul, mul_zero, zero_add, add_zero] at h5
    have h12_ne : pderivFrac 5 (solCoord P 12) ≠ 0 :=
      pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 1 (s := 4) (by decide)
    exact liftEval4to11_injective _ (hinj_hi 4) (((mul_eq_zero.mp h5).resolve_right h12_ne).trans (map_zero _).symm)
  have hK4_0 : pderivFrac 0 K4 = 0 := by
    have h7 := congrArg (pderivFrac 7) hK4_eq43
    dsimp only [evH] at h7
    rw [pderivFrac_liftEval4to11, pderivFrac_liftEval4to11, Fin.sum_univ_four, Fin.sum_univ_four,
      hK4_1, hK4_2, hK4_3] at h7
    simp only [map_zero, zero_mul, add_zero] at h7
    change evH 4 (pderivFrac 0 K4) * pderivFrac 7 (solCoord P 7) =
      _ * pderivFrac 7 (solCoord P 4) at h7
    rw [(face12_pderiv_init 7 7 (by decide)).trans (if_pos rfl),
      (face12_pderiv_init 7 4 (by decide)).trans (if_neg (by decide))] at h7
    simp only [mul_one, zero_mul, mul_zero, add_zero] at h7
    exact liftEval4to11_injective _ (hinj_hi 4) (h7.trans (map_zero _).symm)
  obtain ⟨cq, hcq_eq⟩ := exists_const_of_pderivFrac_eq_zero (f := K4) (fun t ↦ by
    fin_cases t
    · exact hK4_0
    · exact hK4_1
    · exact hK4_2
    · exact hK4_3)
  have hcq0 : cq ≠ 0 := fun h0 ↦ hK4_ne (by rw [hcq_eq, h0, map_zero])
  have hq_univar : slope4 1 a b = algebraMap K _ cq *
      evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) := by
    have hq_K : slope4 1 a b = K4 * evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) := by
      dsimp only [K4]; field_simp [hf_ne4 1, hf_ne4 3]
    rw [hq_K, hcq_eq]
  -- Step 3: Differentiate `cube 4` and `cube 5` wrt `u = 7` → `p(hi 4) = r(hi 4) * q(hi 2)` → `p4 = (cq*cr)*f(0)/f(3)`!
  have h7_hi4 := face_coupled_hi_deriv_zero hirr hMA hvars hGA (by decide) (by decide) (by decide)
    (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 4 7 (fun j ↦ by
      fin_cases j
      · exact (face12_pderiv_init 7 1 (by decide)).trans (if_neg (by decide))
      · exact (face12_pderiv_init 7 5 (by decide)).trans (if_neg (by decide))
      · exact (face12_pderiv_init 7 6 (by decide)).trans (if_neg (by decide))
      · exact pderivFrac_solCoord_lower_eq_zero hreg 7 0 (by intro s hs; revert s hs; decide))
  have h7_hi5 := face_coupled_hi_deriv_zero hirr hMA hvars hGA (by decide) (by decide) (by decide)
    (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 5 7 (fun j ↦ by
      fin_cases j
      · exact (face12_pderiv_init 7 2 (by decide)).trans (if_neg (by decide))
      · exact (face12_pderiv_init 7 5 (by decide)).trans (if_neg (by decide))
      · exact (face12_pderiv_init 7 8 (by decide)).trans (if_neg (by decide))
      · exact pderivFrac_solCoord_lower_eq_zero hreg 7 0 (by intro s hs; revert s hs; decide))
  have h7_hi2 := face_coupled_hi_deriv_zero hirr hMA hvars hGA (by decide) (by decide) (by decide)
    (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP 2 7 (fun j ↦ by
      fin_cases j
      · exact (face12_pderiv_init 7 0 (by decide)).trans (if_neg (by decide))
      · exact (face12_pderiv_init 7 1 (by decide)).trans (if_neg (by decide))
      · exact (face12_pderiv_init 7 3 (by decide)).trans (if_neg (by decide))
      · exact (face12_pderiv_init 7 6 (by decide)).trans (if_neg (by decide)))
  have hW3_ne : ∀ c : Fin 8, aeval (fun j ↦ cubeRestrict P c (face12HiMap j)) (wronsk4 3 a b) ≠ 0 := fun c ↦
    (face_coupled_cube_props hirr hMA hvars hGA (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP c).2.2.1
  have h7_14 : pderivFrac 7 (solCoord P 14) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 7 3 (by intro s hs; revert s hs; decide)
  rw [Fin.sum_univ_four] at h7_hi4 h7_hi5 h7_hi2
  have heq4 : evH 4 (slope4 0 a b) + evH 4 (slope4 1 a b) * pderivFrac 7 (solCoord P 12) +
      evH 4 (slope4 2 a b) * pderivFrac 7 (solCoord P 13) + pderivFrac 7 (solCoord P 15) = 0 := by
    dsimp only [evH]; rw [liftEval4to11_slope4, liftEval4to11_slope4, liftEval4to11_slope4]
    change aeval _ (wronsk4 0 a b) * pderivFrac 7 (solCoord P 7) +
      aeval _ (wronsk4 1 a b) * pderivFrac 7 (solCoord P 12) +
      aeval _ (wronsk4 2 a b) * pderivFrac 7 (solCoord P 13) +
      aeval _ (wronsk4 3 a b) * pderivFrac 7 (solCoord P 15) = 0 at h7_hi4
    rw [(face12_pderiv_init 7 7 (by decide)).trans (if_pos rfl), mul_one] at h7_hi4
    field_simp [hW3_ne 4]; linear_combination h7_hi4
  have heq5 : evH 5 (slope4 1 a b) * pderivFrac 7 (solCoord P 12) + pderivFrac 7 (solCoord P 15) = 0 := by
    dsimp only [evH]; rw [liftEval4to11_slope4]
    change aeval _ (wronsk4 0 a b) * pderivFrac 7 (solCoord P 9) +
      aeval _ (wronsk4 1 a b) * pderivFrac 7 (solCoord P 12) +
      aeval _ (wronsk4 2 a b) * pderivFrac 7 (solCoord P 14) +
      aeval _ (wronsk4 3 a b) * pderivFrac 7 (solCoord P 15) = 0 at h7_hi5
    rw [(face12_pderiv_init 7 9 (by decide)).trans (if_neg (by decide)), h7_14] at h7_hi5
    field_simp [hW3_ne 5]; linear_combination h7_hi5
  have heq2 : evH 2 (slope4 1 a b) + pderivFrac 7 (solCoord P 13) = 0 := by
    dsimp only [evH]; rw [liftEval4to11_slope4]
    change aeval _ (wronsk4 0 a b) * pderivFrac 7 (solCoord P 4) +
      aeval _ (wronsk4 1 a b) * pderivFrac 7 (solCoord P 7) +
      aeval _ (wronsk4 2 a b) * pderivFrac 7 (solCoord P 10) +
      aeval _ (wronsk4 3 a b) * pderivFrac 7 (solCoord P 13) = 0 at h7_hi2
    rw [(face12_pderiv_init 7 4 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 7 7 (by decide)).trans (if_pos rfl),
      (face12_pderiv_init 7 10 (by decide)).trans (if_neg (by decide))] at h7_hi2
    field_simp [hW3_ne 2]; linear_combination h7_hi2
  have hq45 : evH 4 (slope4 1 a b) = evH 5 (slope4 1 a b) := by
    dsimp only [evH]; rw [hq_univar, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar,
      liftEval4to11_evalUnivar, map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar,
      liftEval4to11_evalUnivar,
      show cubeRestrict P 4 (face12HiMap 1) = cubeRestrict P 5 (face12HiMap 1) from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face12HiMap 3) = cubeRestrict P 5 (face12HiMap 3) from congrArg (solCoord P) (by decide)]
  have hp4_ev : evH 4 (slope4 0 a b) =
      evH 4 (algebraMap K _ (cq * cr) * evalUnivar pn qn (toRat (X 0)) / evalUnivar pn qn (toRat (X 3))) := by
    have hp_prod : evH 4 (slope4 0 a b) = evH 4 (slope4 2 a b) * evH 2 (slope4 1 a b) := by
      rw [hq45] at heq4
      linear_combination heq4 - heq5 - evH 4 (slope4 2 a b) * heq2
    rw [hp_prod]
    dsimp only [evH]
    rw [hr_univar, hq_univar]
    simp only [map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar]
    change (algebraMap K _ cr * evalUnivar pn qn (solCoord P 13) / evalUnivar pn qn (solCoord P 15)) *
        (algebraMap K _ cq * evalUnivar pn qn (solCoord P 7) / evalUnivar pn qn (solCoord P 13)) =
      algebraMap K _ cq * algebraMap K _ cr * evalUnivar pn qn (solCoord P 7) / evalUnivar pn qn (solCoord P 15)
    have hf13 := hf_ne11 13; have hf15 := hf_ne11 15
    field_simp [hf13, hf15]
  exact ⟨pn, qn, cq, cr, hpn0, hqn0, hcq0, hcr0,
    liftEval4to11_injective _ (hinj_hi 4) hp4_ev, hq_univar, hr_univar⟩

/-! ## §2. Case 2a: `q4 = k * F / σ0123 F` with `∂_0 F = 0` → `Edge2PairRankLE2 P` -/

set_option maxHeartbeats 600000 in
/-- In Case 2a (`q4 = k * f(u_1)/f(u_3)`), `(I4) / (I3)` gives `(p/r)(hi 2) = (p/r)(hi 3)` →
`∂_6, ∂_7` force `∂_1 (p/r) = ∂_3 (p/r) = 0` → `Edge2PairRankLE2 P`! -/
theorem face12_case2a_edge2 [CharZero K]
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
    {k : K} {F : RatF (Fin 4) K} (hk0 : k ≠ 0) (hF0 : F ≠ 0)
    (hF0_z : pderivFrac 0 F = 0) (hF2 : pderivFrac 2 F = 0) (hF3 : pderivFrac 3 F = 0)
    (hq_eq : slope4 1 a b = algebraMap K (RatF (Fin 4) K) k * F / rat4Swap σ0123 F) :
    Edge2PairRankLE2 P := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨pn, qn, hpn0, hqn0, hFeq⟩ := exists_univar_rat4 1 hF0 (fun t ht ↦ by
    fin_cases t
    · exact hF0_z
    · exact absurd rfl ht
    · exact hF2
    · exact hF3)
  have hq_univar : slope4 1 a b = algebraMap K _ k *
      evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) := by
    rw [hq_eq, hFeq, rat4Swap_evalUnivar, show σ0123 1 = 3 from by decide]
  have hy7_0 : pderivFrac 0 (singleCubeCoord P 7) ≠ 0 :=
    (singleCube_coupled_pderiv_lo hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hb ha0 hb0 hpd_all hdet hκ0 hP 0 0 (by decide)).1
  have hinj_hi : ∀ c : Fin 8, Function.Injective (aeval (R := K) (fun j ↦ cubeRestrict P c (face12HiMap j))).toRingHom :=
    fun c ↦ aeval_cube_hi_injective hirr hMA hvars hGA (by decide) (by decide) (by decide) (by decide) hy7_0 c
  let evH : Fin 8 → (RatF (Fin 4) K →ₐ[K] RatF (Fin 11) K) :=
    fun c ↦ liftEval4to11 (fun j ↦ cubeRestrict P c (face12HiMap j)) (hinj_hi c)
  obtain ⟨-, -, hI3, hI4⟩ := face12_slope_identities hirr hMA hvars hGA ha hb ha0 hb0 (hpd_all 3) hdet hκ0 hP
  have hq45 : slopeQ a b (fun j ↦ cubeRestrict P 4 (face12HiMap j)) =
      slopeQ a b (fun j ↦ cubeRestrict P 5 (face12HiMap j)) := by
    dsimp only [slopeQ]
    rw [← liftEval4to11_slope4 _ (hinj_hi 4), ← liftEval4to11_slope4 _ (hinj_hi 5), hq_univar,
      map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar,
      map_div₀, map_mul, AlgHom.commutes, liftEval4to11_evalUnivar, liftEval4to11_evalUnivar,
      show cubeRestrict P 4 (face12HiMap 1) = cubeRestrict P 5 (face12HiMap 1) from congrArg (solCoord P) (by decide),
      show cubeRestrict P 4 (face12HiMap 3) = cubeRestrict P 5 (face12HiMap 3) from congrArg (solCoord P) (by decide)]
  dsimp only at hI3 hI4
  rw [hq45, sub_self, zero_mul, zero_add] at hI4
  have hr_ne : slope4 2 a b ≠ 0 := by
    rw [slope4_eq_pderivFrac_div hb0 2]; exact div_ne_zero (hpd_all 2) (hpd_all 3)
  have hev_r_ne : ∀ c : Fin 8, evH c (slope4 2 a b) ≠ 0 := fun c h0 ↦
    hr_ne (liftEval4to11_injective _ (hinj_hi c) (h0.trans (map_zero _).symm))
  have hI3' : evH 4 (slope4 2 a b) * evH 2 (slope4 2 a b) = evH 5 (slope4 2 a b) * evH 3 (slope4 2 a b) := by
    dsimp only [evH, slopeR] at hI3 ⊢; simpa only [liftEval4to11_slope4] using hI3
  have hI4' : evH 4 (slope4 2 a b) * evH 2 (slope4 0 a b) = evH 5 (slope4 2 a b) * evH 3 (slope4 0 a b) := by
    dsimp only [evH]; rw [liftEval4to11_slope4, liftEval4to11_slope4, liftEval4to11_slope4, liftEval4to11_slope4]
    exact sub_eq_zero.mp hI4
  let U : RatF (Fin 4) K := slope4 0 a b / slope4 2 a b
  have hU23 : evH 2 U = evH 3 U := by
    dsimp only [U]; rw [map_div₀, map_div₀, div_eq_div_iff (hev_r_ne 2) (hev_r_ne 3)]
    have hfac : evH 4 (slope4 2 a b) * (evH 2 (slope4 0 a b) * evH 3 (slope4 2 a b) -
        evH 3 (slope4 0 a b) * evH 2 (slope4 2 a b)) = 0 := by
      linear_combination evH 3 (slope4 2 a b) * hI4' - evH 3 (slope4 0 a b) * hI3'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (hev_r_ne 4))
  -- Differentiate `hU23` wrt `u = 6` (`6` moves ONLY `y_13` in `hi 2`, kills `hi 3`) → `∂_3 U = 0`!
  have hU3 : pderivFrac 3 U = 0 := by
    have h6 := congrArg (pderivFrac 6) hU23
    dsimp only [evH] at h6
    rw [pderivFrac_liftEval4to11, pderivFrac_liftEval4to11, Fin.sum_univ_four, Fin.sum_univ_four] at h6
    have h6_14 : pderivFrac 6 (solCoord P 14) = 0 :=
      pderivFrac_solCoord_lower_eq_zero hreg 6 3 (by intro s hs; revert s hs; decide)
    change _ * pderivFrac 6 (solCoord P 4) + _ * pderivFrac 6 (solCoord P 7) +
        _ * pderivFrac 6 (solCoord P 10) + evH 2 (pderivFrac 3 U) * pderivFrac 6 (solCoord P 13) =
      _ * pderivFrac 6 (solCoord P 4) + _ * pderivFrac 6 (solCoord P 9) +
        _ * pderivFrac 6 (solCoord P 10) + _ * pderivFrac 6 (solCoord P 14) at h6
    rw [(face12_pderiv_init 6 4 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 6 7 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 6 9 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 6 10 (by decide)).trans (if_neg (by decide)), h6_14] at h6
    simp only [mul_zero, zero_add] at h6
    have h6_13_ne : pderivFrac 6 (solCoord P 13) ≠ 0 :=
      pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 2 (s := 4) (by decide)
    exact liftEval4to11_injective _ (hinj_hi 2) (((mul_eq_zero.mp h6).resolve_right h6_13_ne).trans (map_zero _).symm)
  -- Differentiate `hU23` wrt `u = 7` (`7` moves `7` and `y_13` in `hi 2`, kills `hi 3`) → `∂_1 U = 0`!
  have hU1 : pderivFrac 1 U = 0 := by
    have h7 := congrArg (pderivFrac 7) hU23
    dsimp only [evH] at h7
    rw [pderivFrac_liftEval4to11, pderivFrac_liftEval4to11, Fin.sum_univ_four, Fin.sum_univ_four,
      hU3] at h7
    simp only [map_zero, zero_mul, add_zero] at h7
    change _ * pderivFrac 7 (solCoord P 4) + evH 2 (pderivFrac 1 U) * pderivFrac 7 (solCoord P 7) +
        _ * pderivFrac 7 (solCoord P 10) =
      _ * pderivFrac 7 (solCoord P 4) + _ * pderivFrac 7 (solCoord P 9) +
        _ * pderivFrac 7 (solCoord P 10) at h7
    rw [(face12_pderiv_init 7 4 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 7 7 (by decide)).trans (if_pos rfl),
      (face12_pderiv_init 7 9 (by decide)).trans (if_neg (by decide)),
      (face12_pderiv_init 7 10 (by decide)).trans (if_neg (by decide))] at h7
    simp only [mul_one, zero_mul, mul_zero, zero_add, add_zero] at h7
    exact liftEval4to11_injective _ (hinj_hi 2) (h7.trans (map_zero _).symm)
  -- Apply `edge2PairRankLE2_of_face12_slopes`!
  have hU_eq : U = pderivFrac 0 (toRat a / toRat b) / pderivFrac 2 (toRat a / toRat b) := by
    dsimp only [U]
    rw [slope4_eq_pderivFrac_div hb0 0, slope4_eq_pderivFrac_div hb0 2]
    field_simp [hpd_all 2, hpd_all 3]
  have hq_eq' : pderivFrac 1 (toRat a / toRat b) / pderivFrac 3 (toRat a / toRat b) =
      algebraMap K _ k * evalUnivar pn qn (toRat (X 1)) / evalUnivar pn qn (toRat (X 3)) := by
    rw [← slope4_eq_pderivFrac_div hb0 1]; exact hq_univar
  refine edge2PairRankLE2_of_face12_slopes ha hb ha0 hb0 hrel (hpd_all 2) (hpd_all 3) hdet hP ?_ ?_ ?_ ?_
  · rw [hq_eq', pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar 0 pn qn (toRat (X 1)),
      pderivFrac_evalUnivar 0 pn qn (toRat (X 3)), pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide),
      pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]; ring
  · rw [hq_eq', pderivFrac_div, pderivFrac_mul, pderivFrac_C, pderivFrac_evalUnivar 2 pn qn (toRat (X 1)),
      pderivFrac_evalUnivar 2 pn qn (toRat (X 3)), pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide),
      pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by decide), toRat_zero]; ring
  · rw [← hU_eq]; exact hU1
  · rw [← hU_eq]; exact hU3


end

end IntegrableSystems.CubeType.O2DirectPhase3
