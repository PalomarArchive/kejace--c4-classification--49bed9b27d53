module

public import IntegrableSystems.Classification.O2DirectPhase2.Edge2PairStep3

/-!
# Phase 2 (`O2-EDGE2-PAIR`): Step 4 & Complete Direct Classification (`irrClass_of_edge2PairRankLE2`)

Completes the direct, chart-free algebraic classification of every irreducible, full-support,
multi-affine, generically agreeing 3-cube rule satisfying `Edge2PairRankLE2 P` (the 4-pencil
factorization along the direction-2 edges `{0,2}, {1,4}, {3,6}, {5,7}`).

## Proof structure (Step 4)
Starting from `P = eval4Hom Q (canA mode) (canB mode)` (`edge2_uniform_normal`) and `γ ∈ GL₂(K)`
putting `Q_can := mobPull4 Q (fun _ ↦ γ)` into Linear or Complementary Binomial form
(`edge2_can_Q_linear_or_binomial`):
1. Pull back along `(p, q, r, s) := gadj γ` (`Δ = p s - q r = gdet γ ≠ 0`), writing
   `Z c k = (p Y c k + q) / (r Y c k + s)` so `aeval (Z c) Q_can = 0`.
2. Differentiating Cubes `4, 3, 1, 6` w.r.t. `∂₉` (`x₂₄`) equates `R_rat 1 = R_rat 6`, where
   `R_rat c = (Q_can_2 / Q_can_3)(Z c) · (1 or Y c 2 / Y c 3) · ((r Y c 3 + s) / (r Y c 2 + s))²`.
   Since `∂₁₀ (R_rat 1) = 0`, we obtain a cube `c ∈ {6, 3}` and derivations `(u_y, u_K)` with
   `∂_{u_y}(K) = 0`, `∂_{u_y}(y₂) ≠ 0`, `∂_{u_K}(K) ≠ 0`, and `∂_{u_y}(R_rat c) = 0`.
3. Pure algebraic elimination of `∂_{u_y}(R_rat c) = 0` yields:
   * **Case P + Linear:** `r = 0` ⇒ `totalDegree P ≤ 1 ≤ 2` ⇒ `irrClass_of_totalDegree_le_two`.
   * **Case P + Binomial:** `2 ∈ S ↔ 3 ∈ S` is impossible; by `Symmetry.gen 2` and `revPoly`,
     `S = {0, 3}` or `S = {1, 2}` and `p = 0 ∨ r = 0` ⇒ `totalDegree P ≤ 2` ⇒ `irrClass_of_totalDegree_le_two`.
   * **Case H+ / H- + Linear:** impossible (`False`).
   * **Case H+ / H- + Binomial:** `(q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)` ⇒ `P` is a complementary
     binomial ⇒ `O2Direct.irrClass_of_complementary_binomial`.
4. **`irrClass_of_edge2PairRankLE2`**: combines `edge2_uniform_normal` with `irrClass_of_edge2_can`
   and `irrClass_iff_cubePull_const_of_irrFull`.

Dependency discipline: ZERO import of `CubeTypeO2MainProof`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open O2MainConditional O2SepIrr O2Thm5Statement O2ListLevelTwist O2ListEdgeQuad CornerReversal HomRedFactor

noncomputable section

variable {K : Type*} [Field K]

/-! ## Pure algebraic `mobPull4` inversion and `totalDegree` helpers -/

/-- Inverting a uniform `mobPull4 Q (fun _ ↦ γ)` inside `eval4Hom`:
`C (gdet γ ^ 4) * eval4Hom Q A B = eval4Hom (mobPull4 Q (fun _ ↦ γ)) A' B'` where
`A' k = C (gadj γ).1 * A k + C (gadj γ).2.1 * B k`,
`B' k = C (gadj γ).2.2.1 * A k + C (gadj γ).2.2.2 * B k`. -/
private theorem eval4Hom_mobPull4_gadj {Q : MvPolynomial (Fin 4) K}
    (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (A B : Fin 4 → MvPolynomial (Fin 8) K) (γ : K × K × K × K) :
    eval4Hom (mobPull4 Q (fun _ ↦ γ))
      (fun k ↦ C (gadj γ).1 * A k + C (gadj γ).2.1 * B k)
      (fun k ↦ C (gadj γ).2.2.1 * A k + C (gadj γ).2.2.2 * B k) =
    C (gdet γ ^ 4) * eval4Hom Q A B := by
  have h1 := eval4Hom_mobPull4 hQ
    (fun k ↦ C (gadj γ).1 * A k + C (gadj γ).2.1 * B k)
    (fun k ↦ C (gadj γ).2.2.1 * A k + C (gadj γ).2.2.2 * B k)
    (fun _ ↦ γ)
  rw [h1]
  have hA : (fun k ↦ C γ.1 * (C (gadj γ).1 * A k + C (gadj γ).2.1 * B k) +
      C γ.2.1 * (C (gadj γ).2.2.1 * A k + C (gadj γ).2.2.2 * B k)) =
      fun k ↦ C (gdet γ) * A k := by
    funext k; obtain ⟨a, b, c, d⟩ := γ
    simp only [gadj, gdet, map_sub, map_mul, map_neg]; ring
  have hB : (fun k ↦ C γ.2.2.1 * (C (gadj γ).1 * A k + C (gadj γ).2.1 * B k) +
      C γ.2.2.2 * (C (gadj γ).2.2.1 * A k + C (gadj γ).2.2.2 * B k)) =
      fun k ↦ C (gdet γ) * B k := by
    funext k; obtain ⟨a, b, c, d⟩ := γ
    simp only [gadj, gdet, map_sub, map_mul, map_neg]; ring
  rw [hA, hB, eval4Hom, eval4Hom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  have hcard : S.card + Sᶜ.card = 4 := by
    rw [Finset.card_add_card_compl]; decide
  have hpow : (C (gdet γ) : MvPolynomial (Fin 8) K) ^ S.card * (C (gdet γ)) ^ Sᶜ.card =
      C (gdet γ ^ 4) := by
    rw [← pow_add, hcard, map_pow]
  linear_combination (C (Q.coeff (∑ j ∈ S, Finsupp.single j 1)) * (∏ j ∈ S, A j) * (∏ j ∈ Sᶜ, B j)) * hpow

/-- `totalDegree` of a linear combination `C r * X i + C s * X j + C t` is `≤ 1`. -/
private theorem totalDegree_lin3_le_one (a b c : K) (i j : Fin 8) :
    (C a * X i + C b * X j + C c : MvPolynomial (Fin 8) K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])

/-- `totalDegree` of a product over a finset of `≤ 2` linear polynomials is `≤ 2`. -/
private theorem totalDegree_prod_lin_le {T : Finset (Fin 4)} (hcard : T.card ≤ 2)
    (f : Fin 4 → MvPolynomial (Fin 8) K) (hf : ∀ k ∈ T, (f k).totalDegree ≤ 1) :
    (∏ k ∈ T, f k).totalDegree ≤ 2 := by
  have h : (∏ k ∈ T, f k).totalDegree ≤ ∑ k ∈ T, (f k).totalDegree := totalDegree_finsetProd T f
  have h2 : ∑ k ∈ T, (f k).totalDegree ≤ ∑ _k ∈ T, 1 := Finset.sum_le_sum hf
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
  exact h.trans (h2.trans hcard)

/-! ## Pure algebraic Step-4 killer lemmas in `RatF (Fin 11) K` -/

/-- Helper: if `a * K + b = 0` in `RatF (Fin 11) K` with `pderivFrac u K ≠ 0`, then `a = 0 ∧ b = 0`. -/
private theorem lin_zero_of_nonconst {a b : K} {Kv : RatF (Fin 11) K} {u : Fin 11}
    (hK : pderivFrac u Kv ≠ 0) (heq : algebraMap K _ a * Kv + algebraMap K _ b = 0) :
    a = 0 ∧ b = 0 := by
  have hd := congrArg (pderivFrac u) heq
  rw [pderivFrac_add, pderivFrac_mul, pderivFrac_C, pderivFrac_C, pderivFrac_zero,
    zero_mul, zero_add, add_zero] at hd
  have ha0 : algebraMap K (RatF (Fin 11) K) a = 0 := (mul_eq_zero.mp hd).resolve_right hK
  have ha : a = 0 := (algebraMap K (RatF (Fin 11) K)).injective (by rw [ha0, map_zero])
  rw [ha, map_zero, zero_mul, zero_add] at heq
  have hb : b = 0 := (algebraMap K (RatF (Fin 11) K)).injective (by rw [heq, map_zero])
  exact ⟨ha, hb⟩

/-- Helper: if `A * y² + B = 0` in `RatF (Fin 11) K` with `∂_u A = ∂_u B = 0`, `∂_u y ≠ 0`, `y ≠ 0`,
then `A = 0 ∧ B = 0`. -/
private theorem quad_even_zero_of_nonconst [CharZero K] {A B y : RatF (Fin 11) K} {u : Fin 11}
    (hA : pderivFrac u A = 0) (hB : pderivFrac u B = 0) (hy : pderivFrac u y ≠ 0) (hy0 : y ≠ 0)
    (heq : A * y ^ 2 + B = 0) : A = 0 ∧ B = 0 := by
  have hd := congrArg (pderivFrac u) heq
  rw [pderivFrac_add, pderivFrac_mul, pow_two, pderivFrac_mul, hA, hB, pderivFrac_zero,
    zero_mul, zero_add, add_zero] at hd
  have hfac : (algebraMap K (RatF (Fin 11) K) 2 * y * pderivFrac u y) * A = 0 := by
    simp only [map_ofNat]; linear_combination hd
  have h2 : algebraMap K (RatF (Fin 11) K) (2 : K) ≠ 0 := fun h0 ↦
    (two_ne_zero (α := K)) ((algebraMap K (RatF (Fin 11) K)).injective (by rw [h0, map_zero]))
  have hA0 : A = 0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero h2 hy0) hy)
  rw [hA0, zero_mul, zero_add] at heq
  exact ⟨hA0, heq⟩

/-- **Step 4a (Case P + Linear)**: forces `r = 0`. -/
private theorem step4_kill_par_lin [CharZero K] {p q r s lam : K}
    (hΔ : p * s - q * r ≠ 0) (hlam : lam ≠ 0)
    {Kv y2 y3 : RatF (Fin 11) K} {u_y u_K : Fin 11}
    (hKy : pderivFrac u_y Kv = 0) (hy2 : pderivFrac u_y y2 ≠ 0) (hKK : pderivFrac u_K Kv ≠ 0)
    (hden2 : algebraMap K _ r * y2 + algebraMap K _ s ≠ 0)
    (hden3 : algebraMap K _ r * y3 + algebraMap K _ s ≠ 0)
    (hrel : (algebraMap K _ p * y3 + algebraMap K _ q) / (algebraMap K _ r * y3 + algebraMap K _ s) =
      -(algebraMap K _ lam) * ((algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)) + Kv)
    (hconst : pderivFrac u_y (algebraMap K _ lam *
      ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2) = 0) :
    r = 0 := by
  let Δ := p * s - q * r
  let z2 := (algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)
  let z3 := -(algebraMap K _ lam) * z2 + Kv
  -- From `M(y3) = z3`, we have `(p - r z3) * (r y3 + s) = Δ`!
  have hinv3 : (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ r * y3 + algebraMap K _ s) =
      algebraMap K _ Δ := by
    have hmul : algebraMap K _ p * y3 + algebraMap K _ q = z3 * (algebraMap K _ r * y3 + algebraMap K _ s) :=
      (div_eq_iff hden3).mp hrel
    simp only [Δ, map_sub, map_mul]
    linear_combination algebraMap K _ r * hmul
  have hp_rz3_ne : algebraMap K _ p - algebraMap K _ r * z3 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hinv3
    exact hΔ ((algebraMap K (RatF (Fin 11) K)).injective (by rw [← hinv3, map_zero]))
  -- Hence `(r y3 + s) / (r y2 + s) = Δ / ((p - r z3) * (r y2 + s)) = Δ / D_lin`!
  let D_lin := (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ r * y2 + algebraMap K _ s)
  have hD_ne : D_lin ≠ 0 := mul_ne_zero hp_rz3_ne hden2
  have hD_simp : D_lin =
      algebraMap K _ (r * (p + lam * p)) * y2 - algebraMap K _ (r ^ 2) * Kv * y2 +
      algebraMap K _ (p * s + lam * q * r) - algebraMap K _ (r * s) * Kv := by
    dsimp only [D_lin, z3, z2]
    have h1 : (algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s) *
        (algebraMap K _ r * y2 + algebraMap K _ s) = algebraMap K _ p * y2 + algebraMap K _ q :=
      div_mul_cancel₀ _ hden2
    simp only [map_add, map_mul, map_pow]
    linear_combination algebraMap K _ r * algebraMap K _ lam * h1
  have hrat_eq : (algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s) =
      algebraMap K _ Δ / D_lin := by
    rw [div_eq_div_iff hden2 hD_ne]
    dsimp only [D_lin]; linear_combination (algebraMap K _ r * y2 + algebraMap K _ s) * hinv3
  rw [hrat_eq, div_pow, ← map_pow, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add, pderivFrac_div,
    pderivFrac_C, zero_mul, zero_sub] at hconst
  have hdD : pderivFrac u_y D_lin =
      (algebraMap K _ (r * (p + lam * p)) - algebraMap K _ (r ^ 2) * Kv) * pderivFrac u_y y2 := by
    rw [hD_simp]
    simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, hKy,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero]
    ring
  have hdD2 : pderivFrac u_y (D_lin ^ 2) = algebraMap K _ 2 * D_lin * pderivFrac u_y D_lin := by
    rw [pow_two, pderivFrac_mul]; simp only [map_ofNat]; ring
  rw [hdD2, hdD] at hconst
  have hnum : algebraMap K _ lam * (-(algebraMap K _ (Δ ^ 2) *
      (algebraMap K _ 2 * D_lin *
        ((algebraMap K _ (r * (p + lam * p)) - algebraMap K _ (r ^ 2) * Kv) * pderivFrac u_y y2)))) = 0 := by
    have hden_ne : (D_lin ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hD_ne)
    have h1 := (mul_eq_zero.mp hconst).resolve_left (fun h0 ↦
      hlam ((algebraMap K (RatF (Fin 11) K)).injective (by rw [h0, map_zero])))
    have h2 := (div_eq_zero_iff.mp h1).resolve_right hden_ne
    rw [h2]; simp
  have hcoeff0 : algebraMap K _ (r * (p + lam * p)) - algebraMap K _ (r ^ 2) * Kv = 0 := by
    have hlam' : algebraMap K (RatF (Fin 11) K) lam ≠ 0 := fun h ↦
      hlam ((algebraMap K _).injective (by rw [h, map_zero]))
    have hΔ2' : algebraMap K (RatF (Fin 11) K) (Δ ^ 2) ≠ 0 := fun h ↦
      pow_ne_zero 2 hΔ ((algebraMap K _).injective (by rw [h, map_zero]))
    have h2' : algebraMap K (RatF (Fin 11) K) (2 : K) ≠ 0 := fun h ↦
      (two_ne_zero (α := K)) ((algebraMap K _).injective (by rw [h, map_zero]))
    have hmul : (algebraMap K _ lam * algebraMap K _ (Δ ^ 2) * algebraMap K _ 2 * D_lin * pderivFrac u_y y2) *
        (algebraMap K _ (r * (p + lam * p)) - algebraMap K _ (r ^ 2) * Kv) = 0 := by
      linear_combination -hnum
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hlam' hΔ2') h2') hD_ne) hy2)
  have hlin := lin_zero_of_nonconst hKK (a := -(r ^ 2)) (b := r * (p + lam * p)) (by
    simp only [map_neg]; linear_combination hcoeff0)
  exact eq_zero_of_pow_eq_zero (neg_eq_zero.mp hlin.1)

/-- **Step 4b (Case P + Binomial B1: `Z₂ Z₃ = K`)**: ALWAYS impossible (`False`)! -/
private theorem step4_kill_par_b1 [CharZero K] {p q r s : K} (hΔ : p * s - q * r ≠ 0)
    {Kv y2 y3 : RatF (Fin 11) K} {u_y u_K : Fin 11}
    (hKy : pderivFrac u_y Kv = 0) (hy2 : pderivFrac u_y y2 ≠ 0) (hKK : pderivFrac u_K Kv ≠ 0)
    (hKv0 : Kv ≠ 0)
    (hden2 : algebraMap K _ r * y2 + algebraMap K _ s ≠ 0)
    (hden3 : algebraMap K _ r * y3 + algebraMap K _ s ≠ 0)
    (hnum2 : algebraMap K _ p * y2 + algebraMap K _ q ≠ 0)
    (hrel : ((algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)) *
            ((algebraMap K _ p * y3 + algebraMap K _ q) / (algebraMap K _ r * y3 + algebraMap K _ s)) = Kv)
    (hconst : pderivFrac u_y (
      (((algebraMap K _ p * y3 + algebraMap K _ q) / (algebraMap K _ r * y3 + algebraMap K _ s)) /
       ((algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s))) *
      ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2) = 0) :
    False := by
  let Δ := p * s - q * r
  let z2 := (algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)
  let z3 := (algebraMap K _ p * y3 + algebraMap K _ q) / (algebraMap K _ r * y3 + algebraMap K _ s)
  have hz2_ne : z2 ≠ 0 := div_ne_zero hnum2 hden2
  have hinv3 : (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ r * y3 + algebraMap K _ s) =
      algebraMap K _ Δ := by
    have hmul : algebraMap K _ p * y3 + algebraMap K _ q = z3 * (algebraMap K _ r * y3 + algebraMap K _ s) :=
      (div_eq_iff hden3).mp rfl
    simp only [Δ, map_sub, map_mul]; linear_combination algebraMap K _ r * hmul
  have hp_rz3_ne : algebraMap K _ p - algebraMap K _ r * z3 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hinv3
    exact hΔ ((algebraMap K (RatF (Fin 11) K)).injective (by rw [← hinv3, map_zero]))
  -- Express `RHS = Kv * Δ² / D_b1²` where `D_b1 = (p - r z3) * (p y2 + q) = (p² - K r²) y2 + (p q - K r s)`!
  let D_b1 := (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ p * y2 + algebraMap K _ q)
  have hD_ne : D_b1 ≠ 0 := mul_ne_zero hp_rz3_ne hnum2
  have hD_simp : D_b1 = (algebraMap K _ (p ^ 2) - algebraMap K _ (r ^ 2) * Kv) * y2 +
      (algebraMap K _ (p * q) - algebraMap K _ (r * s) * Kv) := by
    have hz3_mul : z3 * (algebraMap K _ p * y2 + algebraMap K _ q) =
        Kv * (algebraMap K _ r * y2 + algebraMap K _ s) := by
      have : z2 * z3 = Kv := hrel
      dsimp only [z2] at this
      have h1 := congrArg (· * (algebraMap K _ r * y2 + algebraMap K _ s)) this
      rw [mul_assoc, mul_comm z3, ← mul_assoc, div_mul_cancel₀ _ hden2] at h1
      linear_combination h1
    dsimp only [D_b1]; simp only [map_pow, map_mul]
    linear_combination -algebraMap K _ r * hz3_mul
  have hrhs_eq : (z3 / z2) * ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2 =
      Kv * algebraMap K _ (Δ ^ 2) / D_b1 ^ 2 := by
    have hz3_eq : z3 = Kv / z2 := eq_div_of_mul_eq hz2_ne (by rw [mul_comm]; exact hrel)
    have hr3_eq : algebraMap K _ r * y3 + algebraMap K _ s =
        algebraMap K _ Δ / (algebraMap K _ p - algebraMap K _ r * z3) :=
      eq_div_of_mul_eq hp_rz3_ne (by rw [mul_comm]; exact hinv3)
    have hD_pow : D_b1 ^ 2 = (algebraMap K _ p - algebraMap K _ r * z3) ^ 2 *
        (algebraMap K _ p * y2 + algebraMap K _ q) ^ 2 := by dsimp only [D_b1]; ring
    have hz2_pow : z2 ^ 2 = (algebraMap K _ p * y2 + algebraMap K _ q) ^ 2 /
        (algebraMap K _ r * y2 + algebraMap K _ s) ^ 2 := by dsimp only [z2]; rw [div_pow]
    rw [hD_pow]
    conv_lhs => rw [hz3_eq, hr3_eq]
    rw [div_div, ← pow_two, hz2_pow, div_div_eq_mul_div, div_div, div_pow, mul_pow, map_pow]
    conv_lhs => rw [div_mul_div_comm]
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hnum2) (mul_ne_zero (pow_ne_zero 2 hp_rz3_ne) (pow_ne_zero 2 hden2)))
      (mul_ne_zero (pow_ne_zero 2 hp_rz3_ne) (pow_ne_zero 2 hnum2))]
    ring
  rw [hrhs_eq, pderivFrac_div, div_eq_zero_iff] at hconst
  have hnum := hconst.resolve_right (pow_ne_zero 2 (pow_ne_zero 2 hD_ne))
  have hd_top : pderivFrac u_y (Kv * algebraMap K _ (Δ ^ 2)) = 0 := by
    rw [pderivFrac_mul, hKy, pderivFrac_C]; simp
  have hdD : pderivFrac u_y D_b1 =
      (algebraMap K _ (p ^ 2) - algebraMap K _ (r ^ 2) * Kv) * pderivFrac u_y y2 := by
    rw [hD_simp]
    simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, hKy,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero]
  have hdD2 : pderivFrac u_y (D_b1 ^ 2) = algebraMap K _ 2 * D_b1 * pderivFrac u_y D_b1 := by
    rw [pow_two, pderivFrac_mul]; simp only [map_ofNat]; ring
  rw [hd_top, zero_mul, zero_sub, hdD2, hdD] at hnum
  have hcoeff0 : algebraMap K _ (p ^ 2) - algebraMap K _ (r ^ 2) * Kv = 0 := by
    have hΔ2' : algebraMap K (RatF (Fin 11) K) (Δ ^ 2) ≠ 0 := fun h ↦
      pow_ne_zero 2 hΔ ((algebraMap K _).injective (by rw [h, map_zero]))
    have h2' : algebraMap K (RatF (Fin 11) K) (2 : K) ≠ 0 := fun h ↦
      (two_ne_zero (α := K)) ((algebraMap K _).injective (by rw [h, map_zero]))
    have hmul : (Kv * algebraMap K _ (Δ ^ 2) * algebraMap K _ 2 * D_b1 * pderivFrac u_y y2) *
        (algebraMap K _ (p ^ 2) - algebraMap K _ (r ^ 2) * Kv) = 0 := by
      linear_combination -hnum
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hKv0 hΔ2') h2') hD_ne) hy2)
  have hlin := lin_zero_of_nonconst hKK (a := -(r ^ 2)) (b := p ^ 2) (by
    simp only [map_neg]; linear_combination hcoeff0)
  have hr0 : r = 0 := eq_zero_of_pow_eq_zero (neg_eq_zero.mp hlin.1)
  have hp0 : p = 0 := eq_zero_of_pow_eq_zero hlin.2
  exact hΔ (by simp [hr0, hp0])

/-- **Step 4c (Case P + Binomial B2: `Z₃ = K Z₂`)**: forces `p = 0 ∨ r = 0`. -/
private theorem step4_kill_par_b2 [CharZero K] {p q r s : K} (hΔ : p * s - q * r ≠ 0)
    {Kv y2 y3 : RatF (Fin 11) K} {u_y u_K : Fin 11}
    (hKy : pderivFrac u_y Kv = 0) (hy2 : pderivFrac u_y y2 ≠ 0) (hKK : pderivFrac u_K Kv ≠ 0)
    (hKv0 : Kv ≠ 0)
    (hden2 : algebraMap K _ r * y2 + algebraMap K _ s ≠ 0)
    (hden3 : algebraMap K _ r * y3 + algebraMap K _ s ≠ 0)
    (hrel : (algebraMap K _ p * y3 + algebraMap K _ q) / (algebraMap K _ r * y3 + algebraMap K _ s) =
      Kv * ((algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)))
    (hconst : pderivFrac u_y (
      (-Kv) * ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2) = 0) :
    p = 0 ∨ r = 0 := by
  let Δ := p * s - q * r
  let z2 := (algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)
  let z3 := Kv * z2
  have hinv3 : (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ r * y3 + algebraMap K _ s) =
      algebraMap K _ Δ := by
    have hmul : algebraMap K _ p * y3 + algebraMap K _ q = z3 * (algebraMap K _ r * y3 + algebraMap K _ s) :=
      (div_eq_iff hden3).mp hrel
    simp only [Δ, map_sub, map_mul]; linear_combination algebraMap K _ r * hmul
  have hp_rz3_ne : algebraMap K _ p - algebraMap K _ r * z3 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hinv3
    exact hΔ ((algebraMap K (RatF (Fin 11) K)).injective (by rw [← hinv3, map_zero]))
  let D_b2 := (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ r * y2 + algebraMap K _ s)
  have hD_ne : D_b2 ≠ 0 := mul_ne_zero hp_rz3_ne hden2
  have hD_simp : D_b2 = (algebraMap K _ (p * r) * (1 - Kv)) * y2 +
      (algebraMap K _ (p * s) - algebraMap K _ (q * r) * Kv) := by
    have h1 : z2 * (algebraMap K _ r * y2 + algebraMap K _ s) = algebraMap K _ p * y2 + algebraMap K _ q :=
      div_mul_cancel₀ _ hden2
    dsimp only [D_b2, z3]; simp only [map_mul]
    linear_combination -algebraMap K _ r * Kv * h1
  have hrhs_eq : (-Kv) * ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2 =
      (-Kv * algebraMap K _ (Δ ^ 2)) / D_b2 ^ 2 := by
    have hr3_eq : algebraMap K _ r * y3 + algebraMap K _ s =
        algebraMap K _ Δ / (algebraMap K _ p - algebraMap K _ r * z3) :=
      eq_div_of_mul_eq hp_rz3_ne (by rw [mul_comm]; exact hinv3)
    rw [hr3_eq]; dsimp only [D_b2]; simp only [map_pow]
    field_simp [hden2, hp_rz3_ne]
  rw [hrhs_eq, pderivFrac_div, div_eq_zero_iff] at hconst
  have hnum := hconst.resolve_right (pow_ne_zero 2 (pow_ne_zero 2 hD_ne))
  have hd_top : pderivFrac u_y (-Kv * algebraMap K _ (Δ ^ 2)) = 0 := by
    rw [pderivFrac_mul, pderivFrac_neg, hKy, pderivFrac_C]; simp
  have hdD : pderivFrac u_y D_b2 = (algebraMap K _ (p * r) * (1 - Kv)) * pderivFrac u_y y2 := by
    rw [hD_simp]
    simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_one, hKy,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero]
  have hdD2 : pderivFrac u_y (D_b2 ^ 2) = algebraMap K _ 2 * D_b2 * pderivFrac u_y D_b2 := by
    rw [pow_two, pderivFrac_mul]; simp only [map_ofNat]; ring
  rw [hd_top, zero_mul, zero_sub, hdD2, hdD] at hnum
  have h1K_ne : 1 - Kv ≠ 0 := fun h0 ↦ hKK (by rw [show Kv = 1 by linear_combination -h0]; exact pderivFrac_one u_K)
  have hΔ2' : algebraMap K (RatF (Fin 11) K) (Δ ^ 2) ≠ 0 := fun h ↦
    pow_ne_zero 2 hΔ ((algebraMap K _).injective (by rw [h, map_zero]))
  have h2' : algebraMap K (RatF (Fin 11) K) (2 : K) ≠ 0 := fun h ↦
    (two_ne_zero (α := K)) ((algebraMap K _).injective (by rw [h, map_zero]))
  have hmul : (Kv * algebraMap K _ (Δ ^ 2) * algebraMap K _ 2 * D_b2 * (1 - Kv) * pderivFrac u_y y2) *
      algebraMap K _ (p * r) = 0 := by
    linear_combination hnum
  have hpr0 : algebraMap K (RatF (Fin 11) K) (p * r) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hKv0 hΔ2') h2') hD_ne) h1K_ne) hy2)
  exact mul_eq_zero.mp ((algebraMap K (RatF (Fin 11) K)).injective (by rw [hpr0, map_zero]))

/-- **Step 4d (Case H+/H- + Linear)**: ALWAYS impossible (`False`)! -/
private theorem step4_kill_hyp_lin [CharZero K] {p q r s lam : K}
    (hΔ : p * s - q * r ≠ 0) (hlam : lam ≠ 0)
    {Kv y2 y3 : RatF (Fin 11) K} {u_y u_K : Fin 11}
    (hKy : pderivFrac u_y Kv = 0) (hy2 : pderivFrac u_y y2 ≠ 0) (hKK : pderivFrac u_K Kv ≠ 0)
    (hy2_ne : y2 ≠ 0) (hy3_ne : y3 ≠ 0)
    (hden2 : algebraMap K _ r * y2 + algebraMap K _ s ≠ 0)
    (hden3 : algebraMap K _ r * y3 + algebraMap K _ s ≠ 0)
    (hrel : (algebraMap K _ p * y3 + algebraMap K _ q) / (algebraMap K _ r * y3 + algebraMap K _ s) =
      -(algebraMap K _ lam) * ((algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)) + Kv)
    (hconst : pderivFrac u_y (algebraMap K _ lam * (y2 / y3) *
      ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2) = 0) :
    False := by
  let Δ := p * s - q * r
  let z2 := (algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)
  let z3 := -(algebraMap K _ lam) * z2 + Kv
  have hinv3 : (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ r * y3 + algebraMap K _ s) =
      algebraMap K _ Δ := by
    have hmul : algebraMap K _ p * y3 + algebraMap K _ q = z3 * (algebraMap K _ r * y3 + algebraMap K _ s) :=
      (div_eq_iff hden3).mp hrel
    simp only [Δ, map_sub, map_mul]; linear_combination algebraMap K _ r * hmul
  have hp_rz3_ne : algebraMap K _ p - algebraMap K _ r * z3 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hinv3
    exact hΔ ((algebraMap K (RatF (Fin 11) K)).injective (by rw [← hinv3, map_zero]))
  have hy3_num : (algebraMap K _ p - algebraMap K _ r * z3) * y3 = algebraMap K _ s * z3 - algebraMap K _ q := by
    have hmul : algebraMap K _ p * y3 + algebraMap K _ q = z3 * (algebraMap K _ r * y3 + algebraMap K _ s) :=
      (div_eq_iff hden3).mp hrel
    linear_combination hmul
  -- Write `RHS = lam * Δ² * y2 / (D1 * D2)` where `D1 = (p - r z3)(r y2 + s)`, `D2 = (s z3 - q)(r y2 + s)`!
  let D1 := (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ r * y2 + algebraMap K _ s)
  let D2 := (algebraMap K _ s * z3 - algebraMap K _ q) * (algebraMap K _ r * y2 + algebraMap K _ s)
  have hD1_ne : D1 ≠ 0 := mul_ne_zero hp_rz3_ne hden2
  have hD2_ne : D2 ≠ 0 := by
    refine mul_ne_zero (fun h0 ↦ ?_) hden2
    rw [h0] at hy3_num
    exact mul_ne_zero hp_rz3_ne hy3_ne hy3_num
  have hD1_lin : D1 = (algebraMap K _ ((lam + 1) * p * r) - algebraMap K _ (r ^ 2) * Kv) * y2 +
      (algebraMap K _ (p * s + lam * q * r) - algebraMap K _ (r * s) * Kv) := by
    have h1 : z2 * (algebraMap K _ r * y2 + algebraMap K _ s) = algebraMap K _ p * y2 + algebraMap K _ q :=
      div_mul_cancel₀ _ hden2
    dsimp only [D1, z3]; simp only [map_add, map_mul, map_pow, map_one]
    linear_combination algebraMap K _ r * algebraMap K _ lam * h1
  have hD2_lin : D2 = (algebraMap K _ (r * s) * Kv - algebraMap K _ (lam * p * s + q * r)) * y2 +
      (algebraMap K _ (s ^ 2) * Kv - algebraMap K _ ((lam + 1) * q * s)) := by
    have h1 : z2 * (algebraMap K _ r * y2 + algebraMap K _ s) = algebraMap K _ p * y2 + algebraMap K _ q :=
      div_mul_cancel₀ _ hden2
    dsimp only [D2, z3]; simp only [map_add, map_mul, map_pow, map_one]
    linear_combination -(algebraMap K _ s * algebraMap K _ lam) * h1
  have hrhs_eq : algebraMap K _ lam * (y2 / y3) *
      ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2 =
      algebraMap K _ (lam * Δ ^ 2) * (y2 / (D1 * D2)) := by
    have hr3_eq : algebraMap K _ r * y3 + algebraMap K _ s =
        algebraMap K _ Δ / (algebraMap K _ p - algebraMap K _ r * z3) :=
      eq_div_of_mul_eq hp_rz3_ne (by rw [mul_comm]; exact hinv3)
    have hy3_eq : y3 = (algebraMap K _ s * z3 - algebraMap K _ q) / (algebraMap K _ p - algebraMap K _ r * z3) :=
      eq_div_of_mul_eq hp_rz3_ne (by rw [mul_comm]; exact hy3_num)
    have hsz_ne : algebraMap K _ s * z3 - algebraMap K _ q ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at hy3_eq; exact hy3_ne hy3_eq
    rw [hr3_eq, hy3_eq]
    dsimp only [D1, D2]; simp only [map_mul, map_pow]
    field_simp [hden2, hp_rz3_ne, hsz_ne]
  rw [hrhs_eq, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add] at hconst
  have hlamΔ : algebraMap K (RatF (Fin 11) K) (lam * Δ ^ 2) ≠ 0 := fun h ↦
    mul_ne_zero hlam (pow_ne_zero 2 hΔ) ((algebraMap K _).injective (by rw [h, map_zero]))
  have hdiv0 := (mul_eq_zero.mp hconst).resolve_left hlamΔ
  rw [pderivFrac_div, div_eq_zero_iff] at hdiv0
  have hnum := hdiv0.resolve_right (pow_ne_zero 2 (mul_ne_zero hD1_ne hD2_ne))
  -- Note for `D1 = a1 y2 + b1`, `D2 = a2 y2 + b2`, `∂(y2 / (D1 D2)) = (b1 b2 - a1 a2 y2²) * ∂y2 / (D1 D2)²`!
  let a1 := algebraMap K (RatF (Fin 11) K) ((lam + 1) * p * r) - algebraMap K _ (r ^ 2) * Kv
  let b1 := algebraMap K (RatF (Fin 11) K) (p * s + lam * q * r) - algebraMap K _ (r * s) * Kv
  let a2 := algebraMap K (RatF (Fin 11) K) (r * s) * Kv - algebraMap K _ (lam * p * s + q * r)
  let b2 := algebraMap K (RatF (Fin 11) K) (s ^ 2) * Kv - algebraMap K _ ((lam + 1) * q * s)
  have hda1 : pderivFrac u_y a1 = 0 := by
    dsimp only [a1]; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_C, hKy]; ring
  have hdb1 : pderivFrac u_y b1 = 0 := by
    dsimp only [b1]; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_C, hKy]; ring
  have hda2 : pderivFrac u_y a2 = 0 := by
    dsimp only [a2]; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_C, hKy]; ring
  have hdb2 : pderivFrac u_y b2 = 0 := by
    dsimp only [b2]; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_C, hKy]; ring
  have hdD1 : pderivFrac u_y D1 = a1 * pderivFrac u_y y2 := by
    rw [hD1_lin]; change pderivFrac u_y (a1 * y2 + b1) = _
    rw [pderivFrac_add, pderivFrac_mul, hda1, hdb1]; ring
  have hdD2 : pderivFrac u_y D2 = a2 * pderivFrac u_y y2 := by
    rw [hD2_lin]; change pderivFrac u_y (a2 * y2 + b2) = _
    rw [pderivFrac_add, pderivFrac_mul, hda2, hdb2]; ring
  have hquad_fac : (-(a1 * a2) * y2 ^ 2 + b1 * b2) * pderivFrac u_y y2 = 0 := by
    rw [pderivFrac_mul, hdD1, hdD2] at hnum
    have hD1' : D1 = a1 * y2 + b1 := hD1_lin
    have hD2' : D2 = a2 * y2 + b2 := hD2_lin
    rw [hD1', hD2'] at hnum
    linear_combination hnum
  have hquad0 := (mul_eq_zero.mp hquad_fac).resolve_right hy2
  have hAB := quad_even_zero_of_nonconst
    (by simp [pderivFrac_neg, pderivFrac_mul, hda1, hda2])
    (by simp [pderivFrac_mul, hdb1, hdb2]) hy2 hy2_ne hquad0
  have ha12 : a1 = 0 ∨ a2 = 0 := mul_eq_zero.mp (neg_eq_zero.mp hAB.1)
  have hb12 : b1 = 0 ∨ b2 = 0 := mul_eq_zero.mp hAB.2
  -- From `a1 = 0 ∨ a2 = 0` we get `r = 0`!
  have hr0 : r = 0 := by
    rcases ha12 with ha1 | ha2
    · have hlin := lin_zero_of_nonconst hKK (a := -(r ^ 2)) (b := (lam + 1) * p * r) (by
        dsimp only [a1] at ha1; simp only [map_neg]; linear_combination ha1)
      exact eq_zero_of_pow_eq_zero (neg_eq_zero.mp hlin.1)
    · have hlin := lin_zero_of_nonconst hKK (a := r * s) (b := -(lam * p * s + q * r)) (by
        dsimp only [a2] at ha2; simp only [map_neg]; linear_combination ha2)
      rcases mul_eq_zero.mp hlin.1 with hr | hs
      · exact hr
      · have h2 := hlin.2
        rw [hs, mul_zero, zero_add, neg_eq_zero] at h2
        rcases mul_eq_zero.mp h2 with hq | hr
        · exact (hΔ (by simp [hs, hq])).elim
        · exact hr
  -- Plug `r = 0` into `b1 = 0 ∨ b2 = 0`: `b1 = p * s = Δ ≠ 0`, `b2 = s² K - (lam+1) q s = 0 ⇒ s = 0`, contradicting `Δ ≠ 0`!
  rcases hb12 with hb1 | hb2
  · dsimp only [b1] at hb1; rw [hr0] at hb1
    simp only [mul_zero, zero_mul, add_zero, sub_zero, map_zero] at hb1
    have hps : p * s = 0 := (algebraMap K (RatF (Fin 11) K)).injective (by rw [hb1, map_zero])
    exact hΔ (by simp [hr0, hps])
  · have hlin := lin_zero_of_nonconst hKK (a := s ^ 2) (b := -((lam + 1) * q * s)) (by
      dsimp only [b2] at hb2; simp only [map_neg]; linear_combination hb2)
    have hs0 : s = 0 := eq_zero_of_pow_eq_zero hlin.1
    exact hΔ (by simp [hr0, hs0])

/-- **Step 4e (Case H+/H- + Binomial B1: `Z₂ Z₃ = K`)**: forces `(q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)`. -/
private theorem step4_kill_hyp_b1 [CharZero K] {p q r s : K} (hΔ : p * s - q * r ≠ 0)
    {Kv y2 y3 : RatF (Fin 11) K} {u_y u_K : Fin 11}
    (hKy : pderivFrac u_y Kv = 0) (hy2 : pderivFrac u_y y2 ≠ 0) (hKK : pderivFrac u_K Kv ≠ 0)
    (hKv0 : Kv ≠ 0) (hy2_ne : y2 ≠ 0) (hy3_ne : y3 ≠ 0)
    (hden2 : algebraMap K _ r * y2 + algebraMap K _ s ≠ 0)
    (hden3 : algebraMap K _ r * y3 + algebraMap K _ s ≠ 0)
    (hnum2 : algebraMap K _ p * y2 + algebraMap K _ q ≠ 0)
    (hrel : ((algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)) *
            ((algebraMap K _ p * y3 + algebraMap K _ q) / (algebraMap K _ r * y3 + algebraMap K _ s)) = Kv)
    (hconst : pderivFrac u_y (
      (((algebraMap K _ p * y3 + algebraMap K _ q) / (algebraMap K _ r * y3 + algebraMap K _ s)) /
       ((algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s))) *
      (y2 / y3) *
      ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2) = 0) :
    (q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0) := by
  let Δ := p * s - q * r
  let z2 := (algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)
  let z3 := (algebraMap K _ p * y3 + algebraMap K _ q) / (algebraMap K _ r * y3 + algebraMap K _ s)
  have hz2_ne : z2 ≠ 0 := div_ne_zero hnum2 hden2
  have hinv3 : (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ r * y3 + algebraMap K _ s) =
      algebraMap K _ Δ := by
    have hmul : algebraMap K _ p * y3 + algebraMap K _ q = z3 * (algebraMap K _ r * y3 + algebraMap K _ s) :=
      (div_eq_iff hden3).mp rfl
    simp only [Δ, map_sub, map_mul]; linear_combination algebraMap K _ r * hmul
  have hp_rz3_ne : algebraMap K _ p - algebraMap K _ r * z3 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hinv3
    exact hΔ ((algebraMap K (RatF (Fin 11) K)).injective (by rw [← hinv3, map_zero]))
  have hy3_num : (algebraMap K _ p - algebraMap K _ r * z3) * y3 = algebraMap K _ s * z3 - algebraMap K _ q := by
    have hmul : algebraMap K _ p * y3 + algebraMap K _ q = z3 * (algebraMap K _ r * y3 + algebraMap K _ s) :=
      (div_eq_iff hden3).mp rfl
    linear_combination hmul
  have hz3_mul : z3 * (algebraMap K _ p * y2 + algebraMap K _ q) =
      Kv * (algebraMap K _ r * y2 + algebraMap K _ s) := by
    have h1 := congrArg (· * (algebraMap K _ r * y2 + algebraMap K _ s)) hrel
    dsimp only [z2, z3] at h1 ⊢
    rw [mul_assoc, mul_comm z3, ← mul_assoc, div_mul_cancel₀ _ hden2] at h1
    linear_combination h1
  let D1 := (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ p * y2 + algebraMap K _ q)
  let D2 := (algebraMap K _ s * z3 - algebraMap K _ q) * (algebraMap K _ p * y2 + algebraMap K _ q)
  have hD1_ne : D1 ≠ 0 := mul_ne_zero hp_rz3_ne hnum2
  have hsz_ne : algebraMap K _ s * z3 - algebraMap K _ q ≠ 0 := fun h0 ↦ by
    rw [h0] at hy3_num; exact mul_ne_zero hp_rz3_ne hy3_ne hy3_num
  have hD2_ne : D2 ≠ 0 := mul_ne_zero hsz_ne hnum2
  let a1 := algebraMap K (RatF (Fin 11) K) (p ^ 2) - algebraMap K _ (r ^ 2) * Kv
  let b1 := algebraMap K (RatF (Fin 11) K) (p * q) - algebraMap K _ (r * s) * Kv
  let a2 := algebraMap K (RatF (Fin 11) K) (r * s) * Kv - algebraMap K _ (p * q)
  let b2 := algebraMap K (RatF (Fin 11) K) (s ^ 2) * Kv - algebraMap K _ (q ^ 2)
  have hD1_lin : D1 = a1 * y2 + b1 := by
    dsimp only [D1, a1, b1]; simp only [map_pow, map_mul]
    linear_combination -algebraMap K _ r * hz3_mul
  have hD2_lin : D2 = a2 * y2 + b2 := by
    dsimp only [D2, a2, b2]; simp only [map_pow, map_mul]
    linear_combination algebraMap K _ s * hz3_mul
  have hrhs_eq : (z3 / z2) * (y2 / y3) *
      ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2 =
      Kv * algebraMap K _ (Δ ^ 2) * (y2 / (D1 * D2)) := by
    have hz3_eq : z3 = Kv / z2 := eq_div_of_mul_eq hz2_ne (by rw [mul_comm]; exact hrel)
    have hr3_eq : algebraMap K _ r * y3 + algebraMap K _ s =
        algebraMap K _ Δ / (algebraMap K _ p - algebraMap K _ r * z3) :=
      eq_div_of_mul_eq hp_rz3_ne (by rw [mul_comm]; exact hinv3)
    have hy3_eq : y3 = (algebraMap K _ s * z3 - algebraMap K _ q) / (algebraMap K _ p - algebraMap K _ r * z3) :=
      eq_div_of_mul_eq hp_rz3_ne (by rw [mul_comm]; exact hy3_num)
    have hD12 : D1 * D2 = (algebraMap K _ p - algebraMap K _ r * z3) *
        (algebraMap K _ s * z3 - algebraMap K _ q) * (algebraMap K _ p * y2 + algebraMap K _ q) ^ 2 := by
      dsimp only [D1, D2]; ring
    have hz2_pow : z2 ^ 2 = (algebraMap K _ p * y2 + algebraMap K _ q) ^ 2 /
        (algebraMap K _ r * y2 + algebraMap K _ s) ^ 2 := by dsimp only [z2]; rw [div_pow]
    rw [hD12]
    conv_lhs => rw [hz3_eq, hr3_eq, hy3_eq]
    rw [div_div, ← pow_two, hz2_pow, map_pow]
    have hden2' : y2 * algebraMap K _ r + algebraMap K _ s ≠ 0 := by rwa [mul_comm]
    field_simp [hnum2, hden2, hden2', hp_rz3_ne, hsz_ne]
  rw [hrhs_eq, pderivFrac_mul, pderivFrac_mul, hKy, pderivFrac_C, zero_mul, mul_zero, add_zero, zero_mul, zero_add] at hconst
  have hΔ2' : algebraMap K (RatF (Fin 11) K) (Δ ^ 2) ≠ 0 := fun h ↦
    pow_ne_zero 2 hΔ ((algebraMap K _).injective (by rw [h, map_zero]))
  have hdiv0 := (mul_eq_zero.mp hconst).resolve_left (mul_ne_zero hKv0 hΔ2')
  rw [pderivFrac_div, div_eq_zero_iff] at hdiv0
  have hnum := hdiv0.resolve_right (pow_ne_zero 2 (mul_ne_zero hD1_ne hD2_ne))
  have hda1 : pderivFrac u_y a1 = 0 := by
    dsimp only [a1]; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_C, hKy]; ring
  have hdb1 : pderivFrac u_y b1 = 0 := by
    dsimp only [b1]; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_C, hKy]; ring
  have hda2 : pderivFrac u_y a2 = 0 := by
    dsimp only [a2]; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_C, hKy]; ring
  have hdb2 : pderivFrac u_y b2 = 0 := by
    dsimp only [b2]; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_C, hKy]; ring
  have hquad_fac : (-(a1 * a2) * y2 ^ 2 + b1 * b2) * pderivFrac u_y y2 = 0 := by
    have hdD1 : pderivFrac u_y D1 = a1 * pderivFrac u_y y2 := by
      rw [hD1_lin, pderivFrac_add, pderivFrac_mul, hda1, hdb1]; ring
    have hdD2 : pderivFrac u_y D2 = a2 * pderivFrac u_y y2 := by
      rw [hD2_lin, pderivFrac_add, pderivFrac_mul, hda2, hdb2]; ring
    rw [pderivFrac_mul, hdD1, hdD2, hD1_lin, hD2_lin] at hnum
    linear_combination hnum
  have hquad0 := (mul_eq_zero.mp hquad_fac).resolve_right hy2
  have hAB := quad_even_zero_of_nonconst
    (by simp [pderivFrac_neg, pderivFrac_mul, hda1, hda2])
    (by simp [pderivFrac_mul, hdb1, hdb2]) hy2 hy2_ne hquad0
  -- Note `b1 = -a2`! So `a1 * a2 = 0` and `a2 * b2 = 0`!
  rcases mul_eq_zero.mp (neg_eq_zero.mp hAB.1) with ha1 | ha2
  · have hlin := lin_zero_of_nonconst hKK (a := -(r ^ 2)) (b := p ^ 2) (by
      dsimp only [a1] at ha1; simp only [map_neg]; linear_combination ha1)
    have hr0 : r = 0 := eq_zero_of_pow_eq_zero (neg_eq_zero.mp hlin.1)
    have hp0 : p = 0 := eq_zero_of_pow_eq_zero hlin.2
    exact (hΔ (by simp [hr0, hp0])).elim
  · have hlin := lin_zero_of_nonconst hKK (a := r * s) (b := -(p * q)) (by
      dsimp only [a2] at ha2; simp only [map_neg]; linear_combination ha2)
    have hrs : r = 0 ∨ s = 0 := mul_eq_zero.mp hlin.1
    have hpq : p = 0 ∨ q = 0 := mul_eq_zero.mp (neg_eq_zero.mp hlin.2)
    rcases hrs with hr0 | hs0 <;> rcases hpq with hp0 | hq0
    · exact (hΔ (by simp [hr0, hp0])).elim
    · exact Or.inl ⟨hq0, hr0⟩
    · exact Or.inr ⟨hp0, hs0⟩
    · exact (hΔ (by simp [hs0, hq0])).elim

/-- **Step 4f (Case H+/H- + Binomial B2: `Z₃ = K Z₂`)**: forces `(q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)`. -/
private theorem step4_kill_hyp_b2 [CharZero K] {p q r s : K} (hΔ : p * s - q * r ≠ 0)
    {Kv y2 y3 : RatF (Fin 11) K} {u_y u_K : Fin 11}
    (hKy : pderivFrac u_y Kv = 0) (hy2 : pderivFrac u_y y2 ≠ 0) (hKK : pderivFrac u_K Kv ≠ 0)
    (hKv0 : Kv ≠ 0) (hy2_ne : y2 ≠ 0) (hy3_ne : y3 ≠ 0)
    (hden2 : algebraMap K _ r * y2 + algebraMap K _ s ≠ 0)
    (hden3 : algebraMap K _ r * y3 + algebraMap K _ s ≠ 0)
    (hrel : (algebraMap K _ p * y3 + algebraMap K _ q) / (algebraMap K _ r * y3 + algebraMap K _ s) =
      Kv * ((algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)))
    (hconst : pderivFrac u_y ((-Kv) * (y2 / y3) *
      ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2) = 0) :
    (q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0) := by
  let Δ := p * s - q * r
  let z2 := (algebraMap K _ p * y2 + algebraMap K _ q) / (algebraMap K _ r * y2 + algebraMap K _ s)
  let z3 := Kv * z2
  have hinv3 : (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ r * y3 + algebraMap K _ s) =
      algebraMap K _ Δ := by
    have hmul : algebraMap K _ p * y3 + algebraMap K _ q = z3 * (algebraMap K _ r * y3 + algebraMap K _ s) :=
      (div_eq_iff hden3).mp hrel
    simp only [Δ, map_sub, map_mul]; linear_combination algebraMap K _ r * hmul
  have hp_rz3_ne : algebraMap K _ p - algebraMap K _ r * z3 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hinv3
    exact hΔ ((algebraMap K (RatF (Fin 11) K)).injective (by rw [← hinv3, map_zero]))
  have hy3_num : (algebraMap K _ p - algebraMap K _ r * z3) * y3 = algebraMap K _ s * z3 - algebraMap K _ q := by
    have hmul : algebraMap K _ p * y3 + algebraMap K _ q = z3 * (algebraMap K _ r * y3 + algebraMap K _ s) :=
      (div_eq_iff hden3).mp hrel
    linear_combination hmul
  have hsz_ne : algebraMap K _ s * z3 - algebraMap K _ q ≠ 0 := fun h0 ↦ by
    rw [h0] at hy3_num; exact mul_ne_zero hp_rz3_ne hy3_ne hy3_num
  let D1 := (algebraMap K _ p - algebraMap K _ r * z3) * (algebraMap K _ r * y2 + algebraMap K _ s)
  let D2 := (algebraMap K _ s * z3 - algebraMap K _ q) * (algebraMap K _ r * y2 + algebraMap K _ s)
  have hD1_ne : D1 ≠ 0 := mul_ne_zero hp_rz3_ne hden2
  have hD2_ne : D2 ≠ 0 := mul_ne_zero hsz_ne hden2
  let a1 := algebraMap K (RatF (Fin 11) K) (p * r) * (1 - Kv)
  let b1 := algebraMap K (RatF (Fin 11) K) (p * s) - algebraMap K _ (q * r) * Kv
  let a2 := algebraMap K (RatF (Fin 11) K) (p * s) * Kv - algebraMap K _ (q * r)
  let b2 := algebraMap K (RatF (Fin 11) K) (q * s) * (Kv - 1)
  have hD1_lin : D1 = a1 * y2 + b1 := by
    have h1 : z2 * (algebraMap K _ r * y2 + algebraMap K _ s) = algebraMap K _ p * y2 + algebraMap K _ q :=
      div_mul_cancel₀ _ hden2
    dsimp only [D1, z3, a1, b1]; simp only [map_mul]
    linear_combination -algebraMap K _ r * Kv * h1
  have hD2_lin : D2 = a2 * y2 + b2 := by
    have h1 : z2 * (algebraMap K _ r * y2 + algebraMap K _ s) = algebraMap K _ p * y2 + algebraMap K _ q :=
      div_mul_cancel₀ _ hden2
    dsimp only [D2, z3, a2, b2]; simp only [map_mul]
    linear_combination algebraMap K _ s * Kv * h1
  have hrhs_eq : (-Kv) * (y2 / y3) *
      ((algebraMap K _ r * y3 + algebraMap K _ s) / (algebraMap K _ r * y2 + algebraMap K _ s)) ^ 2 =
      (-Kv * algebraMap K _ (Δ ^ 2)) * (y2 / (D1 * D2)) := by
    have hr3_eq : algebraMap K _ r * y3 + algebraMap K _ s =
        algebraMap K _ Δ / (algebraMap K _ p - algebraMap K _ r * z3) :=
      eq_div_of_mul_eq hp_rz3_ne (by rw [mul_comm]; exact hinv3)
    have hy3_eq : y3 = (algebraMap K _ s * z3 - algebraMap K _ q) / (algebraMap K _ p - algebraMap K _ r * z3) :=
      eq_div_of_mul_eq hp_rz3_ne (by rw [mul_comm]; exact hy3_num)
    rw [hr3_eq, hy3_eq]; dsimp only [D1, D2]; simp only [map_pow]
    field_simp [hden2, hp_rz3_ne, hsz_ne]
  rw [hrhs_eq, pderivFrac_mul, pderivFrac_mul, pderivFrac_neg, hKy, pderivFrac_C] at hconst
  simp only [neg_zero, zero_mul, mul_zero, add_zero, zero_add] at hconst
  have hΔ2' : algebraMap K (RatF (Fin 11) K) (Δ ^ 2) ≠ 0 := fun h ↦
    pow_ne_zero 2 hΔ ((algebraMap K _).injective (by rw [h, map_zero]))
  have hdiv0 := (mul_eq_zero.mp hconst).resolve_left (mul_ne_zero (neg_ne_zero.mpr hKv0) hΔ2')
  rw [pderivFrac_div, div_eq_zero_iff] at hdiv0
  have hnum := hdiv0.resolve_right (pow_ne_zero 2 (mul_ne_zero hD1_ne hD2_ne))
  have hda1 : pderivFrac u_y a1 = 0 := by simp [a1, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_one, hKy]
  have hdb1 : pderivFrac u_y b1 = 0 := by simp [b1, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, hKy]
  have hda2 : pderivFrac u_y a2 = 0 := by simp [a2, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, hKy]
  have hdb2 : pderivFrac u_y b2 = 0 := by simp [b2, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_one, hKy]
  have hquad_fac : (-(a1 * a2) * y2 ^ 2 + b1 * b2) * pderivFrac u_y y2 = 0 := by
    have hdD1 : pderivFrac u_y D1 = a1 * pderivFrac u_y y2 := by
      rw [hD1_lin, pderivFrac_add, pderivFrac_mul, hda1, hdb1]; ring
    have hdD2 : pderivFrac u_y D2 = a2 * pderivFrac u_y y2 := by
      rw [hD2_lin, pderivFrac_add, pderivFrac_mul, hda2, hdb2]; ring
    rw [pderivFrac_mul, hdD1, hdD2, hD1_lin, hD2_lin] at hnum
    linear_combination hnum
  have hquad0 := (mul_eq_zero.mp hquad_fac).resolve_right hy2
  have hAB := quad_even_zero_of_nonconst
    (by simp [pderivFrac_neg, pderivFrac_mul, hda1, hda2])
    (by simp [pderivFrac_mul, hdb1, hdb2]) hy2 hy2_ne hquad0
  have h1K_ne : 1 - Kv ≠ 0 := fun h0 ↦ hKK (by rw [show Kv = 1 by linear_combination -h0]; exact pderivFrac_one u_K)
  have hK1_ne : Kv - 1 ≠ 0 := fun h0 ↦ h1K_ne (by linear_combination -h0)
  have hpr : p * r = 0 := by
    rcases mul_eq_zero.mp (neg_eq_zero.mp hAB.1) with ha1 | ha2
    · have h0 := (mul_eq_zero.mp ha1).resolve_right h1K_ne
      exact (algebraMap K _).injective (by rw [h0, map_zero])
    · have hlin := lin_zero_of_nonconst hKK (a := p * s) (b := -(q * r)) (by
        dsimp only [a2] at ha2; simp only [map_neg]; linear_combination ha2)
      exact (hΔ (by rw [hlin.1, neg_eq_zero.mp hlin.2, sub_self])).elim
  have hqs : q * s = 0 := by
    rcases mul_eq_zero.mp hAB.2 with hb1 | hb2
    · have hlin := lin_zero_of_nonconst hKK (a := -(q * r)) (b := p * s) (by
        dsimp only [b1] at hb1; simp only [map_neg]; linear_combination hb1)
      exact (hΔ (by rw [hlin.2, neg_eq_zero.mp hlin.1, sub_self])).elim
    · have h0 := (mul_eq_zero.mp hb2).resolve_right hK1_ne
      exact (algebraMap K _).injective (by rw [h0, map_zero])
  rcases mul_eq_zero.mp hpr with hp0 | hr0 <;> rcases mul_eq_zero.mp hqs with hq0 | hs0
  · exact (hΔ (by simp [hp0, hq0])).elim
  · exact Or.inr ⟨hp0, hs0⟩
  · exact Or.inl ⟨hq0, hr0⟩
  · exact (hΔ (by simp [hr0, hs0])).elim

/-! ## Step 4: 4-cube `∂₉` + `∂₁₀` extraction and full canonical classification -/

/-- Helper: `mobPull4 (mobPull4 Q (fun _ ↦ γ)) (fun _ ↦ gadj γ) = C (gdet γ ^ 4) * Q`. -/
private theorem mobPull4_gadj_cancel {Q : MvPolynomial (Fin 4) K}
    (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1) (γ : K × K × K × K) :
    mobPull4 (mobPull4 Q (fun _ ↦ γ)) (fun _ ↦ gadj γ) = C (gdet γ ^ 4) * Q := by
  have h := eval4Hom_mobPull4_gadj hQ (canA (.par 1 one_ne_zero)) (canB (.par 1 one_ne_zero)) γ
  have h2 := eval4Hom_mobPull4 (mobPull4_deg_le_one Q (fun _ ↦ γ))
    (canA (.par 1 one_ne_zero)) (canB (.par 1 one_ne_zero)) (fun _ ↦ gadj γ)
  rw [← h2] at h
  have hsig := congrArg (aeval (canSigma (.par (1 : K) one_ne_zero))) h
  rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq,
    aeval_canSigma_eval4Hom (.par 1 one_ne_zero) (mobPull4_deg_le_one _ (fun _ ↦ gadj γ)),
    aeval_canSigma_eval4Hom (.par 1 one_ne_zero) hQ] at hsig
  exact hsig

set_option maxHeartbeats 1200000 in
/-- Helper: chain-rule derivative relation between `Q` at `y` and `Q_can = mobPull4 Q (fun _ ↦ γ)` at `z`. -/
private theorem mobPull4_pderiv_at_zero {F : Type*} [Field F] [Algebra K F]
    {Q : MvPolynomial (Fin 4) K} (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    {γ : K × K × K × K} (hγ : gdet γ ≠ 0)
    (y : Fin 4 → F)
    (hden : ∀ j : Fin 4, algebraMap K F (gadj γ).2.2.1 * y j + algebraMap K F (gadj γ).2.2.2 ≠ 0)
    (hZ0 : aeval (fun j ↦ (algebraMap K F (gadj γ).1 * y j + algebraMap K F (gadj γ).2.1) /
        (algebraMap K F (gadj γ).2.2.1 * y j + algebraMap K F (gadj γ).2.2.2))
        (mobPull4 Q (fun _ ↦ γ)) = 0)
    (k : Fin 4) :
    let Q_can := mobPull4 Q (fun _ ↦ γ)
    let p := (gadj γ).1; let q := (gadj γ).2.1
    let r := (gadj γ).2.2.1; let s := (gadj γ).2.2.2
    let z : Fin 4 → F := fun j ↦ (algebraMap K F p * y j + algebraMap K F q) /
        (algebraMap K F r * y j + algebraMap K F s)
    (∏ j : Fin 4, (algebraMap K F r * y j + algebraMap K F s)) *
      aeval z (pderiv k Q_can) * (algebraMap K F (p * s - q * r) / (algebraMap K F r * y k + algebraMap K F s) ^ 2) =
    algebraMap K F (gdet γ ^ 4) * aeval y (pderiv k Q) := by
  classical
  let Q_can := mobPull4 Q (fun _ ↦ γ)
  let p := (gadj γ).1; let q := (gadj γ).2.1
  let r := (gadj γ).2.2.1; let s := (gadj γ).2.2.2
  let z : Fin 4 → F := fun j ↦ (algebraMap K F p * y j + algebraMap K F q) /
      (algebraMap K F r * y j + algebraMap K F s)
  have hQcan_MA : ∀ j : Fin 4, Q_can.degreeOf j ≤ 1 := mobPull4_deg_le_one Q (fun _ ↦ γ)
  have hmp_inv : mobPull4 Q_can (fun _ ↦ gadj γ) = C (gdet γ ^ 4) * Q := mobPull4_gadj_cancel hQ γ
  have hmp_ev : ∀ (R : MvPolynomial (Fin 4) K), (∀ j, R.degreeOf j ≤ 1) →
      aeval y (mobPull4 R (fun _ ↦ gadj γ)) =
        (∏ j : Fin 4, (algebraMap K F r * y j + algebraMap K F s)) * aeval z R := fun R hR ↦ by
    have hR_sum : R = ∑ S : Finset (Fin 4),
        monomial (∑ j ∈ S, Finsupp.single j 1) (R.coeff (∑ j ∈ S, Finsupp.single j 1)) := by
      ext m; rw [coeff_sum]; simp only [coeff_monomial]
      by_cases hm : m ∈ R.support
      · have hle : ∀ j, m j ≤ 1 := fun j ↦
          (degreeOf_eq_sup j R ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e j) hm).trans (hR j)
        let S0 := Finset.univ.filter (fun j ↦ m j = 1)
        have hS0 : ∑ j ∈ S0, Finsupp.single j 1 = m := by
          ext j; simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
            Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0]
          have hmj := hle j
          by_cases h1 : m j = 1
          · simp [h1]
          · have h0 : m j = 0 := by omega
            simp [h0]
        rw [Finset.sum_eq_single S0]
        · simp [hS0]
        · intro S _ hne; rw [if_neg]; intro heq
          apply hne; ext j; have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
            Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0] at hv ⊢
          by_cases hj : j ∈ S <;> simp [hj] at hv ⊢ <;> omega
        · intro h; exact absurd (mem_univ S0) h
      · rw [notMem_support_iff.mp hm]
        exact (Finset.sum_eq_zero fun S _ ↦ by
          split_ifs with heq
          · rw [heq, notMem_support_iff.mp hm]
          · rfl).symm
    conv_rhs => rw [hR_sum]
    simp only [mobPull4, map_sum, map_mul, map_prod, map_add, aeval_C, aeval_X,
      aeval_monomial, Finsupp.prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hsupp : (∑ j ∈ S, Finsupp.single j (1 : ℕ)).support = S := by
      ext j; simp [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply,
        Finset.sum_boole, Finset.filter_eq']
    have hval : ∀ j ∈ S, (∑ i ∈ S, Finsupp.single i (1 : ℕ)) j = 1 := fun j hj ↦ by
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
        Finset.filter_eq', hj]
    have hprod_rhs : ∏ j ∈ (∑ j ∈ S, Finsupp.single j (1 : ℕ)).support,
        z j ^ (∑ i ∈ S, Finsupp.single i (1 : ℕ)) j = ∏ j ∈ S, z j := by
      rw [hsupp]; exact Finset.prod_congr rfl fun j hj ↦ by rw [hval j hj, pow_one]
    rw [hprod_rhs, ← Finset.prod_mul_prod_compl S (fun j : Fin 4 ↦ algebraMap K F r * y j + algebraMap K F s)]
    have hcancel : (∏ j ∈ S, (algebraMap K F r * y j + algebraMap K F s)) * (∏ j ∈ S, z j) =
        ∏ j ∈ S, (algebraMap K F p * y j + algebraMap K F q) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hden j)
    change algebraMap K F _ * (∏ j ∈ S, (algebraMap K F p * y j + algebraMap K F q)) *
        (∏ j ∈ Sᶜ, (algebraMap K F r * y j + algebraMap K F s)) = _
    rw [← hcancel]; ring
  let Sum1 := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ k ∈ S),
    C (Q_can.coeff (∑ j ∈ S, Finsupp.single j 1)) *
      (∏ j ∈ S.erase k, (C p * X j + C q)) * (∏ j ∈ Sᶜ, (C r * X j + C s))
  let Sum2 := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ k ∉ S),
    C (Q_can.coeff (∑ j ∈ S, Finsupp.single j 1)) *
      (∏ j ∈ S, (C p * X j + C q)) * (∏ j ∈ Sᶜ.erase k, (C r * X j + C s))
  have hmp_split : mobPull4 Q_can (fun _ ↦ gadj γ) =
      Sum1 * (C p * X k + C q) + Sum2 * (C r * X k + C s) := by
    rw [mobPull4, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 4) ↦ k ∈ S)]
    dsimp only [Sum1, Sum2]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun S hS ↦ ?_) (Finset.sum_congr rfl fun S hS ↦ ?_)
    · have hkS := (Finset.mem_filter.mp hS).2
      rw [← Finset.mul_prod_erase S _ hkS]; ring
    · have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_filter.mp hS).2
      rw [← Finset.mul_prod_erase Sᶜ _ hkc]; ring
  have hvars_prod_sub : ∀ (T : Finset (Fin 4)) (f : Fin 4 → MvPolynomial (Fin 4) K),
      (∀ j ∈ T, k ∉ (f j).vars) → k ∉ (∏ j ∈ T, f j).vars := by
    intro T f hf; induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro h; rcases Finset.mem_union.mp (vars_mul _ _ h) with h1 | h2
      · exact hf a (mem_insert_self _ _) h1
      · exact ih (fun j hj ↦ hf j (mem_insert_of_mem hj)) h2
  have hlin_no : ∀ (a b : K) (j : Fin 4), j ≠ k → k ∉ (C a * X j + C b : MvPolynomial (Fin 4) K).vars :=
    fun a b j hjk h ↦ by
      have hsub : (C a * X j + C b : MvPolynomial (Fin 4) K).vars ⊆ {j} :=
        (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [vars_X])) (by simp))
      exact hjk (Finset.mem_singleton.mp (hsub h)).symm
  have hS1_no : k ∉ Sum1.vars := fun h ↦ by
    obtain ⟨S, hS, hmem⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h)
    have hkS := (Finset.mem_filter.mp hS).2
    rcases Finset.mem_union.mp (vars_mul _ _ hmem) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
      · simp at h1a
      · exact hvars_prod_sub (S.erase k) _ (fun j hj ↦ hlin_no p q j (Finset.ne_of_mem_erase hj)) h1b
    · exact hvars_prod_sub Sᶜ _ (fun j hj ↦ hlin_no r s j (fun heq ↦ Finset.mem_compl.mp hj (heq ▸ hkS))) h2
  have hS2_no : k ∉ Sum2.vars := fun h ↦ by
    obtain ⟨S, hS, hmem⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h)
    have hkS := (Finset.mem_filter.mp hS).2
    rcases Finset.mem_union.mp (vars_mul _ _ hmem) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
      · simp at h1a
      · exact hvars_prod_sub S _ (fun j hj ↦ hlin_no p q j (fun heq ↦ hkS (heq ▸ hj))) h1b
    · exact hvars_prod_sub (Sᶜ.erase k) _ (fun j hj ↦ hlin_no r s j (Finset.ne_of_mem_erase hj)) h2
  have hpd_mp : pderiv k (mobPull4 Q_can (fun _ ↦ gadj γ)) = C p * Sum1 + C r * Sum2 := by
    rw [hmp_split]
    simp only [map_add, Derivation.leibniz, smul_eq_mul,
      pderiv_eq_zero_of_notMem_vars hS1_no, pderiv_eq_zero_of_notMem_vars hS2_no,
      pderiv_C, pderiv_X, Pi.single_apply, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    ring
  have hsum_zero : aeval y Sum1 * (algebraMap K F p * y k + algebraMap K F q) +
      aeval y Sum2 * (algebraMap K F r * y k + algebraMap K F s) = 0 := by
    have h0 : aeval y (mobPull4 Q_can (fun _ ↦ gadj γ)) = 0 := by
      rw [hmp_ev Q_can hQcan_MA, hZ0, mul_zero]
    rw [hmp_split] at h0
    simpa [map_add, map_mul, aeval_C, aeval_X] using h0
  have hSum1_eq : aeval y Sum1 * (algebraMap K F r * y k + algebraMap K F s) =
      (∏ j : Fin 4, (algebraMap K F r * y j + algebraMap K F s)) * aeval z (pderiv k Q_can) := by
    have hp_MA : ∀ j : Fin 4, (pderiv k Q_can).degreeOf j ≤ 1 := fun j ↦
      (degreeOf_pderiv_le_self k j Q_can).trans (hQcan_MA j)
    rw [← hmp_ev (pderiv k Q_can) hp_MA]
    have hpoly_eq : Sum1 * (C r * X k + C s) = mobPull4 (pderiv k Q_can) (fun _ ↦ gadj γ) := by
      rw [mobPull4, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin 4) ↦ k ∉ T)]
      have hz : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 4) ↦ ¬ k ∉ T),
          C ((pderiv k Q_can).coeff (∑ j ∈ T, Finsupp.single j 1)) *
            (∏ j ∈ T, (C p * X j + C q)) * (∏ j ∈ Tᶜ, (C r * X j + C s)) = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        have hkT : k ∈ T := not_not.mp (Finset.mem_filter.mp hT).2
        have hc0 : (pderiv k Q_can).coeff (∑ j ∈ T, Finsupp.single j 1) = 0 := by
          by_contra hnz
          exact notMem_vars_pderiv_of_deg_le_one (hQcan_MA k) <| (mem_vars_iff_mem_support k).mpr
            ⟨_, mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr (by
              simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
                Finset.filter_eq', hkT])⟩
        simp [hc0]
      rw [hz, add_zero]
      dsimp only [Sum1]; rw [Finset.sum_mul]
      refine Finset.sum_bij (fun S _ ↦ S.erase k) (fun S _ ↦ by simp) ?_ ?_ ?_
      · intro S1 hS1 S2 hS2 heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hS1).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hS2).2, heq]
      · intro T hT
        exact ⟨insert k T, Finset.mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩,
          Finset.erase_insert (Finset.mem_filter.mp hT).2⟩
      · intro S hS
        have hkS := (Finset.mem_filter.mp hS).2
        have hsum_eq : (∑ j ∈ S.erase k, Finsupp.single j 1) + Finsupp.single k 1 =
            ∑ j ∈ S, Finsupp.single j 1 :=
          Finset.sum_erase_add S (fun j ↦ Finsupp.single j (1 : ℕ)) hkS
        have hcoeff : (pderiv k Q_can).coeff (∑ j ∈ S.erase k, Finsupp.single j 1) =
            Q_can.coeff (∑ j ∈ S, Finsupp.single j 1) := by
          rw [coeff_pderiv, hsum_eq]
          have hval : (∑ j ∈ S.erase k, Finsupp.single j 1 : Fin 4 →₀ ℕ) k = 0 := by
            simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
          simp [hval]
        have hcompl : (S.erase k)ᶜ = insert k Sᶜ := by
          ext j; simp only [mem_compl, mem_erase, mem_insert]; by_cases hjk : j = k <;> simp [hjk]
        rw [hcoeff, hcompl, Finset.prod_insert (by simp [hkS])]; ring
    have hev := congrArg (aeval y) hpoly_eq
    simpa [map_mul, map_add, aeval_C, aeval_X] using hev
  have hpd_ev : algebraMap K F (gdet γ ^ 4) * aeval y (pderiv k Q) =
      algebraMap K F p * aeval y Sum1 + algebraMap K F r * aeval y Sum2 := by
    have h1 := congrArg (fun G ↦ aeval y (pderiv k G)) hmp_inv
    simp only [hpd_mp, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero,
      map_add, map_mul, aeval_C] at h1
    exact h1.symm
  dsimp only [p, q, r, s] at hSum1_eq hpd_ev hsum_zero ⊢
  rw [← hSum1_eq, hpd_ev]
  have hdk := hden k
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero 2 hdk)]
  simp only [map_sub, map_mul]
  linear_combination -algebraMap K F (gadj γ).2.2.1 *
    (algebraMap K F (gadj γ).2.2.1 * y k + algebraMap K F (gadj γ).2.2.2) * hsum_zero

set_option maxHeartbeats 2400000 in
/-- Core Step-4 4-cube extraction: given `P = eval4Hom Q (canA mode) (canB mode)` and `γ` with
`gdet γ ≠ 0`, `Q_can := mobPull4 Q (fun _ ↦ γ)`, `(p, q, r, s) := gadj γ`, produces a cube
`c : Fin 8` and derivations `u_y u_K : Fin 11` such that:
* `Z c k = (p Y c k + q) / (r Y c k + s)` satisfies `aeval (Z c) Q_can = 0` and `r Y c k + s ≠ 0`;
* `∂_{u_y}(Y c 0) = 0`, `∂_{u_y}(Y c 1) = 0`, `∂_{u_y}(Y c 2) ≠ 0`;
* `∂_{u_K}(Y c 0) ≠ 0 ∧ ∂_{u_K}(Y c 1) = 0` OR `∂_{u_K}(Y c 0) = 0 ∧ ∂_{u_K}(Y c 1) ≠ 0`;
* `∂_{u_y}(R_rat c) = 0`, where
  `R_rat c = (Q_can_2 / Q_can_3)(Z c) · (1 or Y c 2 / Y c 3) · ((r Y c 3 + s) / (r Y c 2 + s))²`. -/
private theorem edge2_can_step4_extract [IsAlgClosed K] [CharZero K] (mode : Edge2CanMode K)
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (canA mode) (canB mode))
    (γ : K × K × K × K) (hγ : gdet γ ≠ 0) :
    let Q_can := mobPull4 Q (fun _ ↦ γ)
    let p := (gadj γ).1; let q := (gadj γ).2.1
    let r := (gadj γ).2.2.1; let s := (gadj γ).2.2.2
    let Y (c : Fin 8) (k : Fin 4) : RatF (Fin 11) K :=
      aeval (cubeRestrict P c) (canA mode k) / aeval (cubeRestrict P c) (canB mode k)
    let Z (c : Fin 8) (k : Fin 4) : RatF (Fin 11) K :=
      (algebraMap K _ p * Y c k + algebraMap K _ q) / (algebraMap K _ r * Y c k + algebraMap K _ s)
    let wt (c : Fin 8) : RatF (Fin 11) K :=
      match mode with | .par _ _ => 1 | .hypPos => Y c 2 / Y c 3 | .hypNeg => Y c 2 / Y c 3
    (∀ c k, algebraMap K _ r * Y c k + algebraMap K _ s ≠ 0) ∧
    (∀ c, aeval (Z c) Q_can = 0) ∧
    (∀ c k, aeval (Z c) (pderiv k Q_can) ≠ 0) ∧
    (∀ c k, match mode with | .par _ _ => True | .hypPos => Y c k ≠ 0 | .hypNeg => Y c k ≠ 0) ∧
    ∃ (c : Fin 8) (u_y u_K : Fin 11),
      pderivFrac u_y (Y c 0) = 0 ∧ pderivFrac u_y (Y c 1) = 0 ∧ pderivFrac u_y (Y c 2) ≠ 0 ∧
      ((pderivFrac u_K (Y c 0) ≠ 0 ∧ pderivFrac u_K (Y c 1) = 0) ∨
       (pderivFrac u_K (Y c 0) = 0 ∧ pderivFrac u_K (Y c 1) ≠ 0)) ∧
      pderivFrac u_y ((aeval (Z c) (pderiv 2 Q_can) / aeval (Z c) (pderiv 3 Q_can)) * wt c *
        ((algebraMap K _ r * Y c 3 + algebraMap K _ s) / (algebraMap K _ r * Y c 2 + algebraMap K _ s)) ^ 2) = 0 := by
  classical
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  obtain ⟨hQ_irr, hQ_vars, hB_ne, hdvd_Q⟩ := can_Q_props mode hirr hMA hvars hGA hQ hP
  let Q_can := mobPull4 Q (fun _ ↦ γ)
  let p := (gadj γ).1; let q := (gadj γ).2.1
  let r := (gadj γ).2.2.1; let s := (gadj γ).2.2.2
  let Δ := p * s - q * r
  have hΔ : Δ ≠ 0 := by rwa [show Δ = gdet γ by simp [Δ, p, q, r, s, gadj, gdet]; ring]
  let Y (c : Fin 8) (k : Fin 4) : RatF (Fin 11) K :=
    aeval (cubeRestrict P c) (canA mode k) / aeval (cubeRestrict P c) (canB mode k)
  let Z (c : Fin 8) (k : Fin 4) : RatF (Fin 11) K :=
    (algebraMap K _ p * Y c k + algebraMap K _ q) / (algebraMap K _ r * Y c k + algebraMap K _ s)
  -- `aeval (Y c) Q = 0` and `aeval (Y c) (pderiv k Q) ≠ 0`:
  have hQY : ∀ c : Fin 8, aeval (Y c) Q = 0 := fun c ↦ by
    have h0 : aeval (cubeRestrict P c) (eval4Hom Q (canA mode) (canB mode)) = 0 := by
      rw [← hP]; exact aeval_cubeRestrict_eq_zero hMA hGA c
    rw [aeval_eval4Hom_field hQ (canA mode) (canB mode) (cubeRestrict P c) (hB_ne c)] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hB_ne c j)
  have hQk_ne : ∀ (c : Fin 8) (k : Fin 4), aeval (Y c) (pderiv k Q) ≠ 0 := fun c k h0 ↦ by
    have hd := hdvd_Q c (pderiv k Q) h0
    have hpk_ne : pderiv k Q ≠ 0 := fun hp0 ↦ by
      have hsp := eq_pderiv_mul_X_add_of_deg_le_one (hQ k)
      rw [hp0, zero_mul, zero_add] at hsp
      exact notMem_vars_evalVarZero k Q (hsp ▸ (by rw [hQ_vars]; exact mem_univ k))
    obtain ⟨U, hU⟩ := hd
    have hU0 : U ≠ 0 := fun h ↦ hpk_ne (by rw [hU, h, mul_zero])
    have hdeg := congrArg (degreeOf k) hU
    rw [degreeOf_mul_eq_add hQ_irr.ne_zero hU0] at hdeg
    have hp0 : (pderiv k Q).degreeOf k = 0 :=
      not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr (notMem_vars_pderiv_of_deg_le_one (hQ k)))
    have hQk1 : Q.degreeOf k ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ k)
    omega
  -- `r * Y c k + s ≠ 0` since `C r * X k + C s` is nonzero of 1 variable, so `Q ∤ C r * X k + C s`!
  have hden_ne : ∀ (c : Fin 8) (k : Fin 4), algebraMap K _ r * Y c k + algebraMap K _ s ≠ 0 := fun c k h0 ↦ by
    have hlin_ne : (C r * X k + C s : MvPolynomial (Fin 4) K) ≠ 0 := fun hz ↦ by
      have e0 := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) hz
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : K))) hz
      simp only [map_add, map_mul, eval_C, eval_X, map_zero, Pi.zero_apply, mul_zero, zero_add, mul_one] at e0 e1
      exact hΔ (by simp [Δ, e0, show r = 0 by linear_combination e1 - e0])
    have hev0 : aeval (Y c) (C r * X k + C s) = 0 := by simpa using h0
    obtain ⟨U, hU⟩ := hdvd_Q c (C r * X k + C s) hev0
    have hU0 : U ≠ 0 := fun h ↦ hlin_ne (by rw [hU, h, mul_zero])
    obtain ⟨j, hjk⟩ : ∃ j : Fin 4, j ≠ k := by
      fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    have hdeg := congrArg (degreeOf j) hU
    rw [degreeOf_mul_eq_add hQ_irr.ne_zero hU0] at hdeg
    have hvj : (C r * X k + C s : MvPolynomial (Fin 4) K).degreeOf j = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_add_le j _ _).trans (max_le
        ((degreeOf_C_mul_le _ j r).trans (by simp [degreeOf_X, hjk])) (by simp)))
    have hQj : Q.degreeOf j ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ j)
    omega
  -- `aeval (Z c) Q_can = 0` via `eval4Hom_mobPull4_gadj`!
  have hQcan_Z : ∀ c : Fin 8, aeval (Z c) Q_can = 0 := fun c ↦ by
    have hQcan_MA : ∀ j : Fin 4, Q_can.degreeOf j ≤ 1 := mobPull4_deg_le_one Q (fun _ ↦ γ)
    let A' := fun k ↦ C p * canA mode k + C q * canB mode k
    let B' := fun k ↦ C r * canA mode k + C s * canB mode k
    have hB'_ne : ∀ k : Fin 4, aeval (cubeRestrict P c) (B' k) ≠ 0 := fun k ↦ by
      have h1 : aeval (cubeRestrict P c) (B' k) =
          (algebraMap K _ r * Y c k + algebraMap K _ s) * aeval (cubeRestrict P c) (canB mode k) := by
        dsimp only [B', Y]; simp only [map_add, map_mul, aeval_C]
        field_simp [hB_ne c k]
      rw [h1]; exact mul_ne_zero (hden_ne c k) (hB_ne c k)
    have hZ_eq : (fun k ↦ aeval (cubeRestrict P c) (A' k) / aeval (cubeRestrict P c) (B' k)) = Z c := by
      funext k; dsimp only [A', B', Z, Y]; simp only [map_add, map_mul, aeval_C]
      field_simp [hB_ne c k]
    have hmul := congrArg (aeval (cubeRestrict P c)) (eval4Hom_mobPull4_gadj hQ (canA mode) (canB mode) γ)
    rw [aeval_eval4Hom_field hQcan_MA A' B' (cubeRestrict P c) hB'_ne, hZ_eq,
      map_mul, ← hP, aeval_cubeRestrict_eq_zero hMA hGA c, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hB'_ne j)
  -- Relate `aeval (Y c) (pderiv k Q)` to `aeval (Z c) (pderiv k Q_can)` via `mobPull4_pderiv_at_zero`!
  have hQcan_pderiv_ratio : ∀ (c : Fin 8),
      aeval (Y c) (pderiv 2 Q) / aeval (Y c) (pderiv 3 Q) =
      (aeval (Z c) (pderiv 2 Q_can) / aeval (Z c) (pderiv 3 Q_can)) *
        ((algebraMap K _ r * Y c 3 + algebraMap K _ s) / (algebraMap K _ r * Y c 2 + algebraMap K _ s)) ^ 2 := by
    intro c
    have h2 := mobPull4_pderiv_at_zero hQ hγ (Y c) (hden_ne c) (hQcan_Z c) 2
    have h3 := mobPull4_pderiv_at_zero hQ hγ (Y c) (hden_ne c) (hQcan_Z c) 3
    dsimp only at h2 h3
    have hprod_ne : (∏ j : Fin 4, (algebraMap K _ r * Y c j + algebraMap K _ s)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden_ne c j
    have hΔ' : algebraMap K (RatF (Fin 11) K) Δ ≠ 0 := fun h ↦
      hΔ ((algebraMap K _).injective (by rw [h, map_zero]))
    have hγ4' : algebraMap K (RatF (Fin 11) K) (gdet γ ^ 4) ≠ 0 := fun h ↦
      pow_ne_zero 4 hγ ((algebraMap K _).injective (by rw [h, map_zero]))
    have hQcan3_ne : aeval (Z c) (pderiv 3 Q_can) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_mul] at h3
      exact mul_ne_zero hγ4' (hQk_ne c 3) h3.symm
    rw [div_eq_iff (hQk_ne c 3)]
    have hden2' := hden_ne c 2; have hden3' := hden_ne c 3
    field_simp [hQcan3_ne, hden2']
    have hmul : algebraMap K _ (gdet γ ^ 4) *
        (aeval (Y c) (pderiv 2 Q) * (aeval (Z c) (pderiv 3 Q_can) * (algebraMap K _ r * Y c 2 + algebraMap K _ s) ^ 2) -
         aeval (Z c) (pderiv 2 Q_can) * (algebraMap K _ r * Y c 3 + algebraMap K _ s) ^ 2 * aeval (Y c) (pderiv 3 Q)) = 0 := by
      have h2' : (∏ j : Fin 4, (algebraMap K _ r * Y c j + algebraMap K _ s)) *
          aeval (Z c) (pderiv 2 Q_can) * algebraMap K _ Δ =
          algebraMap K _ (gdet γ ^ 4) * aeval (Y c) (pderiv 2 Q) * (algebraMap K _ r * Y c 2 + algebraMap K _ s) ^ 2 := by
        have := congrArg (· * (algebraMap K _ r * Y c 2 + algebraMap K _ s) ^ 2) h2
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hden2')] at this; linear_combination this
      have h3' : (∏ j : Fin 4, (algebraMap K _ r * Y c j + algebraMap K _ s)) *
          aeval (Z c) (pderiv 3 Q_can) * algebraMap K _ Δ =
          algebraMap K _ (gdet γ ^ 4) * aeval (Y c) (pderiv 3 Q) * (algebraMap K _ r * Y c 3 + algebraMap K _ s) ^ 2 := by
        have := congrArg (· * (algebraMap K _ r * Y c 3 + algebraMap K _ s) ^ 2) h3
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hden3')] at this; linear_combination this
      linear_combination aeval (Z c) (pderiv 3 Q_can) * h2'.symm - aeval (Z c) (pderiv 2 Q_can) * h3'.symm
    have := (mul_eq_zero.mp hmul).resolve_left hγ4'
    linear_combination this
  have hQcan_k_ne : ∀ (c : Fin 8) (k : Fin 4), aeval (Z c) (pderiv k Q_can) ≠ 0 := by
    intro c k h0
    -- Use `Q_can_k = 0 ⇒ aeval (Y c) (pderiv k Q) = 0` via the same `hsplit_k` logic — or just note:
    -- `hQcan_Z` + `Q_can` irreducible? Easier: `Q_can_k` divides? No, we already proved `hQcan_pderiv_ratio` only used `k = 2, 3`;
    -- let's just observe `hmp_inv` differentiates to `pderiv k Q`!
    -- Actually prove `hQcan_k_ne` cleanly: if `aeval (Z c) (pderiv k Q_can) = 0`, then `pderiv k Q_can` pulls back to `0` at `Y c`,
    -- so `Q ∣ mobPull4 (pderiv k Q_can) (fun _ ↦ gadj γ)`!
    -- Wait: `mobPull4 (pderiv k Q_can) (fun _ ↦ gadj γ)` has `degreeOf k = 0` after dividing by `(C r * X k + C s)`!
    -- Specifically, `Q ∣ Sum1 * (C r * X k + C s)` and `Q ∤ C r * X k + C s`, so `Q ∣ Sum1`, which has `k ∉ vars` ⇒ `Sum1 = 0` ⇒ `pderiv k Q_can = 0`!
    have hQcan_MA : ∀ j : Fin 4, Q_can.degreeOf j ≤ 1 := mobPull4_deg_le_one Q (fun _ ↦ γ)
    have hp_MA : ∀ j : Fin 4, (pderiv k Q_can).degreeOf j ≤ 1 := fun j ↦
      (degreeOf_pderiv_le_self k j Q_can).trans (hQcan_MA j)
    -- `aeval (Y c) (mobPull4 (pderiv k Q_can) (fun _ ↦ gadj γ)) = 0`!
    have hmp0 : aeval (Y c) (mobPull4 (pderiv k Q_can) (fun _ ↦ gadj γ)) = 0 := by
      have h1 : ∀ (R : MvPolynomial (Fin 4) K), (∀ j, R.degreeOf j ≤ 1) →
          aeval (Y c) (mobPull4 R (fun _ ↦ gadj γ)) =
            (∏ j : Fin 4, (algebraMap K _ r * Y c j + algebraMap K _ s)) * aeval (Z c) R := by
        intro R hR
        conv_rhs =>
          rw [show R = ∑ S : Finset (Fin 4),
              monomial (∑ j ∈ S, Finsupp.single j 1) (R.coeff (∑ j ∈ S, Finsupp.single j 1)) by
            ext m; rw [coeff_sum]; simp only [coeff_monomial]
            by_cases hm : m ∈ R.support
            · have hle : ∀ j, m j ≤ 1 := fun j ↦
                (degreeOf_eq_sup j R ▸ Finset.le_sup (f := fun e : Fin 4 →₀ ℕ ↦ e j) hm).trans (hR j)
              let S0 := Finset.univ.filter (fun j ↦ m j = 1)
              have hS0 : ∑ j ∈ S0, Finsupp.single j 1 = m := by
                ext j; simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
                  Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0]
                have hmj := hle j
                by_cases h1 : m j = 1
                · simp [h1]
                · have h0 : m j = 0 := by omega
                  simp [h0]
              rw [Finset.sum_eq_single S0]
              · simp [hS0]
              · intro S _ hne; rw [if_neg]; intro heq
                apply hne; ext j; have hv := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) heq
                simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
                  Finset.filter_eq', Finset.mem_filter, mem_univ, true_and, S0] at hv ⊢
                by_cases hj : j ∈ S <;> simp [hj] at hv ⊢ <;> omega
              · intro h; exact absurd (mem_univ S0) h
            · rw [notMem_support_iff.mp hm]
              exact (Finset.sum_eq_zero fun S _ ↦ by
                split_ifs with heq
                · rw [heq, notMem_support_iff.mp hm]
                · rfl).symm]
        simp only [mobPull4, map_sum, map_mul, map_prod, map_add, aeval_C, aeval_X,
          aeval_monomial, Finsupp.prod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hsupp : (∑ j ∈ S, Finsupp.single j (1 : ℕ)).support = S := by
          ext j; simp [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply,
            Finset.filter_eq']
        have hval : ∀ j ∈ S, (∑ i ∈ S, Finsupp.single i (1 : ℕ)) j = 1 := fun j hj ↦ by
          simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
            Finset.filter_eq', hj]
        have hprod_rhs : ∏ j ∈ (∑ j ∈ S, Finsupp.single j (1 : ℕ)).support,
            Z c j ^ (∑ i ∈ S, Finsupp.single i (1 : ℕ)) j = ∏ j ∈ S, Z c j := by
          rw [hsupp]; exact Finset.prod_congr rfl fun j hj ↦ by rw [hval j hj, pow_one]
        rw [hprod_rhs, ← Finset.prod_mul_prod_compl S (fun j : Fin 4 ↦ algebraMap K _ r * Y c j + algebraMap K _ s)]
        have hcancel : (∏ j ∈ S, (algebraMap K _ r * Y c j + algebraMap K _ s)) * (∏ j ∈ S, Z c j) =
            ∏ j ∈ S, (algebraMap K _ p * Y c j + algebraMap K _ q) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hden_ne c j)
        change algebraMap K _ _ * (∏ j ∈ S, (algebraMap K _ p * Y c j + algebraMap K _ q)) *
            (∏ j ∈ Sᶜ, (algebraMap K _ r * Y c j + algebraMap K _ s)) = _
        rw [← hcancel]; ring
      rw [h1 _ hp_MA, h0, mul_zero]
    -- Factor `C r * X k + C s` out of `mobPull4 (pderiv k Q_can) (fun _ ↦ gadj γ)`!
    have hfac_k : mobPull4 (pderiv k Q_can) (fun _ ↦ gadj γ) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ k ∉ S),
          C ((pderiv k Q_can).coeff (∑ j ∈ S, Finsupp.single j 1)) *
            (∏ j ∈ S, (C p * X j + C q)) * (∏ j ∈ Sᶜ.erase k, (C r * X j + C s))) * (C r * X k + C s) := by
      rw [mobPull4, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 4) ↦ k ∉ S)]
      have hz : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 4) ↦ ¬ k ∉ T),
          C ((pderiv k Q_can).coeff (∑ j ∈ T, Finsupp.single j 1)) *
            (∏ j ∈ T, (C p * X j + C q)) * (∏ j ∈ Tᶜ, (C r * X j + C s)) = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        have hkT : k ∈ T := not_not.mp (Finset.mem_filter.mp hT).2
        have hc0 : (pderiv k Q_can).coeff (∑ j ∈ T, Finsupp.single j 1) = 0 := by
          by_contra hnz
          exact notMem_vars_pderiv_of_deg_le_one (hQcan_MA k) <| (mem_vars_iff_mem_support k).mpr
            ⟨_, mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr (by
              simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
                Finset.filter_eq', hkT])⟩
        simp [hc0]
      rw [hz, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr (Finset.mem_filter.mp hS).2
      rw [← Finset.mul_prod_erase Sᶜ _ hkc]; ring
    set Sum0 := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ k ∉ S),
      C ((pderiv k Q_can).coeff (∑ j ∈ S, Finsupp.single j 1)) *
        (∏ j ∈ S, (C p * X j + C q)) * (∏ j ∈ Sᶜ.erase k, (C r * X j + C s))
    rw [hfac_k, map_mul] at hmp0
    have hSum0_ev : aeval (Y c) Sum0 = 0 :=
      (mul_eq_zero.mp hmp0).resolve_right (by simpa [map_add, map_mul, aeval_C, aeval_X] using hden_ne c k)
    obtain ⟨U, hU⟩ := hdvd_Q c Sum0 hSum0_ev
    have hSum0_no : k ∉ Sum0.vars := fun h ↦ by
      have hvars_prod_sub : ∀ (T : Finset (Fin 4)) (f : Fin 4 → MvPolynomial (Fin 4) K),
          (∀ j ∈ T, k ∉ (f j).vars) → k ∉ (∏ j ∈ T, f j).vars := by
        intro T f hf; induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro h'; rcases Finset.mem_union.mp (vars_mul _ _ h') with h1 | h2
          · exact hf a (mem_insert_self _ _) h1
          · exact ih (fun j hj ↦ hf j (mem_insert_of_mem hj)) h2
      have hlin_no : ∀ (a b : K) (j : Fin 4), j ≠ k → k ∉ (C a * X j + C b : MvPolynomial (Fin 4) K).vars :=
        fun a b j hjk h' ↦ by
          have hsub : (C a * X j + C b : MvPolynomial (Fin 4) K).vars ⊆ {j} :=
            (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [vars_X])) (by simp))
          exact hjk (Finset.mem_singleton.mp (hsub h')).symm
      obtain ⟨S, hS, hmem⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h)
      have hkS := (Finset.mem_filter.mp hS).2
      rcases Finset.mem_union.mp (vars_mul _ _ hmem) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
        · simp at h1a
        · exact hvars_prod_sub S _ (fun j hj ↦ hlin_no p q j (fun heq ↦ hkS (heq ▸ hj))) h1b
      · exact hvars_prod_sub (Sᶜ.erase k) _ (fun j hj ↦ hlin_no r s j (Finset.ne_of_mem_erase hj)) h2
    have hSum0_zero : Sum0 = 0 := by
      by_contra hne
      have hU0 : U ≠ 0 := fun h ↦ hne (by rw [hU, h, mul_zero])
      have hd := congrArg (degreeOf k) hU
      rw [degreeOf_mul_eq_add hQ_irr.ne_zero hU0] at hd
      have hS0 : Sum0.degreeOf k = 0 := not_not.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hSum0_no)
      have hQk : Q.degreeOf k ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ k)
      omega
    have hmp_pd0 : mobPull4 (pderiv k Q_can) (fun _ ↦ gadj γ) = 0 := by
      rw [hfac_k, hSum0_zero, zero_mul]
    -- Invert `mobPull4 _ (fun _ ↦ gadj γ)` by `γ` to get `pderiv k Q_can = 0`!
    have hpd0 : pderiv k Q_can = 0 := by
      have h := eval4Hom_mobPull4_gadj hp_MA (canA (.par 1 one_ne_zero)) (canB (.par 1 one_ne_zero)) (gadj γ)
      -- Wait: `gadj (gadj γ) = γ`! Let's check directly:
      have hgadj2 : gadj (gadj γ) = γ := by obtain ⟨a, b, c, d⟩ := γ; simp [gadj]
      have hgdet_adj : gdet (gadj γ) = gdet γ := by obtain ⟨a, b, c, d⟩ := γ; simp [gadj, gdet]; ring
      rw [hgadj2, hgdet_adj, hmp_pd0] at h
      have h0 : eval4Hom (0 : MvPolynomial (Fin 4) K)
          (fun j ↦ C γ.1 * canA (.par 1 one_ne_zero) j + C γ.2.1 * canB (.par 1 one_ne_zero) j)
          (fun j ↦ C γ.2.2.1 * canA (.par 1 one_ne_zero) j + C γ.2.2.2 * canB (.par 1 one_ne_zero) j) = 0 := by
        simp [eval4Hom]
      rw [h0] at h
      have hsig := congrArg (aeval (canSigma (.par (1 : K) one_ne_zero))) h.symm
      rw [map_mul, map_zero, aeval_C, MvPolynomial.algebraMap_eq,
        aeval_canSigma_eval4Hom (.par 1 one_ne_zero) hp_MA] at hsig
      exact (mul_eq_zero.mp hsig).resolve_left (C_ne_zero.mpr (pow_ne_zero 4 hγ))
    -- If `pderiv k Q_can = 0`, then `Q_can` doesn't depend on `X k`, so `C r * X k + C s ∣ mobPull4 Q_can (fun _ ↦ gadj γ) = C (gdet γ^4) * Q`!
    have hdvd_lin : (C r * X k + C s : MvPolynomial (Fin 4) K) ∣ Q := by
      have hmp_inv : mobPull4 Q_can (fun _ ↦ gadj γ) = C (gdet γ ^ 4) * Q := mobPull4_gadj_cancel hQ γ
      have hkn : k ∉ Q_can.vars := by
        have hsp := eq_pderiv_mul_X_add_of_deg_le_one (hQcan_MA k)
        rw [hpd0, zero_mul, zero_add] at hsp
        rw [hsp]; exact notMem_vars_evalVarZero k Q_can
      have hdiv_mp : (C r * X k + C s) ∣ mobPull4 Q_can (fun _ ↦ gadj γ) := by
        rw [mobPull4]; refine Finset.dvd_sum fun S _ ↦ ?_
        by_cases hkS : k ∈ S
        · have hc0 : Q_can.coeff (∑ j ∈ S, Finsupp.single j 1) = 0 := by
            by_contra hnz
            exact hkn <| (mem_vars_iff_mem_support k).mpr
              ⟨_, mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr (by
                simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
                  Finset.filter_eq', hkS])⟩
          simp [hc0]
        · have hkc : k ∈ Sᶜ := Finset.mem_compl.mpr hkS
          rw [← Finset.mul_prod_erase Sᶜ _ hkc]
          exact ⟨C (Q_can.coeff (∑ j ∈ S, Finsupp.single j 1)) *
            (∏ j ∈ S, (C p * X j + C q)) * (∏ j ∈ Sᶜ.erase k, (C r * X j + C s)), by ring⟩
      obtain ⟨W, hW⟩ := hdiv_mp
      rw [hmp_inv] at hW
      refine ⟨C (gdet γ ^ 4)⁻¹ * W, ?_⟩
      have h1 := congrArg (C (gdet γ ^ 4)⁻¹ * ·) hW
      simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero 4 hγ), map_one, one_mul] at h1
      linear_combination h1
    obtain ⟨W, hW⟩ := hdvd_lin
    have h0' := congrArg (aeval (Y c)) hW
    rw [map_mul, hQY c] at h0'
    -- Wait: `aeval (Y c) (C r * X k + C s) ≠ 0` already, so `aeval (Y c) W = 0` ⇒ `Q ∣ W` ⇒ contradiction!
    have hW0 : aeval (Y c) W = 0 :=
      (mul_eq_zero.mp h0'.symm).resolve_left (by simpa [map_add, map_mul, aeval_C, aeval_X] using hden_ne c k)
    obtain ⟨V, hV⟩ := hdvd_Q c W hW0
    rw [hV] at hW
    have h1 : Q * (1 - (C r * X k + C s) * V) = 0 := by linear_combination hW
    have hunit : IsUnit (C r * X k + C s : MvPolynomial (Fin 4) K) :=
      isUnit_iff_exists_inv.mpr ⟨V, by linear_combination -((mul_eq_zero.mp h1).resolve_left hQ_irr.ne_zero)⟩
    -- Wait: `C r * X k + C s` is a unit ⇒ `r = 0` AND `pderiv k Q_can = 0` ⇒ `Q_can` has no `X k` ⇒ `Q = C (gdet γ^4)⁻¹ * mobPull4 Q_can` has NO `X k`!
    have hr0 : r = 0 := by
      obtain ⟨U, hU⟩ := hunit.exists_right_inv
      have hne : (C r * X k + C s : MvPolynomial (Fin 4) K) ≠ 0 := hunit.ne_zero
      have hU0 : U ≠ 0 := fun h ↦ one_ne_zero (by rw [← hU, h, mul_zero])
      have hd := congrArg (degreeOf k) hU
      rw [degreeOf_mul_eq_add hne hU0, degreeOf_one] at hd
      by_contra hr_ne
      have hdeg1 : (C r * X k + C s : MvPolynomial (Fin 4) K).degreeOf k ≠ 0 := by
        intro h0'
        have hmem : k ∈ (C r * X k + C s : MvPolynomial (Fin 4) K).vars := (mem_vars_iff_mem_support k).mpr
          ⟨Finsupp.single k 1, mem_support_iff.mpr (by
            have hne0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single k 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
            simp [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X', coeff_C, hne0, hr_ne]),
            Finsupp.mem_support_iff.mpr (by simp)⟩
        exact mem_vars_iff_degreeOf_ne_zero.mp hmem h0'
      omega
    -- If `r = 0` and `k ∉ Q_can.vars`, then `k ∉ (mobPull4 Q_can (fun _ ↦ gadj γ)).vars`, contradicting `k ∈ Q.vars`!
    have hkn : k ∉ Q_can.vars := by
      have hsp := eq_pderiv_mul_X_add_of_deg_le_one (hQcan_MA k)
      rw [hpd0, zero_mul, zero_add] at hsp
      rw [hsp]; exact notMem_vars_evalVarZero k Q_can
    have hmp_inv : mobPull4 Q_can (fun _ ↦ gadj γ) = C (gdet γ ^ 4) * Q := mobPull4_gadj_cancel hQ γ
    have hQk_not : k ∉ (mobPull4 Q_can (fun _ ↦ gadj γ)).vars := fun h ↦ by
      rw [mobPull4] at h
      obtain ⟨S, -, hmem⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h)
      by_cases hkS : k ∈ S
      · have hc0 : Q_can.coeff (∑ j ∈ S, Finsupp.single j 1) = 0 := by
          by_contra hnz
          exact hkn <| (mem_vars_iff_mem_support k).mpr
            ⟨_, mem_support_iff.mpr hnz, Finsupp.mem_support_iff.mpr (by
              simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
                Finset.filter_eq', hkS])⟩
        simp [hc0] at hmem
      · have hvars_prod_sub : ∀ (T : Finset (Fin 4)) (f : Fin 4 → MvPolynomial (Fin 4) K),
            (∀ j ∈ T, k ∉ (f j).vars) → k ∉ (∏ j ∈ T, f j).vars := by
          intro T f hf; induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            intro h'; rcases Finset.mem_union.mp (vars_mul _ _ h') with h1 | h2
            · exact hf a (mem_insert_self _ _) h1
            · exact ih (fun j hj ↦ hf j (mem_insert_of_mem hj)) h2
        have hlin_no : ∀ (a b : K) (j : Fin 4), j ≠ k → k ∉ (C a * X j + C b : MvPolynomial (Fin 4) K).vars :=
          fun a b j hjk h' ↦ by
            have hsub : (C a * X j + C b : MvPolynomial (Fin 4) K).vars ⊆ {j} :=
              (vars_add_subset _ _).trans (union_subset ((vars_mul _ _).trans (by simp [vars_X])) (by simp))
            exact hjk (Finset.mem_singleton.mp (hsub h')).symm
        rcases Finset.mem_union.mp (vars_mul _ _ hmem) with h1 | h2
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
          · simp at h1a
          · exact hvars_prod_sub S _ (fun j hj ↦ hlin_no p q j (fun heq ↦ hkS (heq ▸ hj))) h1b
        · exact hvars_prod_sub Sᶜ _ (fun j _ ↦ by
            by_cases hjk : j = k
            · subst hjk; rw [show (gadj γ).2.2.1 = 0 from hr0]; simp
            · exact hlin_no (gadj γ).2.2.1 (gadj γ).2.2.2 j hjk) h2
    rw [hmp_inv] at hQk_not
    have hCvars : (C (gdet γ ^ 4) * Q).vars = Q.vars := by
      ext v; simp only [mem_vars_iff_degreeOf_ne_zero]
      rw [degreeOf_mul_eq_add (C_ne_zero.mpr (pow_ne_zero 4 hγ)) hQ_irr.ne_zero, degreeOf_C, zero_add]
    rw [hCvars, hQ_vars] at hQk_not
    exact hQk_not (mem_univ k)
  -- Nonvanishing of `solCoord P i` and of `Y c k` in `hypPos` / `hypNeg`:
  have hsol_ne : ∀ i : Fin 16, solCoord P i ≠ 0 := fun i ↦ by
    have hex : ∀ j : Fin 16, ∃ c s, cubeVertex c s = j := by decide
    obtain ⟨c, s, rfl⟩ := hex i
    obtain ⟨v, hv⟩ : ∃ v : Fin 8, v ≠ s := by
      fin_cases s <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    simpa [cubeRestrict] using aeval_cubeRestrict_ne_zero_of_notMem hirr hMA hvars hGA c
      (X_ne_zero (R := K) s) (fun h' ↦ hv (by simpa [vars_X] using h'))
  have hY_hyp_ne : ∀ c k, match mode with | .par _ _ => True | .hypPos => Y c k ≠ 0 | .hypNeg => Y c k ≠ 0 := by
    intro c k; cases mode with
    | par _ _ => trivial
    | hypPos => simp only [Y, canA, canB, map_mul, map_one, div_one, aeval_X]; exact mul_ne_zero (hsol_ne _) (hsol_ne _)
    | hypNeg => simp only [Y, canA, canB, aeval_X]; exact div_ne_zero (hsol_ne _) (hsol_ne _)
  -- Now do the `∂₉` (`x₂₄`) computation on Cubes `4, 3, 1, 6`!
  have hchain : ∀ (u : Fin 11) (c : Fin 8),
      ∑ k : Fin 4, aeval (Y c) (pderiv k Q) * pderivFrac u (Y c k) = 0 := fun u c ↦ by
    have := congrArg (pderivFrac u) (hQY c)
    rwa [pderivFrac_aeval, pderivFrac_zero] at this
  have hY_formula : ∀ (c : Fin 8) (k : Fin 4),
      let x := cubeRestrict P c (edge2Pair k).1
      let y := cubeRestrict P c (edge2Pair k).2
      match mode with
      | .par c0 _ => Y c k = algebraMap K _ c0 * x + y
      | .hypPos => Y c k = x * y
      | .hypNeg => Y c k = x / y := fun c k ↦ by cases mode <;> simp [Y, canA, canB]
  have hd_init : ∀ (u : Fin 11) (i : Fin 16), i.val < 11 → i.val ≠ u.val → pderivFrac u (solCoord P i) = 0 := by
    intro u i hi hne
    have heq : solCoord P i = toRat (X ⟨i.val, hi⟩ : MvPolynomial (Fin 11) K) := by
      fin_cases i <;> first | exact absurd hi (by decide) | rfl
    rw [heq, pderivFrac_X]
    exact if_neg (fun h ↦ hne (congrArg Fin.val h))
  have hd_self : ∀ (u : Fin 11), pderivFrac u (solCoord P ⟨u.val, by omega⟩) = 1 := fun u ↦ by
    have heq : solCoord P ⟨u.val, by omega⟩ = toRat (X u : MvPolynomial (Fin 11) K) := by
      fin_cases u <;> rfl
    rw [heq, pderivFrac_X, if_pos rfl]
  have hdY_zero : ∀ (u : Fin 11) (c : Fin 8) (k : Fin 4),
      pderivFrac u (cubeRestrict P c (edge2Pair k).1) = 0 →
      pderivFrac u (cubeRestrict P c (edge2Pair k).2) = 0 →
      pderivFrac u (Y c k) = 0 := fun u c k h1 h2 ↦ by
    have hf := hY_formula c k
    cases mode with
    | par c0 _ => dsimp only at hf; rw [hf]; simp [pderivFrac_add, pderivFrac_mul, pderivFrac_C, h1, h2]
    | hypPos => dsimp only at hf; rw [hf]; simp [pderivFrac_mul, h1, h2]
    | hypNeg => dsimp only at hf; rw [hf]; simp [pderivFrac_div, h1, h2]
  have hd9_9 : pderivFrac 9 (solCoord P 9) = 1 := hd_self 9
  have hd9_11 : pderivFrac 9 (solCoord P 11) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 9 0 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  have hd9_13 : pderivFrac 9 (solCoord P 13) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 9 2 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  have hd10_10 : pderivFrac 10 (solCoord P 10) = 1 := hd_self 10
  have hd10_11 : pderivFrac 10 (solCoord P 11) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 10 0 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  have hd10_12 : pderivFrac 10 (solCoord P 12) = 0 :=
    pderivFrac_solCoord_lower_eq_zero hreg 10 1 (fun s hs ↦ by fin_cases s <;> first | exact (hs rfl).elim | decide)
  -- `∂₉` kills `Y 4 0, Y 4 1, Y 4 2` ⇒ `∂₉(Y 4 3) = 0`!
  have hd9_Y43 : pderivFrac 9 (Y 4 3) = 0 := by
    have hc := hchain 9 4; rw [Fin.sum_univ_four] at hc
    have h0 := hdY_zero 9 4 0 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 1 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 6 (by decide) (by decide))
    have h1 := hdY_zero 9 4 1 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 5 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd9_11)
    have h2 := hdY_zero 9 4 2 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 7 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd9_13)
    rw [h0, h1, h2] at hc; simp only [mul_zero, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hQk_ne 4 3)
  -- `∂₉` kills `Y 3 0, Y 3 1, Y 3 2` ⇒ `∂₉(Y 3 3) = 0`!
  have hd9_Y33 : pderivFrac 9 (Y 3 3) = 0 := by
    have hc := hchain 9 3; rw [Fin.sum_univ_four] at hc
    have h0 := hdY_zero 9 3 0 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 0 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 3 (by decide) (by decide))
    have h1 := hdY_zero 9 3 1 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 2 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 8 (by decide) (by decide))
    have h2 := hdY_zero 9 3 2 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 4 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 10 (by decide) (by decide))
    rw [h0, h1, h2] at hc; simp only [mul_zero, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left (hQk_ne 3 3)
  -- `∂₉` on C1 and C6:
  have hc1_9 : aeval (Y 1) (pderiv 2 Q) * pderivFrac 9 (Y 1 2) +
      aeval (Y 1) (pderiv 3 Q) * pderivFrac 9 (Y 1 3) = 0 := by
    have hc := hchain 9 1; rw [Fin.sum_univ_four] at hc
    have h0 := hdY_zero 9 1 0 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 0 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 2 (by decide) (by decide))
    have h1 := hdY_zero 9 1 1 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 1 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 5 (by decide) (by decide))
    rw [h0, h1] at hc; linear_combination hc
  have hc6_9 : aeval (Y 6) (pderiv 2 Q) * pderivFrac 9 (Y 6 2) +
      aeval (Y 6) (pderiv 3 Q) * pderivFrac 9 (Y 6 3) = 0 := by
    have hc := hchain 9 6; rw [Fin.sum_univ_four] at hc
    have h0 := hdY_zero 9 6 0 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 3 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 8 (by decide) (by decide))
    have h1 := hdY_zero 9 6 1 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 9 6 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd9_11)
    rw [h0, h1] at hc; linear_combination hc
  let wt (c : Fin 8) : RatF (Fin 11) K :=
    match mode with | .par _ _ => 1 | .hypPos => Y c 2 / Y c 3 | .hypNeg => Y c 2 / Y c 3
  -- Equate `∂₉(x₁₂₃₄)` from C1+C4 vs C3+C6 ⇒ `(Q_2 / Q_3)(Y 1) * wt 1 = (Q_2 / Q_3)(Y 6) * wt 6`!
  have h16_eq : (aeval (Y 1) (pderiv 2 Q) / aeval (Y 1) (pderiv 3 Q)) * wt 1 =
      (aeval (Y 6) (pderiv 2 Q) / aeval (Y 6) (pderiv 3 Q)) * wt 6 := by
    cases mode with
    | par c0 hc0 =>
      have h43 : Y 4 3 = algebraMap K _ c0 * solCoord P 12 + solCoord P 15 := hY_formula 4 3
      have h33 : Y 3 3 = algebraMap K _ c0 * solCoord P 9 + solCoord P 14 := hY_formula 3 3
      have h12 : Y 1 2 = algebraMap K _ c0 * solCoord P 4 + solCoord P 9 := hY_formula 1 2
      have h13 : Y 1 3 = algebraMap K _ c0 * solCoord P 7 + solCoord P 12 := hY_formula 1 3
      have h62 : Y 6 2 = algebraMap K _ c0 * solCoord P 10 + solCoord P 14 := hY_formula 6 2
      have h63 : Y 6 3 = algebraMap K _ c0 * solCoord P 13 + solCoord P 15 := hY_formula 6 3
      have hc0' : algebraMap K (RatF (Fin 11) K) c0 ≠ 0 := fun h ↦
        hc0 ((algebraMap K _).injective (by rw [h, map_zero]))
      rw [h43, pderivFrac_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add] at hd9_Y43
      rw [h33, pderivFrac_add, pderivFrac_mul, pderivFrac_C, zero_mul, zero_add, hd9_9, mul_one] at hd9_Y33
      have hd12 : pderivFrac 9 (Y 1 2) = 1 := by
        rw [h12, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd_init 9 4 (by decide) (by decide), hd9_9]; simp
      have hd13 : pderivFrac 9 (Y 1 3) = pderivFrac 9 (solCoord P 12) := by
        rw [h13, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd_init 9 7 (by decide) (by decide)]; simp
      have hd62 : pderivFrac 9 (Y 6 2) = -algebraMap K _ c0 := by
        rw [h62, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd_init 9 10 (by decide) (by decide)]
        linear_combination hd9_Y33
      have hd63 : pderivFrac 9 (Y 6 3) = pderivFrac 9 (solCoord P 15) := by
        rw [h63, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd9_13]; simp
      rw [hd12, hd13] at hc1_9; rw [hd62, hd63] at hc6_9
      dsimp only [wt]; simp only [mul_one]
      rw [div_eq_div_iff (hQk_ne 1 3) (hQk_ne 6 3)]
      have hmul : algebraMap K _ c0 *
          (aeval (Y 1) (pderiv 2 Q) * aeval (Y 6) (pderiv 3 Q) -
           aeval (Y 6) (pderiv 2 Q) * aeval (Y 1) (pderiv 3 Q)) = 0 := by
        linear_combination algebraMap K _ c0 * aeval (Y 6) (pderiv 3 Q) * hc1_9 +
          aeval (Y 1) (pderiv 3 Q) * hc6_9 - aeval (Y 1) (pderiv 3 Q) * aeval (Y 6) (pderiv 3 Q) * hd9_Y43
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0')
    | hypPos =>
      have h43 : Y 4 3 = solCoord P 12 * solCoord P 15 := hY_formula 4 3
      have h33 : Y 3 3 = solCoord P 9 * solCoord P 14 := hY_formula 3 3
      have h12 : Y 1 2 = solCoord P 4 * solCoord P 9 := hY_formula 1 2
      have h13 : Y 1 3 = solCoord P 7 * solCoord P 12 := hY_formula 1 3
      have h62 : Y 6 2 = solCoord P 10 * solCoord P 14 := hY_formula 6 2
      have h63 : Y 6 3 = solCoord P 13 * solCoord P 15 := hY_formula 6 3
      rw [h43, pderivFrac_mul] at hd9_Y43
      rw [h33, pderivFrac_mul, hd9_9, one_mul] at hd9_Y33
      have hd12 : pderivFrac 9 (Y 1 2) = Y 1 2 / solCoord P 9 := by
        rw [h12, pderivFrac_mul, hd_init 9 4 (by decide) (by decide), hd9_9]
        have h9 := hsol_ne 9; field_simp [h9]; ring
      have hd13 : pderivFrac 9 (Y 1 3) = Y 1 3 * (pderivFrac 9 (solCoord P 12) / solCoord P 12) := by
        rw [h13, pderivFrac_mul, hd_init 9 7 (by decide) (by decide)]
        have h12' := hsol_ne 12; field_simp [h12']; ring
      have hd62 : pderivFrac 9 (Y 6 2) = -Y 6 2 / solCoord P 9 := by
        rw [h62, pderivFrac_mul, hd_init 9 10 (by decide) (by decide)]
        have h9 := hsol_ne 9; have h14 := hsol_ne 14; field_simp [h9, h14]
        linear_combination solCoord P 10 * hd9_Y33
      have hd63 : pderivFrac 9 (Y 6 3) = Y 6 3 * (pderivFrac 9 (solCoord P 15) / solCoord P 15) := by
        rw [h63, pderivFrac_mul, hd9_13]
        have h15 := hsol_ne 15; field_simp [h15]; ring
      rw [hd12, hd13] at hc1_9; rw [hd62, hd63] at hc6_9
      dsimp only [wt]
      have h9 := hsol_ne 9; have h12' := hsol_ne 12; have h15 := hsol_ne 15
      have hY13 := hY_hyp_ne 1 3; have hY63 := hY_hyp_ne 6 3
      field_simp [hQk_ne 1 3, hQk_ne 6 3, hY13, hY63]
      have h1' : aeval (Y 1) (pderiv 2 Q) * Y 1 2 * solCoord P 12 +
          aeval (Y 1) (pderiv 3 Q) * Y 1 3 * solCoord P 9 * pderivFrac 9 (solCoord P 12) = 0 := by
        have := congrArg (· * (solCoord P 9 * solCoord P 12)) hc1_9
        field_simp [h9, h12'] at this; linear_combination this
      have h6' : -aeval (Y 6) (pderiv 2 Q) * Y 6 2 * solCoord P 15 +
          aeval (Y 6) (pderiv 3 Q) * Y 6 3 * solCoord P 9 * pderivFrac 9 (solCoord P 15) = 0 := by
        have := congrArg (· * (solCoord P 9 * solCoord P 15)) hc6_9
        field_simp [h9, h15] at this; linear_combination this
      have hmul : solCoord P 12 * solCoord P 15 *
          (aeval (Y 1) (pderiv 2 Q) * Y 1 2 * (aeval (Y 6) (pderiv 3 Q) * Y 6 3) -
           aeval (Y 6) (pderiv 2 Q) * Y 6 2 * (aeval (Y 1) (pderiv 3 Q) * Y 1 3)) = 0 := by
        linear_combination
          aeval (Y 6) (pderiv 3 Q) * Y 6 3 * solCoord P 15 * h1' +
          aeval (Y 1) (pderiv 3 Q) * Y 1 3 * solCoord P 12 * h6' -
          aeval (Y 1) (pderiv 3 Q) * Y 1 3 * aeval (Y 6) (pderiv 3 Q) * Y 6 3 * solCoord P 9 * hd9_Y43
      linear_combination (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h12' h15)
    | hypNeg =>
      have h43 : Y 4 3 = solCoord P 12 / solCoord P 15 := hY_formula 4 3
      have h33 : Y 3 3 = solCoord P 9 / solCoord P 14 := hY_formula 3 3
      have h12 : Y 1 2 = solCoord P 4 / solCoord P 9 := hY_formula 1 2
      have h13 : Y 1 3 = solCoord P 7 / solCoord P 12 := hY_formula 1 3
      have h62 : Y 6 2 = solCoord P 10 / solCoord P 14 := hY_formula 6 2
      have h63 : Y 6 3 = solCoord P 13 / solCoord P 15 := hY_formula 6 3
      rw [h43, pderivFrac_div, div_eq_zero_iff] at hd9_Y43
      have hd9_43 := hd9_Y43.resolve_right (pow_ne_zero 2 (hsol_ne 15))
      rw [h33, pderivFrac_div, hd9_9, one_mul, div_eq_zero_iff] at hd9_Y33
      have hd9_33 := hd9_Y33.resolve_right (pow_ne_zero 2 (hsol_ne 14))
      have hd12 : pderivFrac 9 (Y 1 2) = -Y 1 2 / solCoord P 9 := by
        rw [h12, pderivFrac_div, hd_init 9 4 (by decide) (by decide), hd9_9]
        have h9 := hsol_ne 9; field_simp [h9]; ring
      have hd13 : pderivFrac 9 (Y 1 3) = -Y 1 3 * (pderivFrac 9 (solCoord P 12) / solCoord P 12) := by
        rw [h13, pderivFrac_div, hd_init 9 7 (by decide) (by decide)]
        have h12' := hsol_ne 12; field_simp [h12']; ring
      have hd62 : pderivFrac 9 (Y 6 2) = -Y 6 2 / solCoord P 9 := by
        rw [h62, pderivFrac_div, hd_init 9 10 (by decide) (by decide)]
        have h9 := hsol_ne 9; have h14 := hsol_ne 14; field_simp [h9, h14]
        linear_combination solCoord P 10 * hd9_33
      have hd63 : pderivFrac 9 (Y 6 3) = -Y 6 3 * (pderivFrac 9 (solCoord P 15) / solCoord P 15) := by
        rw [h63, pderivFrac_div, hd9_13]
        have h15 := hsol_ne 15; field_simp [h15]; ring
      rw [hd12, hd13] at hc1_9; rw [hd62, hd63] at hc6_9
      dsimp only [wt]
      have h9 := hsol_ne 9; have h12' := hsol_ne 12; have h15 := hsol_ne 15
      have hY13 := hY_hyp_ne 1 3; have hY63 := hY_hyp_ne 6 3
      field_simp [hQk_ne 1 3, hQk_ne 6 3, hY13, hY63]
      have h1' : -aeval (Y 1) (pderiv 2 Q) * Y 1 2 * solCoord P 12 -
          aeval (Y 1) (pderiv 3 Q) * Y 1 3 * solCoord P 9 * pderivFrac 9 (solCoord P 12) = 0 := by
        have := congrArg (· * (solCoord P 9 * solCoord P 12)) hc1_9
        field_simp [h9, h12'] at this; linear_combination this
      have h6' : -aeval (Y 6) (pderiv 2 Q) * Y 6 2 * solCoord P 15 -
          aeval (Y 6) (pderiv 3 Q) * Y 6 3 * solCoord P 9 * pderivFrac 9 (solCoord P 15) = 0 := by
        have := congrArg (· * (solCoord P 9 * solCoord P 15)) hc6_9
        field_simp [h9, h15] at this; linear_combination this
      have hmul : solCoord P 12 * solCoord P 15 *
          (aeval (Y 1) (pderiv 2 Q) * Y 1 2 * (aeval (Y 6) (pderiv 3 Q) * Y 6 3) -
           aeval (Y 6) (pderiv 2 Q) * Y 6 2 * (aeval (Y 1) (pderiv 3 Q) * Y 1 3)) = 0 := by
        linear_combination
          -(aeval (Y 6) (pderiv 3 Q) * Y 6 3 * solCoord P 15 * h1') +
          aeval (Y 1) (pderiv 3 Q) * Y 1 3 * solCoord P 12 * h6' -
          aeval (Y 1) (pderiv 3 Q) * Y 1 3 * aeval (Y 6) (pderiv 3 Q) * Y 6 3 * solCoord P 9 * hd9_43
      linear_combination (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h12' h15)
  -- Rewrite `h16_eq` in terms of `Q_can` via `hQcan_pderiv_ratio`:
  have h16_can :
      (aeval (Z 1) (pderiv 2 Q_can) / aeval (Z 1) (pderiv 3 Q_can)) * wt 1 *
        ((algebraMap K _ r * Y 1 3 + algebraMap K _ s) / (algebraMap K _ r * Y 1 2 + algebraMap K _ s)) ^ 2 =
      (aeval (Z 6) (pderiv 2 Q_can) / aeval (Z 6) (pderiv 3 Q_can)) * wt 6 *
        ((algebraMap K _ r * Y 6 3 + algebraMap K _ s) / (algebraMap K _ r * Y 6 2 + algebraMap K _ s)) ^ 2 := by
    rw [hQcan_pderiv_ratio 1, hQcan_pderiv_ratio 6] at h16_eq
    linear_combination h16_eq
  -- Case split on `pderivFrac 10 (Y 6 2) = 0`!
  refine ⟨hden_ne, hQcan_Z, hQcan_k_ne, hY_hyp_ne, ?_⟩
  by_cases hd10_Y62 : pderivFrac 10 (Y 6 2) = 0
  · -- **Case B (`∂₁₀(Y 6 2) = 0`)**: on C3 (`∂₁₀`), `(Q_2/Q_3)(Y 3) * wt 3 = const`, so `∂₄(R_rat 3) = 0`!
    have hd10_Y30 := hdY_zero 10 3 0 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 0 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 3 (by decide) (by decide))
    have hd10_Y31 := hdY_zero 10 3 1 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 2 (by decide) (by decide))
      (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 8 (by decide) (by decide))
    have hc3_10 : aeval (Y 3) (pderiv 2 Q) * pderivFrac 10 (Y 3 2) +
        aeval (Y 3) (pderiv 3 Q) * pderivFrac 10 (Y 3 3) = 0 := by
      have hc := hchain 10 3; rw [Fin.sum_univ_four, hd10_Y30, hd10_Y31] at hc; linear_combination hc
    have hR3_const : ∃ κ : K, (aeval (Y 3) (pderiv 2 Q) / aeval (Y 3) (pderiv 3 Q)) * wt 3 = algebraMap K _ κ := by
      cases mode with
      | par c0 _ =>
        have h62 : Y 6 2 = algebraMap K _ c0 * solCoord P 10 + solCoord P 14 := hY_formula 6 2
        have h32 : Y 3 2 = algebraMap K _ c0 * solCoord P 4 + solCoord P 10 := hY_formula 3 2
        have h33 : Y 3 3 = algebraMap K _ c0 * solCoord P 9 + solCoord P 14 := hY_formula 3 3
        refine ⟨c0, ?_⟩
        rw [h62, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd10_10, zero_mul, zero_add, mul_one] at hd10_Y62
        have hd32 : pderivFrac 10 (Y 3 2) = 1 := by
          rw [h32, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd_init 10 4 (by decide) (by decide), hd10_10]; simp
        have hd33 : pderivFrac 10 (Y 3 3) = -algebraMap K _ c0 := by
          rw [h33, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd_init 10 9 (by decide) (by decide)]
          linear_combination hd10_Y62
        rw [hd32, hd33] at hc3_10
        dsimp only [wt]; rw [mul_one, div_eq_iff (hQk_ne 3 3)]
        linear_combination hc3_10
      | hypPos =>
        have h62 : Y 6 2 = solCoord P 10 * solCoord P 14 := hY_formula 6 2
        have h32 : Y 3 2 = solCoord P 4 * solCoord P 10 := hY_formula 3 2
        have h33 : Y 3 3 = solCoord P 9 * solCoord P 14 := hY_formula 3 3
        refine ⟨1, ?_⟩
        rw [h62, pderivFrac_mul, hd10_10, one_mul] at hd10_Y62
        have hd32 : pderivFrac 10 (Y 3 2) = Y 3 2 / solCoord P 10 := by
          rw [h32, pderivFrac_mul, hd_init 10 4 (by decide) (by decide), hd10_10]
          have h10 := hsol_ne 10; field_simp [h10]; ring
        have hd33 : pderivFrac 10 (Y 3 3) = -Y 3 3 / solCoord P 10 := by
          rw [h33, pderivFrac_mul, hd_init 10 9 (by decide) (by decide)]
          have h10 := hsol_ne 10; have h14 := hsol_ne 14; field_simp [h10, h14]
          linear_combination solCoord P 9 * hd10_Y62
        rw [hd32, hd33] at hc3_10
        dsimp only [wt]; simp only [map_one]
        have h10 := hsol_ne 10; have hY33 := hY_hyp_ne 3 3
        field_simp [hQk_ne 3 3, hY33]
        have := congrArg (· * solCoord P 10) hc3_10
        field_simp [h10] at this; linear_combination this
      | hypNeg =>
        have h62 : Y 6 2 = solCoord P 10 / solCoord P 14 := hY_formula 6 2
        have h32 : Y 3 2 = solCoord P 4 / solCoord P 10 := hY_formula 3 2
        have h33 : Y 3 3 = solCoord P 9 / solCoord P 14 := hY_formula 3 3
        refine ⟨-1, ?_⟩
        rw [h62, pderivFrac_div, hd10_10, one_mul, div_eq_zero_iff] at hd10_Y62
        have hnum := hd10_Y62.resolve_right (pow_ne_zero 2 (hsol_ne 14))
        have hd32 : pderivFrac 10 (Y 3 2) = -Y 3 2 / solCoord P 10 := by
          rw [h32, pderivFrac_div, hd_init 10 4 (by decide) (by decide), hd10_10]
          have h10 := hsol_ne 10; field_simp [h10]; ring
        have hd33 : pderivFrac 10 (Y 3 3) = -Y 3 3 / solCoord P 10 := by
          rw [h33, pderivFrac_div, hd_init 10 9 (by decide) (by decide)]
          have h10 := hsol_ne 10; have h14 := hsol_ne 14; field_simp [h10, h14]
          linear_combination solCoord P 9 * hnum
        rw [hd32, hd33] at hc3_10
        dsimp only [wt]; simp only [map_neg, map_one]
        have h10 := hsol_ne 10; have hY33 := hY_hyp_ne 3 3
        field_simp [hQk_ne 3 3, hY33]
        have := congrArg (· * solCoord P 10) hc3_10
        field_simp [h10] at this; linear_combination -this
    obtain ⟨κ, hκ⟩ := hR3_const
    rw [hQcan_pderiv_ratio 3] at hκ
    refine ⟨3, 4, 0, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩, ?_⟩
    · exact hdY_zero 4 3 0 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 4 0 (by decide) (by decide))
        (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 4 3 (by decide) (by decide))
    · exact hdY_zero 4 3 1 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 4 2 (by decide) (by decide))
        (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 4 8 (by decide) (by decide))
    · change pderivFrac 4 (Y 3 2) ≠ 0
      have h4 : pderivFrac 4 (solCoord P 4) = 1 := hd_self 4
      have h10 := hd_init 4 10 (by decide) (by decide)
      cases mode with
      | par c0 hc0 =>
        have hf : Y 3 2 = algebraMap K _ c0 * solCoord P 4 + solCoord P 10 := hY_formula 3 2
        rw [hf, pderivFrac_add, pderivFrac_mul, pderivFrac_C, h4, h10]; simp [hc0]
      | hypPos =>
        have hf : Y 3 2 = solCoord P 4 * solCoord P 10 := hY_formula 3 2
        rw [hf, pderivFrac_mul, h4, h10]; simp [hsol_ne 10]
      | hypNeg =>
        have hf : Y 3 2 = solCoord P 4 / solCoord P 10 := hY_formula 3 2
        rw [hf, pderivFrac_div, h4, h10]; simp [hsol_ne 10]
    · change pderivFrac 0 (Y 3 0) ≠ 0
      have h0 : pderivFrac 0 (solCoord P 0) = 1 := hd_self 0
      have h3 := hd_init 0 3 (by decide) (by decide)
      cases mode with
      | par c0 hc0 =>
        have hf : Y 3 0 = algebraMap K _ c0 * solCoord P 0 + solCoord P 3 := hY_formula 3 0
        rw [hf, pderivFrac_add, pderivFrac_mul, pderivFrac_C, h0, h3]; simp [hc0]
      | hypPos =>
        have hf : Y 3 0 = solCoord P 0 * solCoord P 3 := hY_formula 3 0
        rw [hf, pderivFrac_mul, h0, h3]; simp [hsol_ne 3]
      | hypNeg =>
        have hf : Y 3 0 = solCoord P 0 / solCoord P 3 := hY_formula 3 0
        rw [hf, pderivFrac_div, h0, h3]; simp [hsol_ne 3]
    · exact hdY_zero 0 3 1 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 0 2 (by decide) (by decide))
        (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 0 8 (by decide) (by decide))
    · have heq : (aeval (Z 3) (pderiv 2 Q_can) / aeval (Z 3) (pderiv 3 Q_can)) * wt 3 *
          ((algebraMap K _ r * Y 3 3 + algebraMap K _ s) / (algebraMap K _ r * Y 3 2 + algebraMap K _ s)) ^ 2 =
          algebraMap K _ κ := by linear_combination hκ
      have hd0 : pderivFrac 4 ((aeval (Z 3) (pderiv 2 Q_can) / aeval (Z 3) (pderiv 3 Q_can)) * wt 3 *
          ((algebraMap K _ r * Y 3 3 + algebraMap K _ s) / (algebraMap K _ r * Y 3 2 + algebraMap K _ s)) ^ 2) = 0 := by
        rw [heq, pderivFrac_C]
      cases mode <;> exact hd0
  · -- **Case A (`∂₁₀(Y 6 2) ≠ 0`)**: differentiate `h16_can` w.r.t. `∂₁₀` (`LHS` is independent of `x₃₄`)!
    have hd10_Y1 : ∀ k : Fin 4, pderivFrac 10 (Y 1 k) = 0 := fun k ↦ by
      fin_cases k
      · exact hdY_zero 10 1 0 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 0 (by decide) (by decide))
          (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 2 (by decide) (by decide))
      · exact hdY_zero 10 1 1 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 1 (by decide) (by decide))
          (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 5 (by decide) (by decide))
      · exact hdY_zero 10 1 2 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 4 (by decide) (by decide))
          (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 9 (by decide) (by decide))
      · exact hdY_zero 10 1 3 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 7 (by decide) (by decide))
          (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd10_12)
    have hd10_Z1 : ∀ k : Fin 4, pderivFrac 10 (Z 1 k) = 0 := fun k ↦ by
      dsimp only [Z]
      simp [pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hd10_Y1 k]
    have hd10_lhs : pderivFrac 10 ((aeval (Z 1) (pderiv 2 Q_can) / aeval (Z 1) (pderiv 3 Q_can)) * wt 1 *
        ((algebraMap K _ r * Y 1 3 + algebraMap K _ s) / (algebraMap K _ r * Y 1 2 + algebraMap K _ s)) ^ 2) = 0 := by
      have hdZ1_ev : ∀ R : MvPolynomial (Fin 4) K, pderivFrac 10 (aeval (Z 1) R) = 0 := fun R ↦ by
        rw [pderivFrac_aeval]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hd10_Z1 k, mul_zero]
      have hd_wt1 : pderivFrac 10 (wt 1) = 0 := by
        cases mode <;> simp [wt, pderivFrac_one, pderivFrac_div, hd10_Y1]
      simp [pderivFrac_mul, pderivFrac_div, pderivFrac_add, pderivFrac_C, pow_two,
        hdZ1_ev, hd_wt1, hd10_Y1]
    refine ⟨6, 10, 0, ?_, ?_, hd10_Y62, Or.inr ⟨?_, ?_⟩, ?_⟩
    · exact hdY_zero 10 6 0 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 3 (by decide) (by decide))
        (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 8 (by decide) (by decide))
    · exact hdY_zero 10 6 1 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 10 6 (by decide) (by decide))
        (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd10_11)
    · exact hdY_zero 0 6 0 (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 0 3 (by decide) (by decide))
        (by simpa [cubeRestrict, cubeVertex, edge2Pair] using hd_init 0 8 (by decide) (by decide))
    · change pderivFrac 0 (Y 6 1) ≠ 0
      have h6 := hd_init 0 6 (by decide) (by decide)
      have h11 : pderivFrac 0 (solCoord P 11) ≠ 0 := by
        have := pderivFrac_solCoord_lower_ne_zero hirr hMA hvars hreg 0 (s := 0) (by decide)
        simpa [faceMap] using this
      cases mode with
      | par c0 _ =>
        have hf : Y 6 1 = algebraMap K _ c0 * solCoord P 6 + solCoord P 11 := hY_formula 6 1
        rw [hf, pderivFrac_add, pderivFrac_mul, pderivFrac_C, h6]; simpa using h11
      | hypPos =>
        have hf : Y 6 1 = solCoord P 6 * solCoord P 11 := hY_formula 6 1
        rw [hf, pderivFrac_mul, h6]; simp [hsol_ne 6, h11]
      | hypNeg =>
        have hf : Y 6 1 = solCoord P 6 / solCoord P 11 := hY_formula 6 1
        rw [hf, pderivFrac_div, h6]; simp [hsol_ne 6, hsol_ne 11, h11]
    · have hd0 : pderivFrac 10 ((aeval (Z 6) (pderiv 2 Q_can) / aeval (Z 6) (pderiv 3 Q_can)) * wt 6 *
          ((algebraMap K _ r * Y 6 3 + algebraMap K _ s) / (algebraMap K _ r * Y 6 2 + algebraMap K _ s)) ^ 2) = 0 := by
        rw [← h16_can]; exact hd10_lhs
      cases mode <;> exact hd0

set_option maxHeartbeats 800000 in
/-- Helper: in Case P + Binomial, `(2 ∈ S ↔ 3 ∈ S)` is impossible (`False`)! -/
private theorem edge2_par_binom_opp_23 [IsAlgClosed K] [CharZero K] {c0 : K} (hc0 : c0 ≠ 0)
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (canA (.par c0 hc0)) (canB (.par c0 hc0)))
    {γ : K × K × K × K} (hγ : gdet γ ≠ 0) {S : Finset (Fin 4)} {c1 c2 : K}
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (hQcan : mobPull4 Q (fun _ ↦ γ) = C c1 * (∏ j ∈ S, X j) + C c2 * (∏ j ∈ Sᶜ, X j)) :
    (2 : Fin 4) ∈ S ↔ (3 : Fin 4) ∉ S := by
  obtain ⟨hden_ne, hQcan_Z, hQcan_k_ne, -, c, u_y, u_K, hy0, hy1, hy2, hK01, hconst⟩ :=
    edge2_can_step4_extract (.par c0 hc0) hirr hMA hvars hGA hQ hP γ hγ
  let p := (gadj γ).1; let q := (gadj γ).2.1
  let r := (gadj γ).2.2.1; let s := (gadj γ).2.2.2
  have hΔ : p * s - q * r ≠ 0 := by rwa [show p * s - q * r = gdet γ by simp [p, q, r, s, gadj, gdet]; ring]
  let Y (k : Fin 4) : RatF (Fin 11) K :=
    aeval (cubeRestrict P c) (canA (.par c0 hc0) k) / aeval (cubeRestrict P c) (canB (.par c0 hc0) k)
  let Z (k : Fin 4) : RatF (Fin 11) K :=
    (algebraMap K _ p * Y k + algebraMap K _ q) / (algebraMap K _ r * Y k + algebraMap K _ s)
  have hZ_ne : ∀ k : Fin 4, Z k ≠ 0 := fun k h0 ↦ by
    have hlin0 : algebraMap K _ p * Y k + algebraMap K _ q = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (hden_ne c k)
    obtain ⟨hQ_irr, hQ_vars, -, hdvd_Q⟩ := can_Q_props (.par c0 hc0) hirr hMA hvars hGA hQ hP
    have hlin_ne : (C p * X k + C q : MvPolynomial (Fin 4) K) ≠ 0 := fun hz ↦ by
      have e0 := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) hz
      have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : K))) hz
      simp only [map_add, map_mul, eval_C, eval_X, map_zero, Pi.zero_apply, mul_zero, zero_add, mul_one] at e0 e1
      exact hΔ (by simp [e0, show p = 0 by linear_combination e1 - e0])
    obtain ⟨U, hU⟩ := hdvd_Q c (C p * X k + C q) (by simpa using hlin0)
    have hU0 : U ≠ 0 := fun h ↦ hlin_ne (by rw [hU, h, mul_zero])
    obtain ⟨j', hj'⟩ : ∃ j' : Fin 4, j' ≠ k := by
      fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    have hd := congrArg (degreeOf j') hU
    rw [degreeOf_mul_eq_add hQ_irr.ne_zero hU0] at hd
    have hvj : (C p * X k + C q : MvPolynomial (Fin 4) K).degreeOf j' = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_add_le j' _ _).trans (max_le
        ((degreeOf_C_mul_le _ j' p).trans (by simp [degreeOf_X, hj'])) (by simp)))
    have hQj : Q.degreeOf j' ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ j')
    omega
  have hnum2_ne : algebraMap K _ p * Y 2 + algebraMap K _ q ≠ 0 := fun h0 ↦
    hZ_ne 2 (by simp [Z, h0])
  have hdZ_ne : ∀ (u : Fin 11) (k : Fin 4), pderivFrac u (Y k) ≠ 0 → pderivFrac u (Z k) ≠ 0 := fun u k hY ↦ by
    dsimp only [Z]; rw [pderivFrac_div]
    have hnum_eq : pderivFrac u (algebraMap K _ p * Y k + algebraMap K _ q) * (algebraMap K _ r * Y k + algebraMap K _ s) -
        (algebraMap K _ p * Y k + algebraMap K _ q) * pderivFrac u (algebraMap K _ r * Y k + algebraMap K _ s) =
        algebraMap K _ (p * s - q * r) * pderivFrac u (Y k) := by
      simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_C, map_sub, map_mul]; ring
    rw [hnum_eq]
    have hΔ' : algebraMap K (RatF (Fin 11) K) (p * s - q * r) ≠ 0 := fun h ↦
      hΔ ((algebraMap K _).injective (by rw [h, map_zero]))
    exact div_ne_zero (mul_ne_zero hΔ' hY) (pow_ne_zero 2 (hden_ne c k))
  have hdZ_zero : ∀ (u : Fin 11) (k : Fin 4), pderivFrac u (Y k) = 0 → pderivFrac u (Z k) = 0 := fun u k hY ↦ by
    dsimp only [Z]; simp [pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hY]
  have hpderiv_prod : ∀ (T : Finset (Fin 4)) (k : Fin 4),
      aeval Z (pderiv k (∏ j ∈ T, (X j : MvPolynomial (Fin 4) K))) =
      if k ∈ T then ∏ j ∈ T.erase k, Z j else 0 := by
    intro T k; induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, map_add, map_mul, ih,
        pderiv_X, Pi.single_apply]
      by_cases hak : a = k
      · subst hak; simp only [ha, ↓reduceIte, mul_zero, zero_add, map_one, mul_one,
          mem_insert_self, Finset.erase_insert ha, map_prod, aeval_X]
      · simp only [hak, ↓reduceIte, map_zero, mul_zero, add_zero, aeval_X]
        by_cases hks : k ∈ s
        · simp only [hks, mem_insert_of_mem hks, ↓reduceIte, Finset.erase_insert_of_ne hak,
            Finset.prod_insert (fun h ↦ ha (mem_of_mem_erase h))]
        · simp only [hks, mem_insert, Ne.symm hak, false_or, ↓reduceIte, mul_zero]
  -- Check both cases of `2 ∈ S ↔ 3 ∈ S` (both kill via `step4_kill_par_b1`!):
  by_contra hiff
  have hsame : ((2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) ∨ ((2 : Fin 4) ∉ S ∧ (3 : Fin 4) ∉ S) := by
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;> simp_all
  -- Define `T := if 2 ∈ S then S else Sᶜ`, `a := if 2 ∈ S then c1 else c2`, `b := if 2 ∈ S then c2 else c1`:
  -- Then `2 ∈ T ∧ 3 ∈ T`, `a ≠ 0`, `b ≠ 0`, and `Q_can = C a * ∏_T X + C b * ∏_{Tᶜ} X`!
  obtain ⟨T, a, b, ha, hb, h2T, h3T, hQ_T⟩ :
      ∃ (T : Finset (Fin 4)) (a b : K), a ≠ 0 ∧ b ≠ 0 ∧ (2 : Fin 4) ∈ T ∧ (3 : Fin 4) ∈ T ∧
        mobPull4 Q (fun _ ↦ γ) = C a * (∏ j ∈ T, X j) + C b * (∏ j ∈ Tᶜ, X j) := by
    rcases hsame with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ⟨S, c1, c2, hc1, hc2, h2, h3, hQcan⟩
    · refine ⟨Sᶜ, c2, c1, hc2, hc1, Finset.mem_compl.mpr h2, Finset.mem_compl.mpr h3, ?_⟩
      rw [hQcan, compl_compl, add_comm]
  -- Compute `Kv := -(b / a) * (∏_{Tᶜ} Z) / (∏_{T \ {2, 3}} Z)` so `Z 2 * Z 3 = Kv`!
  let T01 := T.filter (fun j : Fin 4 ↦ j = 0 ∨ j = 1)
  have hT_split : T = insert 2 (insert 3 T01) := by
    ext j; simp only [T01, mem_insert, mem_filter]
    fin_cases j <;> simp [h2T, h3T]
  have hTc_sub : Tᶜ ⊆ {0, 1} := fun j hj ↦ by
    have hnot := Finset.mem_compl.mp hj
    fin_cases j <;> simp_all
  let Kv : RatF (Fin 11) K :=
    -(algebraMap K _ b / algebraMap K _ a) * ((∏ j ∈ Tᶜ, Z j) / (∏ j ∈ T01, Z j))
  have ha' : algebraMap K (RatF (Fin 11) K) a ≠ 0 := fun h ↦ ha ((algebraMap K _).injective (by rw [h, map_zero]))
  have hb' : algebraMap K (RatF (Fin 11) K) b ≠ 0 := fun h ↦ hb ((algebraMap K _).injective (by rw [h, map_zero]))
  have hT01_ne : (∏ j ∈ T01, Z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hZ_ne j
  have hTc_ne : (∏ j ∈ Tᶜ, Z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hZ_ne j
  have hKv0 : Kv ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha')) (div_ne_zero hTc_ne hT01_ne)
  have hZ23 : Z 2 * Z 3 = Kv := by
    have h0 := hQcan_Z c; rw [hQ_T] at h0
    simp only [map_add, map_mul, aeval_C, map_prod, aeval_X] at h0
    rw [hT_split, Finset.prod_insert (by simp [T01]), Finset.prod_insert (by simp [T01]), ← hT_split] at h0
    dsimp only [Kv]
    rw [neg_mul]; conv_rhs => rw [div_mul_div_comm]
    rw [← neg_div, eq_div_iff (mul_ne_zero ha' hT01_ne)]
    linear_combination h0
  have hKy : pderivFrac u_y Kv = 0 := by
    have hp_zero : ∀ (U : Finset (Fin 4)), U ⊆ {0, 1} → pderivFrac u_y (∏ j ∈ U, Z j) = 0 := by
      intro U hU; induction U using Finset.induction_on with
      | empty => simp [pderivFrac_one]
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, pderivFrac_mul, ih (fun j hj ↦ hU (mem_insert_of_mem hj))]
        have hx01 := hU (mem_insert_self _ _)
        simp only [mem_insert, mem_singleton] at hx01
        rcases hx01 with rfl | rfl
        · rw [hdZ_zero u_y 0 hy0]; simp
        · rw [hdZ_zero u_y 1 hy1]; simp
    dsimp only [Kv]
    rw [pderivFrac_mul, pderivFrac_neg, pderivFrac_div, pderivFrac_C, pderivFrac_C,
      pderivFrac_div, hp_zero Tᶜ hTc_sub, hp_zero T01 (fun j hj ↦ by
        have := (Finset.mem_filter.mp hj).2; rcases this with rfl | rfl <;> simp)]
    simp
  have hKK : pderivFrac u_K Kv ≠ 0 := by
    have hlog : ∀ (j0 j1 : Fin 4), j0 ≠ j1 → (j0 = 0 ∧ j1 = 1 ∨ j0 = 1 ∧ j1 = 0) →
        pderivFrac u_K (Z j0) ≠ 0 → pderivFrac u_K (Z j1) = 0 → pderivFrac u_K Kv ≠ 0 := by
      intro j0 j1 hj01 hpair hd0 hd1
      -- Exactly one of `T01`, `Tᶜ` contains `j0`, and neither contains anything outside `{j0, j1}`!
      have hU_case : ∀ (U : Finset (Fin 4)), U ⊆ {j0, j1} →
          (j0 ∈ U → pderivFrac u_K (∏ j ∈ U, Z j) = (pderivFrac u_K (Z j0) / Z j0) * (∏ j ∈ U, Z j)) ∧
          (j0 ∉ U → pderivFrac u_K (∏ j ∈ U, Z j) = 0) := by
        intro U hU; constructor
        · intro hj0U
          rw [← Finset.mul_prod_erase U _ hj0U, pderivFrac_mul]
          have her_sub : U.erase j0 ⊆ {j1} := fun j hj ↦ by
            have h1 := hU (Finset.mem_of_mem_erase hj); have h2 := Finset.ne_of_mem_erase hj
            simp only [mem_insert, mem_singleton] at h1 ⊢; exact h1.resolve_left h2
          have her_0 : pderivFrac u_K (∏ j ∈ U.erase j0, Z j) = 0 := by
            rcases Finset.subset_singleton_iff.mp her_sub with h | h <;> rw [h]
            · simp [pderivFrac_one]
            · simp [hd1]
          rw [her_0, mul_zero, add_zero]; field_simp [hZ_ne j0]
        · intro hj0n
          have hsub : U ⊆ {j1} := fun j hj ↦ by
            have h1 := hU hj; simp only [mem_insert, mem_singleton] at h1 ⊢
            exact h1.resolve_left fun heq ↦ hj0n (heq ▸ hj)
          rcases Finset.subset_singleton_iff.mp hsub with h | h <;> rw [h]
          · simp [pderivFrac_one]
          · simp [hd1]
      have hT01_sub : T01 ⊆ {j0, j1} := fun j hj ↦ by
        have := (Finset.mem_filter.mp hj).2; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases j <;> simp_all)
      have hTc_sub' : Tᶜ ⊆ {j0, j1} := fun j hj ↦ by
        have := hTc_sub hj; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases j <;> simp_all)
      dsimp only [Kv]
      rw [pderivFrac_mul, pderivFrac_neg, pderivFrac_div, pderivFrac_C, pderivFrac_C,
        zero_mul, mul_zero, sub_self, zero_div, neg_zero, zero_mul, zero_add, pderivFrac_div]
      have h0_mem : j0 ∈ T01 ↔ j0 ∉ Tᶜ := by
        simp only [T01, mem_filter, mem_compl, not_not]
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      by_cases hj0 : j0 ∈ T01
      · have hj0c : j0 ∉ Tᶜ := h0_mem.mp hj0
        rw [(hU_case Tᶜ hTc_sub').2 hj0c, (hU_case T01 hT01_sub).1 hj0, zero_mul, zero_sub]
        refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha'))
          (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hTc_ne (mul_ne_zero (div_ne_zero hd0 (hZ_ne j0)) hT01_ne)))
            (pow_ne_zero 2 hT01_ne))
      · have hj0c : j0 ∈ Tᶜ := not_not.mp (mt h0_mem.mpr hj0)
        rw [(hU_case Tᶜ hTc_sub').1 hj0c, (hU_case T01 hT01_sub).2 hj0, mul_zero, sub_zero]
        refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha'))
          (div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hd0 (hZ_ne j0)) hTc_ne) hT01_ne)
            (pow_ne_zero 2 hT01_ne))
    rcases hK01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hlog 0 1 (by decide) (Or.inl ⟨rfl, rfl⟩) (hdZ_ne u_K 0 h0) (hdZ_zero u_K 1 h1)
    · exact hlog 1 0 (by decide) (Or.inr ⟨rfl, rfl⟩) (hdZ_ne u_K 1 h1) (hdZ_zero u_K 0 h0)
  have hQ23 : aeval Z (pderiv 2 (mobPull4 Q (fun _ ↦ γ))) / aeval Z (pderiv 3 (mobPull4 Q (fun _ ↦ γ))) = Z 3 / Z 2 := by
    simp only [hQ_T, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero,
      map_mul, aeval_C, hpderiv_prod, h2T, h3T, Finset.mem_compl, not_true_eq_false, ↓reduceIte]
    have h2e : T.erase 2 = insert 3 T01 := by rw [hT_split, Finset.erase_insert (by simp [T01])]
    have h3e : T.erase 3 = insert 2 T01 := by
      ext j; simp only [T01, mem_erase, mem_insert, mem_filter]
      fin_cases j <;> simp [h2T, h3T]
    rw [h2e, h3e, Finset.prod_insert (by simp [T01]), Finset.prod_insert (by simp [T01])]
    have hmul : (algebraMap K _ a * (Z 3 * ∏ j ∈ T01, Z j)) * Z 2 =
        Z 3 * (algebraMap K _ a * (Z 2 * ∏ j ∈ T01, Z j)) := by ring
    exact (div_eq_div_iff (mul_ne_zero ha' (mul_ne_zero (hZ_ne 2) hT01_ne)) (hZ_ne 2)).mpr hmul
  rw [hQ23, mul_one] at hconst
  exact step4_kill_par_b1 hΔ hKy hy2 hKK hKv0 (hden_ne c 2) (hden_ne c 3) hnum2_ne hZ23 hconst

set_option maxHeartbeats 3200000 in
/-- **Step 4 Canonical Classification (`irrClass_of_edge2_can`)**: every irreducible, full-support,
multi-affine, GA cube rule of canonical edge-2 pair form `P = eval4Hom Q (canA mode) (canB mode)`
lies in `IrrClass P`. -/
theorem irrClass_of_edge2_can [IsAlgClosed K] [CharZero K] (mode : Edge2CanMode K)
    {P : MvPolynomial (Fin 8) K} {Q : MvPolynomial (Fin 4) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hQ : ∀ j : Fin 4, Q.degreeOf j ≤ 1)
    (hP : P = eval4Hom Q (canA mode) (canB mode)) :
    IrrClass P := by
  classical
  have _ : Infinite K := IsAlgClosed.instInfinite
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨γ, hγ, hlin_or_bin⟩ := edge2_can_Q_linear_or_binomial mode hirr hMA hvars hGA hQ hP
  obtain ⟨hden_ne, hQcan_Z, hQcan_k_ne, hY_hyp_ne, c, u_y, u_K, hy0, hy1, hy2, hK01, hconst⟩ :=
    edge2_can_step4_extract mode hirr hMA hvars hGA hQ hP γ hγ
  let Q_can := mobPull4 Q (fun _ ↦ γ)
  let p := (gadj γ).1; let q := (gadj γ).2.1
  let r := (gadj γ).2.2.1; let s := (gadj γ).2.2.2
  have hΔ : p * s - q * r ≠ 0 := by rwa [show p * s - q * r = gdet γ by simp [p, q, r, s, gadj, gdet]; ring]
  let Y (k : Fin 4) : RatF (Fin 11) K :=
    aeval (cubeRestrict P c) (canA mode k) / aeval (cubeRestrict P c) (canB mode k)
  let Z (k : Fin 4) : RatF (Fin 11) K :=
    (algebraMap K _ p * Y k + algebraMap K _ q) / (algebraMap K _ r * Y k + algebraMap K _ s)
  have hdZ_ne : ∀ (u : Fin 11) (k : Fin 4), pderivFrac u (Y k) ≠ 0 → pderivFrac u (Z k) ≠ 0 := fun u k hY ↦ by
    dsimp only [Z]; rw [pderivFrac_div]
    have hnum_eq : pderivFrac u (algebraMap K _ p * Y k + algebraMap K _ q) * (algebraMap K _ r * Y k + algebraMap K _ s) -
        (algebraMap K _ p * Y k + algebraMap K _ q) * pderivFrac u (algebraMap K _ r * Y k + algebraMap K _ s) =
        algebraMap K _ (p * s - q * r) * pderivFrac u (Y k) := by
      simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_C, map_sub, map_mul]; ring
    rw [hnum_eq]
    have hΔ' : algebraMap K (RatF (Fin 11) K) (p * s - q * r) ≠ 0 := fun h ↦
      hΔ ((algebraMap K _).injective (by rw [h, map_zero]))
    exact div_ne_zero (mul_ne_zero hΔ' hY) (pow_ne_zero 2 (hden_ne c k))
  have hdZ_zero : ∀ (u : Fin 11) (k : Fin 4), pderivFrac u (Y k) = 0 → pderivFrac u (Z k) = 0 := fun u k hY ↦ by
    dsimp only [Z]; simp [pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C, hY]
  have hP_from_Qcan : P = C (gdet γ ^ 4)⁻¹ * eval4Hom Q_can
      (fun k ↦ C p * canA mode k + C q * canB mode k)
      (fun k ↦ C r * canA mode k + C s * canB mode k) := by
    have h := eval4Hom_mobPull4_gadj hQ (canA mode) (canB mode) γ
    rw [← hP] at h
    have h1 := congrArg (C (gdet γ ^ 4)⁻¹ * ·) h
    simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero 4 hγ), map_one, one_mul] at h1
    exact h1.symm
  -- Dispatch the 2 cases of `Q_can`: Linear vs Complementary Binomial!
  rcases hlin_or_bin with ⟨a0, a1, a2, a3, a4, ha0, ha1, ha2, ha3, hQlin⟩ |
      ⟨S, c1, c2, hc1, hc2, hQbin⟩
  · -- **SUBCASE 1: `Q_can = a0 X 0 + a1 X 1 + a2 X 2 + a3 X 3 + a4` (Linear)**
    let lam : K := a2 / a3
    have hlam : lam ≠ 0 := div_ne_zero ha2 ha3
    let Kv : RatF (Fin 11) K :=
      -(algebraMap K _ a0 * Z 0 + algebraMap K _ a1 * Z 1 + algebraMap K _ a4) / algebraMap K _ a3
    have ha3' : algebraMap K (RatF (Fin 11) K) a3 ≠ 0 := fun h ↦
      ha3 ((algebraMap K _).injective (by rw [h, map_zero]))
    have hrel : Z 3 = -(algebraMap K _ lam) * Z 2 + Kv := by
      have h0 := hQcan_Z c; rw [hQlin] at h0
      simp only [map_add, map_mul, aeval_C, aeval_X] at h0
      dsimp only [Kv, lam]; simp only [map_div₀]
      field_simp [ha3']; linear_combination h0
    have hKy : pderivFrac u_y Kv = 0 := by
      dsimp only [Kv]
      simp [pderivFrac_div, pderivFrac_neg, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
        hdZ_zero u_y 0 hy0, hdZ_zero u_y 1 hy1]
    have hKK : pderivFrac u_K Kv ≠ 0 := by
      dsimp only [Kv]; rw [pderivFrac_div, pderivFrac_C, mul_zero, sub_zero,
        pderivFrac_neg, pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul,
        pderivFrac_C, pderivFrac_C, pderivFrac_C]
      simp only [zero_mul, zero_add, add_zero]
      rcases hK01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [hdZ_zero u_K 1 h1, mul_zero, add_zero]
        have ha0' : algebraMap K (RatF (Fin 11) K) a0 ≠ 0 := fun h ↦ ha0 ((algebraMap K _).injective (by rw [h, map_zero]))
        exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha0' (hdZ_ne u_K 0 h0))) ha3') (pow_ne_zero 2 ha3')
      · rw [hdZ_zero u_K 0 h0, mul_zero, zero_add]
        have ha1' : algebraMap K (RatF (Fin 11) K) a1 ≠ 0 := fun h ↦ ha1 ((algebraMap K _).injective (by rw [h, map_zero]))
        exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha1' (hdZ_ne u_K 1 h1))) ha3') (pow_ne_zero 2 ha3')
    have hQ23 : aeval Z (pderiv 2 Q_can) / aeval Z (pderiv 3 Q_can) = algebraMap K _ lam := by
      dsimp only [Q_can]; rw [hQlin]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, aeval_C, lam, map_div₀]
    rw [hQ23] at hconst
    cases mode with
    | par c0 hc0 =>
      simp only [mul_one] at hconst
      have hr0 : r = 0 := step4_kill_par_lin hΔ hlam hKy hy2 hKK (hden_ne c 2) (hden_ne c 3) hrel hconst
      -- With `r = 0`, `B' k = C s` is constant, `A' k` has `totalDegree ≤ 1`, and `Q_can` is linear ⇒ `P.totalDegree ≤ 1 ≤ 2`!
      have hP_deg : P.totalDegree ≤ 2 := by
        rw [hP_from_Qcan]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add, eval4Hom]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun T _ ↦ ?_)
        by_cases hT : T.card ≤ 1
        · refine (totalDegree_mul _ _).trans ?_
          have hBdeg : (∏ j ∈ Tᶜ, (C r * canA (.par c0 hc0) j + C s * canB (.par c0 hc0) j)).totalDegree = 0 := by
            have : ∀ j : Fin 4, C r * canA (.par c0 hc0) j + C s * canB (.par c0 hc0) j = C s := fun j ↦ by
              simp [hr0, canB]
            simp_rw [this, Finset.prod_const, ← map_pow, totalDegree_C]
          rw [hBdeg, add_zero]
          refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_C, zero_add]
          refine totalDegree_prod_lin_le (hT.trans (by decide)) _ fun j _ ↦ ?_
          simp only [canA, canB, mul_one]
          have : C p * (C c0 * X (edge2Pair j).1 + X (edge2Pair j).2) + C q =
              C (p * c0) * X (edge2Pair j).1 + C p * X (edge2Pair j).2 + C q := by simp [map_mul]; ring
          rw [this]; exact totalDegree_lin3_le_one _ _ _ _ _
        · -- `T.card ≥ 2` ⇒ `Q_can.coeff (∑ j ∈ T, single j 1) = 0` since `Q_can` is linear!
          have hc0' : Q_can.coeff (∑ j ∈ T, Finsupp.single j 1) = 0 := by
            dsimp only [Q_can]; rw [hQlin]
            have hcard2 : 2 ≤ T.card := by omega
            have hne_s : ∀ j0 : Fin 4, ∑ j ∈ T, Finsupp.single j (1 : ℕ) ≠ Finsupp.single j0 1 := fun j0 heq ↦ by
              have hsum := congrArg (fun f : Fin 4 →₀ ℕ ↦ ∑ v : Fin 4, f v) heq
              simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at hsum
              have hL : ∑ v : Fin 4, ∑ j ∈ T, (if j = v then (1 : ℕ) else 0) = T.card := by
                rw [Finset.sum_comm]; simp
              have hR : ∑ v : Fin 4, (if j0 = v then (1 : ℕ) else 0) = 1 := by simp
              omega
            have hne_0 : ∑ j ∈ T, Finsupp.single j (1 : ℕ) ≠ 0 := fun heq ↦ by
              have hsum := congrArg (fun f : Fin 4 →₀ ℕ ↦ ∑ v : Fin 4, f v) heq
              simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.zero_apply,
                Finset.sum_const_zero] at hsum
              have hL : ∑ v : Fin 4, ∑ j ∈ T, (if j = v then (1 : ℕ) else 0) = T.card := by
                rw [Finset.sum_comm]; simp
              omega
            have hne_s' : ∀ j0 : Fin 4, Finsupp.single j0 (1 : ℕ) ≠ ∑ j ∈ T, Finsupp.single j 1 := fun j0 h ↦ hne_s j0 h.symm
            simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X', coeff_C,
              hne_s', (hne_0).symm, ↓reduceIte, mul_zero, add_zero]
          rw [hc0', map_zero, zero_mul, zero_mul, totalDegree_zero]; exact Nat.zero_le 2
      exact irrClass_of_totalDegree_le_two h2 hirr hMA hP_deg hvars hGA
    | hypPos =>
      exact (step4_kill_hyp_lin hΔ hlam hKy hy2 hKK (hY_hyp_ne c 2) (hY_hyp_ne c 3)
        (hden_ne c 2) (hden_ne c 3) hrel hconst).elim
    | hypNeg =>
      exact (step4_kill_hyp_lin hΔ hlam hKy hy2 hKK (hY_hyp_ne c 2) (hY_hyp_ne c 3)
        (hden_ne c 2) (hden_ne c 3) hrel hconst).elim
  · -- **SUBCASE 2: `Q_can = c1 * ∏_S X + c2 * ∏_{Sᶜ} X` (Complementary Binomial)**
    have hZ_ne : ∀ k : Fin 4, Z k ≠ 0 := fun k h0 ↦ by
      have hlin0 : algebraMap K _ p * Y k + algebraMap K _ q = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (hden_ne c k)
      obtain ⟨hQ_irr, hQ_vars, -, hdvd_Q⟩ := can_Q_props mode hirr hMA hvars hGA hQ hP
      have hlin_ne : (C p * X k + C q : MvPolynomial (Fin 4) K) ≠ 0 := fun hz ↦ by
        have e0 := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) hz
        have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ (1 : K))) hz
        simp only [map_add, map_mul, eval_C, eval_X, map_zero, Pi.zero_apply, mul_zero, zero_add, mul_one] at e0 e1
        exact hΔ (by simp [e0, show p = 0 by linear_combination e1 - e0])
      obtain ⟨U, hU⟩ := hdvd_Q c (C p * X k + C q) (by simpa using hlin0)
      have hU0 : U ≠ 0 := fun h ↦ hlin_ne (by rw [hU, h, mul_zero])
      obtain ⟨j', hj'⟩ : ∃ j' : Fin 4, j' ≠ k := by
        fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      have hd := congrArg (degreeOf j') hU
      rw [degreeOf_mul_eq_add hQ_irr.ne_zero hU0] at hd
      have hvj : (C p * X k + C q : MvPolynomial (Fin 4) K).degreeOf j' = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_add_le j' _ _).trans (max_le
          ((degreeOf_C_mul_le _ j' p).trans (by simp [degreeOf_X, hj'])) (by simp)))
      have hQj : Q.degreeOf j' ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (by rw [hQ_vars]; exact mem_univ j')
      omega
    have hnum2_ne : algebraMap K _ p * Y 2 + algebraMap K _ q ≠ 0 := fun h0 ↦ hZ_ne 2 (by simp [Z, h0])
    have hpderiv_prod : ∀ (T : Finset (Fin 4)) (k : Fin 4),
        aeval Z (pderiv k (∏ j ∈ T, (X j : MvPolynomial (Fin 4) K))) =
        if k ∈ T then ∏ j ∈ T.erase k, Z j else 0 := by
      intro T k; induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, map_add, map_mul, ih,
          pderiv_X, Pi.single_apply]
        by_cases hak : a = k
        · subst hak; simp only [ha, ↓reduceIte, mul_zero, zero_add, map_one, mul_one,
            mem_insert_self, Finset.erase_insert ha, map_prod, aeval_X]
        · simp only [hak, ↓reduceIte, map_zero, mul_zero, add_zero, aeval_X]
          by_cases hks : k ∈ s
          · simp only [hks, mem_insert_of_mem hks, ↓reduceIte, Finset.erase_insert_of_ne hak,
              Finset.prod_insert (fun h ↦ ha (mem_of_mem_erase h))]
          · simp only [hks, mem_insert, Ne.symm hak, false_or, ↓reduceIte, mul_zero]
    -- Helper: given a `Binomial` equation `c1 * ∏_S Z + c2 * ∏_{Sᶜ} Z = 0`, extract `Kv` for B2 (`2 ∈ S ↔ 3 ∉ S`)!
    have hex_B2 : ∀ (T : Finset (Fin 4)) (a b : K), a ≠ 0 → b ≠ 0 →
        (3 : Fin 4) ∈ T → (2 : Fin 4) ∉ T →
        mobPull4 Q (fun _ ↦ γ) = C a * (∏ j ∈ T, X j) + C b * (∏ j ∈ Tᶜ, X j) →
        ∃ Kv : RatF (Fin 11) K, Kv ≠ 0 ∧ pderivFrac u_y Kv = 0 ∧ pderivFrac u_K Kv ≠ 0 ∧
          Z 3 = Kv * Z 2 ∧ aeval Z (pderiv 2 Q_can) / aeval Z (pderiv 3 Q_can) = -Kv := by
      intro T a b ha hb h3T h2nT hQT
      let T01 := T.erase 3
      let Tc01 := Tᶜ.erase 2
      have hT01_sub : T01 ⊆ {0, 1} := fun j hj ↦ by
        have h3 := Finset.ne_of_mem_erase hj; have hT' := Finset.mem_of_mem_erase hj
        fin_cases j
        · simp
        · simp
        · exact absurd hT' h2nT
        · exact absurd rfl h3
      have hTc01_sub : Tc01 ⊆ {0, 1} := fun j hj ↦ by
        have h2 := Finset.ne_of_mem_erase hj; have hTc' := Finset.mem_compl.mp (Finset.mem_of_mem_erase hj)
        fin_cases j
        · simp
        · simp
        · exact absurd rfl h2
        · exact absurd h3T hTc'
      let Kv : RatF (Fin 11) K :=
        -(algebraMap K _ b / algebraMap K _ a) * ((∏ j ∈ Tc01, Z j) / (∏ j ∈ T01, Z j))
      have ha' : algebraMap K (RatF (Fin 11) K) a ≠ 0 := fun h ↦ ha ((algebraMap K _).injective (by rw [h, map_zero]))
      have hb' : algebraMap K (RatF (Fin 11) K) b ≠ 0 := fun h ↦ hb ((algebraMap K _).injective (by rw [h, map_zero]))
      have hT01_ne : (∏ j ∈ T01, Z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hZ_ne j
      have hTc01_ne : (∏ j ∈ Tc01, Z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hZ_ne j
      have hKv0 : Kv ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha')) (div_ne_zero hTc01_ne hT01_ne)
      have hZ32 : Z 3 = Kv * Z 2 := by
        have h0 : aeval Z (mobPull4 Q (fun _ ↦ γ)) = 0 := hQcan_Z c
        rw [hQT] at h0
        simp only [map_add, map_mul, aeval_C, map_prod, aeval_X] at h0
        rw [← Finset.mul_prod_erase T _ h3T, ← Finset.mul_prod_erase Tᶜ _ (Finset.mem_compl.mpr h2nT)] at h0
        dsimp only [Kv, T01, Tc01]
        rw [neg_mul]; conv_rhs => rw [div_mul_div_comm]
        rw [← neg_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ha' hT01_ne)]
        linear_combination h0
      have hKy : pderivFrac u_y Kv = 0 := by
        have hp_zero : ∀ (U : Finset (Fin 4)), U ⊆ {0, 1} → pderivFrac u_y (∏ j ∈ U, Z j) = 0 := by
          intro U hU; induction U using Finset.induction_on with
          | empty => simp [pderivFrac_one]
          | insert x s hx ih =>
            rw [Finset.prod_insert hx, pderivFrac_mul, ih (fun j hj ↦ hU (mem_insert_of_mem hj))]
            have hx01 := hU (mem_insert_self _ _)
            simp only [mem_insert, mem_singleton] at hx01
            rcases hx01 with rfl | rfl
            · rw [hdZ_zero u_y 0 hy0]; simp
            · rw [hdZ_zero u_y 1 hy1]; simp
        dsimp only [Kv]
        rw [pderivFrac_mul, pderivFrac_neg, pderivFrac_div, pderivFrac_C, pderivFrac_C,
          pderivFrac_div, hp_zero Tc01 hTc01_sub, hp_zero T01 hT01_sub]
        simp
      have hKK : pderivFrac u_K Kv ≠ 0 := by
        have hlog : ∀ (j0 j1 : Fin 4), j0 ≠ j1 → (j0 = 0 ∧ j1 = 1 ∨ j0 = 1 ∧ j1 = 0) →
            pderivFrac u_K (Z j0) ≠ 0 → pderivFrac u_K (Z j1) = 0 → pderivFrac u_K Kv ≠ 0 := by
          intro j0 j1 hj01 hpair hd0 hd1
          have hU_case : ∀ (U : Finset (Fin 4)), U ⊆ {j0, j1} →
              (j0 ∈ U → pderivFrac u_K (∏ j ∈ U, Z j) = (pderivFrac u_K (Z j0) / Z j0) * (∏ j ∈ U, Z j)) ∧
              (j0 ∉ U → pderivFrac u_K (∏ j ∈ U, Z j) = 0) := by
            intro U hU; constructor
            · intro hj0U
              rw [← Finset.mul_prod_erase U _ hj0U, pderivFrac_mul]
              have her_sub : U.erase j0 ⊆ {j1} := fun j hj ↦ by
                have h1 := hU (Finset.mem_of_mem_erase hj); have h2 := Finset.ne_of_mem_erase hj
                simp only [mem_insert, mem_singleton] at h1 ⊢; exact h1.resolve_left h2
              have her_0 : pderivFrac u_K (∏ j ∈ U.erase j0, Z j) = 0 := by
                rcases Finset.subset_singleton_iff.mp her_sub with h | h <;> rw [h]
                · simp [pderivFrac_one]
                · simp [hd1]
              rw [her_0, mul_zero, add_zero]; field_simp [hZ_ne j0]
            · intro hj0n
              have hsub : U ⊆ {j1} := fun j hj ↦ by
                have h1 := hU hj; simp only [mem_insert, mem_singleton] at h1 ⊢
                exact h1.resolve_left fun heq ↦ hj0n (heq ▸ hj)
              rcases Finset.subset_singleton_iff.mp hsub with h | h <;> rw [h]
              · simp [pderivFrac_one]
              · simp [hd1]
          have hT01_s : T01 ⊆ {j0, j1} := fun j hj ↦ by
            have h01 := hT01_sub hj; simp only [mem_insert, mem_singleton] at h01 ⊢
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h01
            · exact h01.symm
          have hTc01_s : Tc01 ⊆ {j0, j1} := fun j hj ↦ by
            have h01 := hTc01_sub hj; simp only [mem_insert, mem_singleton] at h01 ⊢
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h01
            · exact h01.symm
          dsimp only [Kv]
          rw [pderivFrac_mul, pderivFrac_neg, pderivFrac_div, pderivFrac_C, pderivFrac_C,
            zero_mul, mul_zero, sub_self, zero_div, neg_zero, zero_mul, zero_add, pderivFrac_div]
          have h0_mem : j0 ∈ T01 ↔ j0 ∉ Tc01 := by
            simp only [T01, Tc01, mem_erase, mem_compl]
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          by_cases hj0 : j0 ∈ T01
          · have hj0c : j0 ∉ Tc01 := h0_mem.mp hj0
            rw [(hU_case Tc01 hTc01_s).2 hj0c, (hU_case T01 hT01_s).1 hj0, zero_mul, zero_sub]
            refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha'))
              (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hTc01_ne (mul_ne_zero (div_ne_zero hd0 (hZ_ne j0)) hT01_ne)))
                (pow_ne_zero 2 hT01_ne))
          · have hj0c : j0 ∈ Tc01 := not_not.mp (mt h0_mem.mpr hj0)
            rw [(hU_case Tc01 hTc01_s).1 hj0c, (hU_case T01 hT01_s).2 hj0, mul_zero, sub_zero]
            refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha'))
              (div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hd0 (hZ_ne j0)) hTc01_ne) hT01_ne)
                (pow_ne_zero 2 hT01_ne))
        rcases hK01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact hlog 0 1 (by decide) (Or.inl ⟨rfl, rfl⟩) (hdZ_ne u_K 0 h0) (hdZ_zero u_K 1 h1)
        · exact hlog 1 0 (by decide) (Or.inr ⟨rfl, rfl⟩) (hdZ_ne u_K 1 h1) (hdZ_zero u_K 0 h0)
      have hQ23 : aeval Z (pderiv 2 Q_can) / aeval Z (pderiv 3 Q_can) = -Kv := by
        dsimp only [Q_can]
        simp only [hQT, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, zero_mul,
          add_zero, zero_add, map_mul, aeval_C, hpderiv_prod, h3T, h2nT,
          Finset.mem_compl, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        dsimp only [Kv, T01, Tc01]
        field_simp [ha', hT01_ne]
      exact ⟨Kv, hKv0, hKy, hKK, hZ32, hQ23⟩
    -- Now dispatch `mode`: Case P vs Case H+/H-!
    cases mode with
    | par c0 hc0 =>
      have hopp23 := edge2_par_binom_opp_23 hc0 hirr hMA hvars hGA hQ hP hγ hc1 hc2 hQbin
      -- From `hopp23`, apply `step4_kill_par_b2` to get `p = 0 ∨ r = 0`!
      have hpr0 : p = 0 ∨ r = 0 := by
        obtain ⟨T, a, b, ha, hb, h3T, h2nT, hQT⟩ :
            ∃ (T : Finset (Fin 4)) (a b : K), a ≠ 0 ∧ b ≠ 0 ∧ (3 : Fin 4) ∈ T ∧ (2 : Fin 4) ∉ T ∧
              mobPull4 Q (fun _ ↦ γ) = C a * (∏ j ∈ T, X j) + C b * (∏ j ∈ Tᶜ, X j) := by
          by_cases h3 : (3 : Fin 4) ∈ S
          · exact ⟨S, c1, c2, hc1, hc2, h3, fun h2 ↦ hopp23.mp h2 h3, hQbin⟩
          · exact ⟨Sᶜ, c2, c1, hc2, hc1, Finset.mem_compl.mpr h3,
              fun h2c ↦ Finset.mem_compl.mp h2c (hopp23.mpr h3), by rw [hQbin, compl_compl, add_comm]⟩
        obtain ⟨Kv, hKv0, hKy, hKK, hZ32, hQ23⟩ := hex_B2 T a b ha hb h3T h2nT hQT
        rw [hQ23, mul_one] at hconst
        exact step4_kill_par_b2 hΔ hKy hy2 hKK hKv0 (hden_ne c 2) (hden_ne c 3) hZ32 hconst
      -- Apply `edge2_par_binom_opp_23` to `rename (Symmetry.gen 2) P` ⇒ `1 ∈ S ↔ 3 ∉ S`!
      have hopp13 : (1 : Fin 4) ∈ S ↔ (3 : Fin 4) ∉ S := by
        let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
        have hQσ : ∀ j : Fin 4, (rename σ Q).degreeOf j ≤ 1 := fun j ↦ by
          obtain ⟨w, rfl⟩ := σ.surjective j; rw [degreeOf_rename_of_injective σ.injective]; exact hQ w
        have hPσ : rename (Symmetry.gen 2) P =
            eval4Hom (rename σ Q) (canA (.par c0 hc0)) (canB (.par c0 hc0)) := by
          rw [hP, rename_gen_two_eval4Hom_can]
        have hcomm : mobPull4 (rename σ Q) (fun _ ↦ γ) = rename σ (mobPull4 Q (fun _ ↦ γ)) := by
          rw [mobPull4, mobPull4, map_sum]
          refine Finset.sum_bij (fun T _ ↦ T.map σ.toEmbedding) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
          · intro T1 _ T2 _ h; ext j; have : σ j ∈ T1.map σ.toEmbedding ↔ σ j ∈ T2.map σ.toEmbedding := by rw [h]
            simpa [Finset.mem_map] using this
          · intro T _; refine ⟨T.map σ.toEmbedding, mem_univ _, ?_⟩; ext j; simp [Finset.mem_map, σ]
          · intro T _
            simp only [map_mul, rename_C, map_prod, map_add, rename_X]
            have hcoeff : (rename σ Q).coeff (∑ j ∈ T, Finsupp.single j 1) =
                Q.coeff (∑ j ∈ T.map σ.toEmbedding, Finsupp.single j 1) := by
              have hdom : ∑ j ∈ T, Finsupp.single j 1 =
                  Finsupp.mapDomain σ (∑ j ∈ T.map σ.toEmbedding, Finsupp.single j 1) := by
                rw [Finset.sum_map, Finsupp.mapDomain_finsetSum]
                refine Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.mapDomain_single, σ]
              rw [hdom, coeff_rename_mapDomain σ σ.injective]
            have hc' : (T.map σ.toEmbedding)ᶜ = Tᶜ.map σ.toEmbedding := by
              ext j; simp only [mem_compl, mem_map, Equiv.coe_toEmbedding]
              constructor
              · intro h; exact ⟨σ j, fun hj ↦ h ⟨σ j, hj, by simp [σ]⟩, by simp [σ]⟩
              · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (σ.injective hab ▸ hb)
            rw [hcoeff, hc', Finset.prod_map, Finset.prod_map]
            congr 1
            · congr 1; refine Finset.prod_congr rfl fun j _ ↦ by simp [σ]
            · refine Finset.prod_congr rfl fun j _ ↦ by simp [σ]
        have hQσ_bin : mobPull4 (rename σ Q) (fun _ ↦ γ) =
            C c1 * (∏ j ∈ S.map σ.toEmbedding, X j) + C c2 * (∏ j ∈ (S.map σ.toEmbedding)ᶜ, X j) := by
          rw [hcomm, hQbin, map_add, map_mul, map_mul, rename_C, rename_C, map_prod, map_prod]
          have hc' : (S.map σ.toEmbedding)ᶜ = Sᶜ.map σ.toEmbedding := by
            ext j; simp only [mem_compl, mem_map, Equiv.coe_toEmbedding]
            constructor
            · intro h; exact ⟨σ j, fun hj ↦ h ⟨σ j, hj, by simp [σ]⟩, by simp [σ]⟩
            · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (σ.injective hab ▸ hb)
          rw [hc', Finset.prod_map, Finset.prod_map]; simp [rename_X]
        have h := edge2_par_binom_opp_23 hc0 (irreducible_rename_gen_two hirr)
          (polyMA_rename_gen_two hMA) (vars_rename_gen_two hvars)
          ((genericAgree_rename_gen_two hMA).mpr hGA) hQσ hPσ hγ hc1 hc2 hQσ_bin
        have h2m : (2 : Fin 4) ∈ S.map σ.toEmbedding ↔ (1 : Fin 4) ∈ S := by
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨by rintro ⟨a, ha, h2a⟩; exact (by have : a = 1 := σ.injective (h2a.trans (by decide : (2 : Fin 4) = σ 1)); exact this ▸ ha),
            fun h1 ↦ ⟨1, h1, by decide⟩⟩
        have h3m : (3 : Fin 4) ∈ S.map σ.toEmbedding ↔ (3 : Fin 4) ∈ S := by
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨by rintro ⟨a, ha, h3a⟩; exact (by have : a = 3 := σ.injective (h3a.trans (by decide : (3 : Fin 4) = σ 3)); exact this ▸ ha),
            fun h3 ↦ ⟨3, h3, by decide⟩⟩
        rwa [h2m, h3m] at h
      -- Apply `edge2_par_binom_opp_23` to `revPoly P` ⇒ `0 ∈ S ↔ 1 ∉ S`!
      have hopp01 : (0 : Fin 4) ∈ S ↔ (1 : Fin 4) ∉ S := by
        -- `revPoly (C c0 * X_{i_k} + X_{j_k}) = C c0 * (C c0⁻¹ * X_{i_{3-k}} + X_{j_{3-k}})`!
        let Qr := mobPull4 (rename Fin.rev Q) (fun _ ↦ (c0, 0, 0, 1))
        have hQr : ∀ j : Fin 4, Qr.degreeOf j ≤ 1 := mobPull4_deg_le_one _ _
        have hPr : revPoly P = eval4Hom Qr (canA (.par c0⁻¹ (inv_ne_zero hc0))) (canB (.par c0⁻¹ (inv_ne_zero hc0))) := by
          have hQrev_deg : ∀ j : Fin 4, (rename Fin.rev Q).degreeOf j ≤ 1 := fun j ↦ by
            have := degreeOf_rename_of_injective Fin.rev_injective (p := Q) j.rev
            simpa [Fin.rev_rev] using this.le.trans (hQ j.rev)
          rw [eval4Hom_mobPull4 hQrev_deg]
          have hrev4 : ∀ k : Fin 4, k.rev = ![3, 2, 1, 0] k := by decide
          have hrev8 : ∀ v : Fin 8, v.rev = ![7, 6, 5, 4, 3, 2, 1, 0] v := by decide
          have hA_eq : (fun k ↦ C c0 * canA (.par c0⁻¹ (inv_ne_zero hc0)) k + C 0 * canB (.par c0⁻¹ (inv_ne_zero hc0)) k) =
              fun k ↦ revPoly (canA (.par c0 hc0) k.rev) := by
            have hstep : ∀ (i j : Fin 8),
                C c0 * (C c0⁻¹ * X j.rev + X i.rev) + C 0 * (1 : MvPolynomial (Fin 8) K) =
                revPoly (C c0 * X i + X j) := fun i j ↦ by
              simp only [revPoly, map_add, map_mul, rename_C, rename_X, map_zero, zero_mul, add_zero,
                mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, map_one, one_mul]; ring
            funext k; fin_cases k
            · exact hstep 5 7
            · exact hstep 3 6
            · exact hstep 1 4
            · exact hstep 0 2
          have hB_eq : (fun k ↦ C 0 * canA (.par c0⁻¹ (inv_ne_zero hc0)) k + C 1 * canB (.par c0⁻¹ (inv_ne_zero hc0)) k) =
              fun k ↦ revPoly (canB (.par c0 hc0) k.rev) := by
            funext k; simp [canB, revPoly]
          rw [hA_eq, hB_eq, hP, revPoly, eval4Hom, eval4Hom, map_sum]
          refine Finset.sum_bij (fun T _ ↦ T.map ⟨Fin.rev, Fin.rev_injective⟩) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
          · intro T1 _ T2 _ h; ext j
            have : j.rev ∈ T1.map ⟨Fin.rev, Fin.rev_injective⟩ ↔ j.rev ∈ T2.map ⟨Fin.rev, Fin.rev_injective⟩ := by rw [h]
            simpa [Finset.mem_map, Fin.rev_rev] using this
          · intro T _; refine ⟨T.map ⟨Fin.rev, Fin.rev_injective⟩, mem_univ _, ?_⟩
            ext j; simp [Finset.mem_map, Fin.rev_rev]
          · intro T _
            simp only [map_mul, rename_C, map_prod, revPoly]
            have hcoeff : Q.coeff (∑ j ∈ T, Finsupp.single j 1) =
                (rename Fin.rev Q).coeff (∑ j ∈ T.map ⟨Fin.rev, Fin.rev_injective⟩, Finsupp.single j 1) := by
              have hdom : ∑ j ∈ T.map ⟨Fin.rev, Fin.rev_injective⟩, Finsupp.single j 1 =
                  Finsupp.mapDomain Fin.rev (∑ j ∈ T, Finsupp.single j 1) := by
                rw [Finset.sum_map, Finsupp.mapDomain_finsetSum]
                refine Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.mapDomain_single]
              rw [hdom, coeff_rename_mapDomain Fin.rev Fin.rev_injective]
            have hAp : ∏ x ∈ T, rename Fin.rev (canA (.par c0 hc0) x) =
                ∏ j ∈ T.map ⟨Fin.rev, Fin.rev_injective⟩, rename Fin.rev (canA (.par c0 hc0) j.rev) := by
              rw [Finset.prod_map]; refine Finset.prod_congr rfl fun j _ ↦ by simp [Fin.rev_rev]
            have hBp : ∏ x ∈ Tᶜ, rename Fin.rev (canB (.par c0 hc0) x) =
                ∏ j ∈ (T.map ⟨Fin.rev, Fin.rev_injective⟩)ᶜ, rename Fin.rev (canB (.par c0 hc0) j.rev) := by
              simp [canB]
            rw [hcoeff, hAp, hBp]
        -- Compute `mobPull4 Qr (fun _ ↦ gmul (c0⁻¹, 0, 0, 1) γ)` = `C (c0⁻¹)^4 * rename Fin.rev Q_can`!
        let γ' := gmul (c0⁻¹, (0 : K), (0 : K), (1 : K)) γ
        have hγ' : gdet γ' ≠ 0 := by
          dsimp only [γ', gmul, gdet]; simp only [zero_mul, add_zero, zero_add, one_mul]
          have : c0⁻¹ * γ.1 * γ.2.2.2 - c0⁻¹ * γ.2.1 * γ.2.2.1 = c0⁻¹ * gdet γ := by simp [gdet]; ring
          rw [this]; exact mul_ne_zero (inv_ne_zero hc0) hγ
        have hQr_bin : mobPull4 Qr (fun _ ↦ γ') =
            C c1 * (∏ j ∈ S.map ⟨Fin.rev, Fin.rev_injective⟩, X j) +
            C c2 * (∏ j ∈ (S.map ⟨Fin.rev, Fin.rev_injective⟩)ᶜ, X j) := by
          have hQrev_deg : ∀ j : Fin 4, (rename Fin.rev Q).degreeOf j ≤ 1 := fun j ↦ by
            have := degreeOf_rename_of_injective Fin.rev_injective (p := Q) j.rev
            simpa [Fin.rev_rev] using this.le.trans (hQ j.rev)
          have hmp_comp : mobPull4 Qr (fun _ ↦ γ') = mobPull4 (rename Fin.rev Q) (fun _ ↦ γ) := by
            have h1 := eval4Hom_mobPull4 hQr (canA (.par 1 one_ne_zero)) (canB (.par 1 one_ne_zero)) (fun _ ↦ γ')
            have h2 := eval4Hom_mobPull4 hQrev_deg
              (fun k ↦ C γ'.1 * canA (.par 1 one_ne_zero) k + C γ'.2.1 * canB (.par 1 one_ne_zero) k)
              (fun k ↦ C γ'.2.2.1 * canA (.par 1 one_ne_zero) k + C γ'.2.2.2 * canB (.par 1 one_ne_zero) k)
              (fun _ ↦ (c0, 0, 0, 1))
            have h3 := eval4Hom_mobPull4 hQrev_deg (canA (.par 1 one_ne_zero)) (canB (.par 1 one_ne_zero)) (fun _ ↦ γ)
            have hA' : (fun k ↦ C c0 * (C γ'.1 * canA (.par 1 one_ne_zero) k + C γ'.2.1 * canB (.par 1 one_ne_zero) k) +
                C 0 * (C γ'.2.2.1 * canA (.par 1 one_ne_zero) k + C γ'.2.2.2 * canB (.par 1 one_ne_zero) k)) =
                fun k ↦ C γ.1 * canA (.par 1 one_ne_zero) k + C γ.2.1 * canB (.par 1 one_ne_zero) k := by
              funext k; dsimp only [γ', gmul]
              simp only [map_zero, zero_mul, add_zero, zero_add, one_mul, mul_add,
                ← mul_assoc, ← C_mul, mul_inv_cancel_left₀ hc0]
            have hB' : (fun k ↦ C 0 * (C γ'.1 * canA (.par 1 one_ne_zero) k + C γ'.2.1 * canB (.par 1 one_ne_zero) k) +
                C 1 * (C γ'.2.2.1 * canA (.par 1 one_ne_zero) k + C γ'.2.2.2 * canB (.par 1 one_ne_zero) k)) =
                fun k ↦ C γ.2.2.1 * canA (.par 1 one_ne_zero) k + C γ.2.2.2 * canB (.par 1 one_ne_zero) k := by
              funext k; dsimp only [γ', gmul]; simp
            have hEq : eval4Hom (mobPull4 Qr (fun _ ↦ γ')) (canA (.par 1 one_ne_zero)) (canB (.par 1 one_ne_zero)) =
                eval4Hom (mobPull4 (rename Fin.rev Q) (fun _ ↦ γ)) (canA (.par 1 one_ne_zero)) (canB (.par 1 one_ne_zero)) := by
              rw [h1]; dsimp only [Qr]; rw [h2, hA', hB', ← h3]
            have hsig := congrArg (aeval (canSigma (.par (1 : K) one_ne_zero))) hEq
            rwa [aeval_canSigma_eval4Hom (.par 1 one_ne_zero) (mobPull4_deg_le_one Qr _),
              aeval_canSigma_eval4Hom (.par 1 one_ne_zero) (mobPull4_deg_le_one _ _)] at hsig
          rw [hmp_comp]
          have hcomm : mobPull4 (rename Fin.rev Q) (fun _ ↦ γ) = rename Fin.rev (mobPull4 Q (fun _ ↦ γ)) := by
            rw [mobPull4, mobPull4, map_sum]
            refine Finset.sum_bij (fun T _ ↦ T.map ⟨Fin.rev, Fin.rev_injective⟩) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
            · intro T1 _ T2 _ h; ext j
              have : j.rev ∈ T1.map ⟨Fin.rev, Fin.rev_injective⟩ ↔ j.rev ∈ T2.map ⟨Fin.rev, Fin.rev_injective⟩ := by rw [h]
              simpa [Finset.mem_map, Fin.rev_rev] using this
            · intro T _; refine ⟨T.map ⟨Fin.rev, Fin.rev_injective⟩, mem_univ _, ?_⟩
              ext j; simp [Finset.mem_map, Fin.rev_rev]
            · intro T _
              simp only [map_mul, rename_C, map_prod, map_add, rename_X]
              have hcoeff : (rename Fin.rev Q).coeff (∑ j ∈ T, Finsupp.single j 1) =
                  Q.coeff (∑ j ∈ T.map ⟨Fin.rev, Fin.rev_injective⟩, Finsupp.single j 1) := by
                have hdom : ∑ j ∈ T, Finsupp.single j 1 =
                    Finsupp.mapDomain Fin.rev (∑ j ∈ T.map ⟨Fin.rev, Fin.rev_injective⟩, Finsupp.single j 1) := by
                  rw [Finset.sum_map, Finsupp.mapDomain_finsetSum]
                  refine Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.mapDomain_single, Fin.rev_rev]
                rw [hdom, coeff_rename_mapDomain Fin.rev Fin.rev_injective]
              have hc' : (T.map ⟨Fin.rev, Fin.rev_injective⟩)ᶜ = Tᶜ.map ⟨Fin.rev, Fin.rev_injective⟩ := by
                ext j; simp only [mem_compl, mem_map, Function.Embedding.coeFn_mk]
                constructor
                · intro h; exact ⟨j.rev, fun hj ↦ h ⟨j.rev, hj, Fin.rev_rev j⟩, Fin.rev_rev j⟩
                · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (Fin.rev_injective hab ▸ hb)
              rw [hcoeff, hc', Finset.prod_map, Finset.prod_map]
              congr 1
              · congr 1; refine Finset.prod_congr rfl fun j _ ↦ by simp [Fin.rev_rev]
              · refine Finset.prod_congr rfl fun j _ ↦ by simp [Fin.rev_rev]
          rw [hcomm, hQbin, map_add, map_mul, map_mul, rename_C, rename_C, map_prod, map_prod]
          have hc' : (S.map ⟨Fin.rev, Fin.rev_injective⟩)ᶜ = Sᶜ.map ⟨Fin.rev, Fin.rev_injective⟩ := by
            ext j; simp only [mem_compl, mem_map, Function.Embedding.coeFn_mk]
            constructor
            · intro h; exact ⟨j.rev, fun hj ↦ h ⟨j.rev, hj, Fin.rev_rev j⟩, Fin.rev_rev j⟩
            · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (Fin.rev_injective hab ▸ hb)
          rw [hc', Finset.prod_map, Finset.prod_map]; simp [rename_X]
        have h := edge2_par_binom_opp_23 (inv_ne_zero hc0) (irreducible_revPoly hirr)
          (polyMA_revPoly hMA) (vars_revPoly_eq_univ hvars)
          ((genericAgree_revPoly_iff hirr hMA hvars).mpr hGA) hQr hPr hγ' hc1 hc2 hQr_bin
        have h2m : (2 : Fin 4) ∈ S.map ⟨Fin.rev, Fin.rev_injective⟩ ↔ (1 : Fin 4) ∈ S := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨by rintro ⟨a, ha, h2a⟩; exact (by have : a = 1 := Fin.rev_injective (by simpa [Fin.rev] using h2a); exact this ▸ ha),
            fun h1 ↦ ⟨1, h1, by decide⟩⟩
        have h3m : (3 : Fin 4) ∈ S.map ⟨Fin.rev, Fin.rev_injective⟩ ↔ (0 : Fin 4) ∈ S := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨by rintro ⟨a, ha, h3a⟩; exact (by have : a = 0 := Fin.rev_injective (by simpa [Fin.rev] using h3a); exact this ▸ ha),
            fun h0 ↦ ⟨0, h0, by decide⟩⟩
        rw [h2m, h3m] at h
        exact ⟨fun h0 h1 ↦ h.mp h1 h0, fun h1 ↦ by_contra fun h0 ↦ h1 (h.mpr h0)⟩
      -- From `hopp23, hopp13, hopp01`: `S.card = 2` and `Sᶜ.card = 2`!
      have hScard : S.card = 2 ∧ Sᶜ.card = 2 := by
        have hS_eq : S = {0, 3} ∨ S = {1, 2} := by
          by_cases h3 : (3 : Fin 4) ∈ S
          · left; ext j; fin_cases j <;> simp_all
          · right; ext j; fin_cases j <;> simp_all
        rcases hS_eq with rfl | rfl <;> decide
      -- Together with `p = 0 ∨ r = 0`, EVERY monomial in `P` has `totalDegree ≤ 2`!
      have hP_deg : P.totalDegree ≤ 2 := by
        rw [hP_from_Qcan]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        -- Compute `eval4Hom Q_can A' B'` directly on the 2 binomial terms `S` and `Sᶜ`!
        let A' := fun k ↦ C p * canA (.par c0 hc0) k + C q * canB (.par c0 hc0) k
        let B' := fun k ↦ C r * canA (.par c0 hc0) k + C s * canB (.par c0 hc0) k
        have hAB_eval : eval4Hom Q_can A' B' =
            C c1 * (∏ j ∈ S, A' j) * (∏ j ∈ Sᶜ, B' j) +
            C c2 * (∏ j ∈ Sᶜ, A' j) * (∏ j ∈ S, B' j) := by
          rw [eval4Hom]
          have hS_ne_Sc : S ≠ Sᶜ := fun h ↦ by
            have := congrArg (fun T : Finset (Fin 4) ↦ (3 : Fin 4) ∈ T) h; simp at this
          have hcoeff_bin : ∀ T : Finset (Fin 4),
              Q_can.coeff (∑ j ∈ T, Finsupp.single j 1) =
                if T = S then c1 else if T = Sᶜ then c2 else 0 := fun T ↦ by
            have hprod_mon : ∀ U : Finset (Fin 4), ∏ j ∈ U, (X j : MvPolynomial (Fin 4) K) =
                monomial (∑ j ∈ U, Finsupp.single j 1) (1 : K) := by
              intro U; induction U using Finset.induction_on with
              | empty => simp [monomial_zero']
              | insert a u ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
            have hsum_inj : ∀ U V : Finset (Fin 4),
                (∑ j ∈ U, Finsupp.single j (1 : ℕ)) = ∑ j ∈ V, Finsupp.single j 1 ↔ U = V := fun U V ↦ by
              constructor
              · intro h; ext j
                have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) h
                simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
                  Finset.filter_eq'] at this
                by_cases hU : j ∈ U <;> by_cases hV : j ∈ V <;> simp_all
              · rintro rfl; rfl
            dsimp only [Q_can]; rw [hQbin, hprod_mon S, hprod_mon Sᶜ]
            simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_monomial,
              mul_ite, mul_one, mul_zero, eq_comm (a := ∑ j ∈ S, Finsupp.single j 1),
              eq_comm (a := ∑ j ∈ Sᶜ, Finsupp.single j 1), hsum_inj]
            by_cases hTS : T = S
            · subst hTS; simp [hS_ne_Sc]
            · by_cases hTSc : T = Sᶜ
              · subst hTSc; simp [hS_ne_Sc.symm]
              · simp [hTS, hTSc]
          simp_rw [hcoeff_bin]
          rw [Finset.sum_eq_add S Sᶜ hS_ne_Sc (fun T _ h12 ↦ by simp [h12.1, h12.2])
            (fun h ↦ absurd (mem_univ S) h) (fun h ↦ absurd (mem_univ Sᶜ) h)]
          simp [hS_ne_Sc, hS_ne_Sc.symm, compl_compl]
        rw [hAB_eval]
        have hA'_lin : ∀ j : Fin 4, (A' j).totalDegree ≤ 1 := fun j ↦ by
          dsimp only [A']; simp only [canA, canB, mul_one]
          have : C p * (C c0 * X (edge2Pair j).1 + X (edge2Pair j).2) + C q =
              C (p * c0) * X (edge2Pair j).1 + C p * X (edge2Pair j).2 + C q := by simp [map_mul]; ring
          rw [this]; exact totalDegree_lin3_le_one _ _ _ _ _
        have hB'_lin : ∀ j : Fin 4, (B' j).totalDegree ≤ 1 := fun j ↦ by
          dsimp only [B']; simp only [canA, canB, mul_one]
          have : C r * (C c0 * X (edge2Pair j).1 + X (edge2Pair j).2) + C s =
              C (r * c0) * X (edge2Pair j).1 + C r * X (edge2Pair j).2 + C s := by simp [map_mul]; ring
          rw [this]; exact totalDegree_lin3_le_one _ _ _ _ _
        rcases hpr0 with hp0 | hr0
        · have hA'_0 : ∀ T : Finset (Fin 4), (∏ j ∈ T, A' j).totalDegree = 0 := fun T ↦ by
            have : ∀ j : Fin 4, A' j = C q := fun j ↦ by simp [A', hp0, canB]
            simp_rw [this, Finset.prod_const, ← map_pow, totalDegree_C]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · refine (totalDegree_mul _ _).trans ?_
            have h1 : (C c1 * ∏ j ∈ S, A' j).totalDegree = 0 := Nat.eq_zero_of_le_zero
              ((totalDegree_mul _ _).trans (by rw [totalDegree_C, hA'_0]))
            rw [h1, zero_add]; exact totalDegree_prod_lin_le hScard.2.le B' (fun j _ ↦ hB'_lin j)
          · refine (totalDegree_mul _ _).trans ?_
            have h1 : (C c2 * ∏ j ∈ Sᶜ, A' j).totalDegree = 0 := Nat.eq_zero_of_le_zero
              ((totalDegree_mul _ _).trans (by rw [totalDegree_C, hA'_0]))
            rw [h1, zero_add]; exact totalDegree_prod_lin_le hScard.1.le B' (fun j _ ↦ hB'_lin j)
        · have hB'_0 : ∀ T : Finset (Fin 4), (∏ j ∈ T, B' j).totalDegree = 0 := fun T ↦ by
            have : ∀ j : Fin 4, B' j = C s := fun j ↦ by simp [B', hr0, canB]
            simp_rw [this, Finset.prod_const, ← map_pow, totalDegree_C]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · refine (totalDegree_mul _ _).trans ?_
            rw [hB'_0, add_zero]
            refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_C, zero_add]; exact totalDegree_prod_lin_le hScard.1.le A' (fun j _ ↦ hA'_lin j)
          · refine (totalDegree_mul _ _).trans ?_
            rw [hB'_0, add_zero]
            refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_C, zero_add]; exact totalDegree_prod_lin_le hScard.2.le A' (fun j _ ↦ hA'_lin j)
      exact irrClass_of_totalDegree_le_two h2 hirr hMA hP_deg hvars hGA
    | hypPos =>
      -- Both B1 and B2 force `(q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)`!
      have hdiag : (q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0) := by
        by_cases h23 : ((2 : Fin 4) ∈ S ↔ (3 : Fin 4) ∈ S)
        · obtain ⟨T, a, b, ha, hb, h2T, h3T, hQT⟩ :
              ∃ (T : Finset (Fin 4)) (a b : K), a ≠ 0 ∧ b ≠ 0 ∧ (2 : Fin 4) ∈ T ∧ (3 : Fin 4) ∈ T ∧
                mobPull4 Q (fun _ ↦ γ) = C a * (∏ j ∈ T, X j) + C b * (∏ j ∈ Tᶜ, X j) := by
            by_cases h2' : (2 : Fin 4) ∈ S
            · exact ⟨S, c1, c2, hc1, hc2, h2', h23.mp h2', hQbin⟩
            · exact ⟨Sᶜ, c2, c1, hc2, hc1, Finset.mem_compl.mpr h2',
                Finset.mem_compl.mpr (mt h23.mpr h2'), by rw [hQbin, compl_compl, add_comm]⟩
          let T01 := T.filter (fun j : Fin 4 ↦ j = 0 ∨ j = 1)
          have hT_split : T = insert 2 (insert 3 T01) := by ext j; simp only [T01, mem_insert, mem_filter]; fin_cases j <;> simp [h2T, h3T]
          have hTc_sub : Tᶜ ⊆ {0, 1} := fun j hj ↦ by have := Finset.mem_compl.mp hj; fin_cases j <;> simp_all
          let Kv : RatF (Fin 11) K := -(algebraMap K _ b / algebraMap K _ a) * ((∏ j ∈ Tᶜ, Z j) / (∏ j ∈ T01, Z j))
          have ha' : algebraMap K (RatF (Fin 11) K) a ≠ 0 := fun h ↦ ha ((algebraMap K _).injective (by rw [h, map_zero]))
          have hb' : algebraMap K (RatF (Fin 11) K) b ≠ 0 := fun h ↦ hb ((algebraMap K _).injective (by rw [h, map_zero]))
          have hT01_ne : (∏ j ∈ T01, Z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hZ_ne j
          have hTc_ne : (∏ j ∈ Tᶜ, Z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hZ_ne j
          have hKv0 : Kv ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha')) (div_ne_zero hTc_ne hT01_ne)
          have hZ23 : Z 2 * Z 3 = Kv := by
            have h0 := hQcan_Z c; rw [hQT] at h0
            simp only [map_add, map_mul, aeval_C, map_prod, aeval_X] at h0
            rw [hT_split, Finset.prod_insert (by simp [T01]), Finset.prod_insert (by simp [T01]), ← hT_split] at h0
            dsimp only [Kv]; rw [neg_mul]; conv_rhs => rw [div_mul_div_comm]
            rw [← neg_div, eq_div_iff (mul_ne_zero ha' hT01_ne)]; linear_combination h0
          have hKy : pderivFrac u_y Kv = 0 := by
            have hp_zero : ∀ (U : Finset (Fin 4)), U ⊆ {0, 1} → pderivFrac u_y (∏ j ∈ U, Z j) = 0 := by
              intro U hU; induction U using Finset.induction_on with
              | empty => simp [pderivFrac_one]
              | insert x s hx ih =>
                rw [Finset.prod_insert hx, pderivFrac_mul, ih (fun j hj ↦ hU (mem_insert_of_mem hj))]
                have hx01 := hU (mem_insert_self _ _)
                simp only [mem_insert, mem_singleton] at hx01
                rcases hx01 with rfl | rfl
                · rw [hdZ_zero u_y 0 hy0]; simp
                · rw [hdZ_zero u_y 1 hy1]; simp
            dsimp only [Kv]
            rw [pderivFrac_mul, pderivFrac_neg, pderivFrac_div, pderivFrac_C, pderivFrac_C,
              pderivFrac_div, hp_zero Tᶜ hTc_sub, hp_zero T01 (fun j hj ↦ by
                have := (Finset.mem_filter.mp hj).2; rcases this with rfl | rfl <;> simp)]
            simp
          have hKK : pderivFrac u_K Kv ≠ 0 := by
            have hlog : ∀ (j0 j1 : Fin 4), j0 ≠ j1 → (j0 = 0 ∧ j1 = 1 ∨ j0 = 1 ∧ j1 = 0) →
                pderivFrac u_K (Z j0) ≠ 0 → pderivFrac u_K (Z j1) = 0 → pderivFrac u_K Kv ≠ 0 := by
              intro j0 j1 hj01 hpair hd0 hd1
              have hU_case : ∀ (U : Finset (Fin 4)), U ⊆ {j0, j1} →
                  (j0 ∈ U → pderivFrac u_K (∏ j ∈ U, Z j) = (pderivFrac u_K (Z j0) / Z j0) * (∏ j ∈ U, Z j)) ∧
                  (j0 ∉ U → pderivFrac u_K (∏ j ∈ U, Z j) = 0) := by
                intro U hU; constructor
                · intro hj0U; rw [← Finset.mul_prod_erase U _ hj0U, pderivFrac_mul]
                  have her_sub : U.erase j0 ⊆ {j1} := fun j hj ↦ by
                    have h1 := hU (Finset.mem_of_mem_erase hj); have h2 := Finset.ne_of_mem_erase hj
                    simp only [mem_insert, mem_singleton] at h1 ⊢; exact h1.resolve_left h2
                  have her_0 : pderivFrac u_K (∏ j ∈ U.erase j0, Z j) = 0 := by
                    rcases Finset.subset_singleton_iff.mp her_sub with h | h <;> rw [h]
                    · simp [pderivFrac_one]
                    · simp [hd1]
                  rw [her_0, mul_zero, add_zero]; field_simp [hZ_ne j0]
                · intro hj0n
                  have hsub : U ⊆ {j1} := fun j hj ↦ by
                    have h1 := hU hj; simp only [mem_insert, mem_singleton] at h1 ⊢
                    exact h1.resolve_left fun heq ↦ hj0n (heq ▸ hj)
                  rcases Finset.subset_singleton_iff.mp hsub with h | h <;> rw [h]
                  · simp [pderivFrac_one]
                  · simp [hd1]
              have hT01_s : T01 ⊆ {j0, j1} := fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases j <;> simp_all)
              have hTc_s : Tᶜ ⊆ {j0, j1} := fun j hj ↦ by have := hTc_sub hj; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases j <;> simp_all)
              dsimp only [Kv]
              rw [pderivFrac_mul, pderivFrac_neg, pderivFrac_div, pderivFrac_C, pderivFrac_C,
                zero_mul, mul_zero, sub_self, zero_div, neg_zero, zero_mul, zero_add, pderivFrac_div]
              have h0_mem : j0 ∈ T01 ↔ j0 ∉ Tᶜ := by
                simp only [T01, mem_filter, mem_compl, not_not]; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
              by_cases hj0 : j0 ∈ T01
              · rw [(hU_case Tᶜ hTc_s).2 (h0_mem.mp hj0), (hU_case T01 hT01_s).1 hj0, zero_mul, zero_sub]
                refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha'))
                  (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hTc_ne (mul_ne_zero (div_ne_zero hd0 (hZ_ne j0)) hT01_ne)))
                    (pow_ne_zero 2 hT01_ne))
              · rw [(hU_case Tᶜ hTc_s).1 (not_not.mp (mt h0_mem.mpr hj0)), (hU_case T01 hT01_s).2 hj0, mul_zero, sub_zero]
                refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha'))
                  (div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hd0 (hZ_ne j0)) hTc_ne) hT01_ne)
                    (pow_ne_zero 2 hT01_ne))
            rcases hK01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact hlog 0 1 (by decide) (Or.inl ⟨rfl, rfl⟩) (hdZ_ne u_K 0 h0) (hdZ_zero u_K 1 h1)
            · exact hlog 1 0 (by decide) (Or.inr ⟨rfl, rfl⟩) (hdZ_ne u_K 1 h1) (hdZ_zero u_K 0 h0)
          have hQ23 : aeval Z (pderiv 2 Q_can) / aeval Z (pderiv 3 Q_can) = Z 3 / Z 2 := by
            dsimp only [Q_can]
            simp only [hQT, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero,
              map_mul, aeval_C, hpderiv_prod, h2T, h3T, Finset.mem_compl, not_true_eq_false, ↓reduceIte]
            have h2e : T.erase 2 = insert 3 T01 := by rw [hT_split, Finset.erase_insert (by simp [T01])]
            have h3e : T.erase 3 = insert 2 T01 := by ext j; simp only [T01, mem_erase, mem_insert, mem_filter]; fin_cases j <;> simp [h2T, h3T]
            rw [h2e, h3e, Finset.prod_insert (by simp [T01]), Finset.prod_insert (by simp [T01])]
            have hmul : (algebraMap K _ a * (Z 3 * ∏ j ∈ T01, Z j)) * Z 2 =
                Z 3 * (algebraMap K _ a * (Z 2 * ∏ j ∈ T01, Z j)) := by ring
            exact (div_eq_div_iff (mul_ne_zero ha' (mul_ne_zero (hZ_ne 2) hT01_ne)) (hZ_ne 2)).mpr hmul
          rw [hQ23] at hconst
          exact step4_kill_hyp_b1 hΔ hKy hy2 hKK hKv0 (hY_hyp_ne c 2) (hY_hyp_ne c 3)
            (hden_ne c 2) (hden_ne c 3) hnum2_ne hZ23 hconst
        · obtain ⟨T, a, b, ha, hb, h3T, h2nT, hQT⟩ :
              ∃ (T : Finset (Fin 4)) (a b : K), a ≠ 0 ∧ b ≠ 0 ∧ (3 : Fin 4) ∈ T ∧ (2 : Fin 4) ∉ T ∧
                mobPull4 Q (fun _ ↦ γ) = C a * (∏ j ∈ T, X j) + C b * (∏ j ∈ Tᶜ, X j) := by
            by_cases h3 : (3 : Fin 4) ∈ S
            · exact ⟨S, c1, c2, hc1, hc2, h3, fun h2 ↦ h23 ⟨fun _ ↦ h3, fun _ ↦ h2⟩, hQbin⟩
            · exact ⟨Sᶜ, c2, c1, hc2, hc1, Finset.mem_compl.mpr h3,
                fun h2c ↦ h23 ⟨fun h2 ↦ absurd h2 (Finset.mem_compl.mp h2c), fun h3' ↦ absurd h3' h3⟩,
                by rw [hQbin, compl_compl, add_comm]⟩
          obtain ⟨Kv, hKv0, hKy, hKK, hZ32, hQ23⟩ := hex_B2 T a b ha hb h3T h2nT hQT
          rw [hQ23] at hconst
          exact step4_kill_hyp_b2 hΔ hKy hy2 hKK hKv0 (hY_hyp_ne c 2) (hY_hyp_ne c 3)
            (hden_ne c 2) (hden_ne c 3) hZ32 hconst
      -- With `(q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)`, `P` is a complementary binomial on `Fin 8`!
      let A' := fun k ↦ C p * canA .hypPos k + C q * canB .hypPos k
      let B' := fun k ↦ C r * canA .hypPos k + C s * canB .hypPos k
      have hAB_eval : eval4Hom Q_can A' B' =
          C c1 * (∏ j ∈ S, A' j) * (∏ j ∈ Sᶜ, B' j) + C c2 * (∏ j ∈ Sᶜ, A' j) * (∏ j ∈ S, B' j) := by
        rw [eval4Hom]
        have hS_ne_Sc : S ≠ Sᶜ := fun h ↦ by have := congrArg (fun T : Finset (Fin 4) ↦ (3 : Fin 4) ∈ T) h; simp at this
        have hcoeff_bin : ∀ T : Finset (Fin 4),
            Q_can.coeff (∑ j ∈ T, Finsupp.single j 1) = if T = S then c1 else if T = Sᶜ then c2 else 0 := fun T ↦ by
          have hprod_mon : ∀ U : Finset (Fin 4), ∏ j ∈ U, (X j : MvPolynomial (Fin 4) K) =
              monomial (∑ j ∈ U, Finsupp.single j 1) (1 : K) := by
            intro U; induction U using Finset.induction_on with
            | empty => simp [monomial_zero']
            | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
          have hsum_inj : ∀ U V : Finset (Fin 4), (∑ j ∈ U, Finsupp.single j (1 : ℕ)) = ∑ j ∈ V, Finsupp.single j 1 ↔ U = V := fun U V ↦ by
            constructor
            · intro h; ext j; have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) h
              simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Finset.filter_eq'] at this
              by_cases hU : j ∈ U <;> by_cases hV : j ∈ V <;> simp_all
            · rintro rfl; rfl
          dsimp only [Q_can]; rw [hQbin, hprod_mon S, hprod_mon Sᶜ]
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_monomial,
            mul_ite, mul_one, mul_zero, eq_comm (a := ∑ j ∈ S, Finsupp.single j 1),
            eq_comm (a := ∑ j ∈ Sᶜ, Finsupp.single j 1), hsum_inj]
          by_cases hTS : T = S
          · subst hTS; simp [hS_ne_Sc]
          · by_cases hTSc : T = Sᶜ
            · subst hTSc; simp [hS_ne_Sc.symm]
            · simp [hTS, hTSc]
        simp_rw [hcoeff_bin]
        rw [Finset.sum_eq_add S Sᶜ hS_ne_Sc (fun T _ h12 ↦ by simp [h12.1, h12.2])
          (fun h ↦ absurd (mem_univ S) h) (fun h ↦ absurd (mem_univ Sᶜ) h)]
        simp [hS_ne_Sc, hS_ne_Sc.symm, compl_compl]
      have hprod_biU : ∀ U : Finset (Fin 4),
          (∏ j ∈ U, (X (edge2Pair j).1 : MvPolynomial (Fin 8) K)) *
          (∏ j ∈ U, (X (edge2Pair j).2 : MvPolynomial (Fin 8) K)) =
          ∏ v ∈ U.biUnion edge2Slots, X v := fun U ↦ by
        rw [← Finset.prod_mul_distrib,
          Finset.prod_biUnion (fun i _ j _ hij ↦ edge2Slots_pairwise_disjoint i j hij)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hne : (edge2Pair j).1 ≠ (edge2Pair j).2 := by fin_cases j <;> decide
        have hset : edge2Slots j = {(edge2Pair j).1, (edge2Pair j).2} := by fin_cases j <;> decide
        rw [hset, Finset.prod_pair hne]
      have hbiU_compl : (S.biUnion edge2Slots)ᶜ = Sᶜ.biUnion edge2Slots := by
        ext v; simp only [mem_compl, mem_biUnion]
        constructor
        · intro h
          have hv := edge2Slots_biUnion_univ ▸ mem_univ v
          obtain ⟨k, -, hk⟩ := mem_biUnion.mp hv
          exact ⟨k, fun hkS ↦ h ⟨k, hkS, hk⟩, hk⟩
        · rintro ⟨k, hkSc, hk⟩ ⟨j, hjS, hj⟩
          by_cases hkj : k = j
          · exact hkSc (hkj ▸ hjS)
          · exact Finset.disjoint_left.mp (edge2Slots_pairwise_disjoint k j hkj) hk hj
      rw [hAB_eval] at hP_from_Qcan
      rcases hdiag with ⟨hq0, hr0⟩ | ⟨hp0, hs0⟩
      · have hp_ne : p ≠ 0 := fun h ↦ hΔ (by simp [h, hr0])
        have hs_ne : s ≠ 0 := fun h ↦ hΔ (by simp [h, hr0])
        have hA'_eq : ∀ j : Fin 4, A' j = C p * (X (edge2Pair j).1 * X (edge2Pair j).2) := fun j ↦ by
          simp [A', hq0, canA]
        have hB'_eq : ∀ j : Fin 4, B' j = C s := fun j ↦ by simp [B', hr0, canB]
        let a' := (gdet γ ^ 4)⁻¹ * (c1 * p ^ S.card * s ^ Sᶜ.card)
        let b' := (gdet γ ^ 4)⁻¹ * (c2 * p ^ Sᶜ.card * s ^ S.card)
        have ha'_ne : a' ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 4 hγ))
          (mul_ne_zero (mul_ne_zero hc1 (pow_ne_zero _ hp_ne)) (pow_ne_zero _ hs_ne))
        have hb'_ne : b' ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 4 hγ))
          (mul_ne_zero (mul_ne_zero hc2 (pow_ne_zero _ hp_ne)) (pow_ne_zero _ hs_ne))
        have hP_bin : P = C a' * (∏ v ∈ S.biUnion edge2Slots, X v) +
            C b' * (∏ v ∈ (S.biUnion edge2Slots)ᶜ, X v) := by
          rw [hP_from_Qcan, hbiU_compl]
          simp_rw [hA'_eq, hB'_eq, Finset.prod_mul_distrib, Finset.prod_const, hprod_biU]
          simp only [a', b', map_mul, map_pow]; ring
        rw [hP_bin] at hGA ⊢
        exact O2Direct.irrClass_of_complementary_binomial (S.biUnion edge2Slots) ha'_ne hb'_ne hGA
      · have hq_ne : q ≠ 0 := fun h ↦ hΔ (by simp [h, hp0])
        have hr_ne : r ≠ 0 := fun h ↦ hΔ (by simp [h, hp0])
        have hA'_eq : ∀ j : Fin 4, A' j = C q := fun j ↦ by simp [A', hp0, canB]
        have hB'_eq : ∀ j : Fin 4, B' j = C r * (X (edge2Pair j).1 * X (edge2Pair j).2) := fun j ↦ by
          simp [B', hs0, canA]
        let a' := (gdet γ ^ 4)⁻¹ * (c2 * q ^ Sᶜ.card * r ^ S.card)
        let b' := (gdet γ ^ 4)⁻¹ * (c1 * q ^ S.card * r ^ Sᶜ.card)
        have ha'_ne : a' ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 4 hγ))
          (mul_ne_zero (mul_ne_zero hc2 (pow_ne_zero _ hq_ne)) (pow_ne_zero _ hr_ne))
        have hb'_ne : b' ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 4 hγ))
          (mul_ne_zero (mul_ne_zero hc1 (pow_ne_zero _ hq_ne)) (pow_ne_zero _ hr_ne))
        have hP_bin : P = C a' * (∏ v ∈ S.biUnion edge2Slots, X v) +
            C b' * (∏ v ∈ (S.biUnion edge2Slots)ᶜ, X v) := by
          rw [hP_from_Qcan, hbiU_compl]
          simp_rw [hA'_eq, hB'_eq, Finset.prod_mul_distrib, Finset.prod_const, hprod_biU]
          simp only [a', b', map_mul, map_pow]; ring
        rw [hP_bin] at hGA ⊢
        exact O2Direct.irrClass_of_complementary_binomial (S.biUnion edge2Slots) ha'_ne hb'_ne hGA
    | hypNeg =>
      -- Exact same B1 / B2 kill ⇒ `(q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)` ⇒ complementary binomial!
      have hdiag : (q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0) := by
        by_cases h23 : ((2 : Fin 4) ∈ S ↔ (3 : Fin 4) ∈ S)
        · obtain ⟨T, a, b, ha, hb, h2T, h3T, hQT⟩ :
              ∃ (T : Finset (Fin 4)) (a b : K), a ≠ 0 ∧ b ≠ 0 ∧ (2 : Fin 4) ∈ T ∧ (3 : Fin 4) ∈ T ∧
                mobPull4 Q (fun _ ↦ γ) = C a * (∏ j ∈ T, X j) + C b * (∏ j ∈ Tᶜ, X j) := by
            by_cases h2' : (2 : Fin 4) ∈ S
            · exact ⟨S, c1, c2, hc1, hc2, h2', h23.mp h2', hQbin⟩
            · exact ⟨Sᶜ, c2, c1, hc2, hc1, Finset.mem_compl.mpr h2',
                Finset.mem_compl.mpr (mt h23.mpr h2'), by rw [hQbin, compl_compl, add_comm]⟩
          let T01 := T.filter (fun j : Fin 4 ↦ j = 0 ∨ j = 1)
          have hT_split : T = insert 2 (insert 3 T01) := by ext j; simp only [T01, mem_insert, mem_filter]; fin_cases j <;> simp [h2T, h3T]
          have hTc_sub : Tᶜ ⊆ {0, 1} := fun j hj ↦ by have := Finset.mem_compl.mp hj; fin_cases j <;> simp_all
          let Kv : RatF (Fin 11) K := -(algebraMap K _ b / algebraMap K _ a) * ((∏ j ∈ Tᶜ, Z j) / (∏ j ∈ T01, Z j))
          have ha' : algebraMap K (RatF (Fin 11) K) a ≠ 0 := fun h ↦ ha ((algebraMap K _).injective (by rw [h, map_zero]))
          have hb' : algebraMap K (RatF (Fin 11) K) b ≠ 0 := fun h ↦ hb ((algebraMap K _).injective (by rw [h, map_zero]))
          have hT01_ne : (∏ j ∈ T01, Z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hZ_ne j
          have hTc_ne : (∏ j ∈ Tᶜ, Z j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hZ_ne j
          have hKv0 : Kv ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha')) (div_ne_zero hTc_ne hT01_ne)
          have hZ23 : Z 2 * Z 3 = Kv := by
            have h0 := hQcan_Z c; rw [hQT] at h0
            simp only [map_add, map_mul, aeval_C, map_prod, aeval_X] at h0
            rw [hT_split, Finset.prod_insert (by simp [T01]), Finset.prod_insert (by simp [T01]), ← hT_split] at h0
            dsimp only [Kv]; rw [neg_mul]; conv_rhs => rw [div_mul_div_comm]
            rw [← neg_div, eq_div_iff (mul_ne_zero ha' hT01_ne)]; linear_combination h0
          have hKy : pderivFrac u_y Kv = 0 := by
            have hp_zero : ∀ (U : Finset (Fin 4)), U ⊆ {0, 1} → pderivFrac u_y (∏ j ∈ U, Z j) = 0 := by
              intro U hU; induction U using Finset.induction_on with
              | empty => simp [pderivFrac_one]
              | insert x s hx ih =>
                rw [Finset.prod_insert hx, pderivFrac_mul, ih (fun j hj ↦ hU (mem_insert_of_mem hj))]
                have hx01 := hU (mem_insert_self _ _)
                simp only [mem_insert, mem_singleton] at hx01
                rcases hx01 with rfl | rfl
                · rw [hdZ_zero u_y 0 hy0]; simp
                · rw [hdZ_zero u_y 1 hy1]; simp
            dsimp only [Kv]
            rw [pderivFrac_mul, pderivFrac_neg, pderivFrac_div, pderivFrac_C, pderivFrac_C,
              pderivFrac_div, hp_zero Tᶜ hTc_sub, hp_zero T01 (fun j hj ↦ by
                have := (Finset.mem_filter.mp hj).2; rcases this with rfl | rfl <;> simp)]
            simp
          have hKK : pderivFrac u_K Kv ≠ 0 := by
            have hlog : ∀ (j0 j1 : Fin 4), j0 ≠ j1 → (j0 = 0 ∧ j1 = 1 ∨ j0 = 1 ∧ j1 = 0) →
                pderivFrac u_K (Z j0) ≠ 0 → pderivFrac u_K (Z j1) = 0 → pderivFrac u_K Kv ≠ 0 := by
              intro j0 j1 hj01 hpair hd0 hd1
              have hU_case : ∀ (U : Finset (Fin 4)), U ⊆ {j0, j1} →
                  (j0 ∈ U → pderivFrac u_K (∏ j ∈ U, Z j) = (pderivFrac u_K (Z j0) / Z j0) * (∏ j ∈ U, Z j)) ∧
                  (j0 ∉ U → pderivFrac u_K (∏ j ∈ U, Z j) = 0) := by
                intro U hU; constructor
                · intro hj0U; rw [← Finset.mul_prod_erase U _ hj0U, pderivFrac_mul]
                  have her_sub : U.erase j0 ⊆ {j1} := fun j hj ↦ by
                    have h1 := hU (Finset.mem_of_mem_erase hj); have h2 := Finset.ne_of_mem_erase hj
                    simp only [mem_insert, mem_singleton] at h1 ⊢; exact h1.resolve_left h2
                  have her_0 : pderivFrac u_K (∏ j ∈ U.erase j0, Z j) = 0 := by
                    rcases Finset.subset_singleton_iff.mp her_sub with h | h <;> rw [h]
                    · simp [pderivFrac_one]
                    · simp [hd1]
                  rw [her_0, mul_zero, add_zero]; field_simp [hZ_ne j0]
                · intro hj0n
                  have hsub : U ⊆ {j1} := fun j hj ↦ by
                    have h1 := hU hj; simp only [mem_insert, mem_singleton] at h1 ⊢
                    exact h1.resolve_left fun heq ↦ hj0n (heq ▸ hj)
                  rcases Finset.subset_singleton_iff.mp hsub with h | h <;> rw [h]
                  · simp [pderivFrac_one]
                  · simp [hd1]
              have hT01_s : T01 ⊆ {j0, j1} := fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases j <;> simp_all)
              have hTc_s : Tᶜ ⊆ {j0, j1} := fun j hj ↦ by have := hTc_sub hj; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases j <;> simp_all)
              dsimp only [Kv]
              rw [pderivFrac_mul, pderivFrac_neg, pderivFrac_div, pderivFrac_C, pderivFrac_C,
                zero_mul, mul_zero, sub_self, zero_div, neg_zero, zero_mul, zero_add, pderivFrac_div]
              have h0_mem : j0 ∈ T01 ↔ j0 ∉ Tᶜ := by
                simp only [T01, mem_filter, mem_compl, not_not]; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
              by_cases hj0 : j0 ∈ T01
              · rw [(hU_case Tᶜ hTc_s).2 (h0_mem.mp hj0), (hU_case T01 hT01_s).1 hj0, zero_mul, zero_sub]
                refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha'))
                  (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hTc_ne (mul_ne_zero (div_ne_zero hd0 (hZ_ne j0)) hT01_ne)))
                    (pow_ne_zero 2 hT01_ne))
              · rw [(hU_case Tᶜ hTc_s).1 (not_not.mp (mt h0_mem.mpr hj0)), (hU_case T01 hT01_s).2 hj0, mul_zero, sub_zero]
                refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb' ha'))
                  (div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hd0 (hZ_ne j0)) hTc_ne) hT01_ne)
                    (pow_ne_zero 2 hT01_ne))
            rcases hK01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact hlog 0 1 (by decide) (Or.inl ⟨rfl, rfl⟩) (hdZ_ne u_K 0 h0) (hdZ_zero u_K 1 h1)
            · exact hlog 1 0 (by decide) (Or.inr ⟨rfl, rfl⟩) (hdZ_ne u_K 1 h1) (hdZ_zero u_K 0 h0)
          have hQ23 : aeval Z (pderiv 2 Q_can) / aeval Z (pderiv 3 Q_can) = Z 3 / Z 2 := by
            dsimp only [Q_can]
            simp only [hQT, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero,
              map_mul, aeval_C, hpderiv_prod, h2T, h3T, Finset.mem_compl, not_true_eq_false, ↓reduceIte]
            have h2e : T.erase 2 = insert 3 T01 := by rw [hT_split, Finset.erase_insert (by simp [T01])]
            have h3e : T.erase 3 = insert 2 T01 := by ext j; simp only [T01, mem_erase, mem_insert, mem_filter]; fin_cases j <;> simp [h2T, h3T]
            rw [h2e, h3e, Finset.prod_insert (by simp [T01]), Finset.prod_insert (by simp [T01])]
            have hmul : (algebraMap K _ a * (Z 3 * ∏ j ∈ T01, Z j)) * Z 2 =
                Z 3 * (algebraMap K _ a * (Z 2 * ∏ j ∈ T01, Z j)) := by ring
            exact (div_eq_div_iff (mul_ne_zero ha' (mul_ne_zero (hZ_ne 2) hT01_ne)) (hZ_ne 2)).mpr hmul
          rw [hQ23] at hconst
          exact step4_kill_hyp_b1 hΔ hKy hy2 hKK hKv0 (hY_hyp_ne c 2) (hY_hyp_ne c 3)
            (hden_ne c 2) (hden_ne c 3) hnum2_ne hZ23 hconst
        · obtain ⟨T, a, b, ha, hb, h3T, h2nT, hQT⟩ :
              ∃ (T : Finset (Fin 4)) (a b : K), a ≠ 0 ∧ b ≠ 0 ∧ (3 : Fin 4) ∈ T ∧ (2 : Fin 4) ∉ T ∧
                mobPull4 Q (fun _ ↦ γ) = C a * (∏ j ∈ T, X j) + C b * (∏ j ∈ Tᶜ, X j) := by
            by_cases h3 : (3 : Fin 4) ∈ S
            · exact ⟨S, c1, c2, hc1, hc2, h3, fun h2 ↦ h23 ⟨fun _ ↦ h3, fun _ ↦ h2⟩, hQbin⟩
            · exact ⟨Sᶜ, c2, c1, hc2, hc1, Finset.mem_compl.mpr h3,
                fun h2c ↦ h23 ⟨fun h2 ↦ absurd h2 (Finset.mem_compl.mp h2c), fun h3' ↦ absurd h3' h3⟩,
                by rw [hQbin, compl_compl, add_comm]⟩
          obtain ⟨Kv, hKv0, hKy, hKK, hZ32, hQ23⟩ := hex_B2 T a b ha hb h3T h2nT hQT
          rw [hQ23] at hconst
          exact step4_kill_hyp_b2 hΔ hKy hy2 hKK hKv0 (hY_hyp_ne c 2) (hY_hyp_ne c 3)
            (hden_ne c 2) (hden_ne c 3) hZ32 hconst
      -- With `(q = 0 ∧ r = 0) ∨ (p = 0 ∧ s = 0)`, `P` is a complementary binomial on `Fin 8`!
      let A' := fun k ↦ C p * canA .hypNeg k + C q * canB .hypNeg k
      let B' := fun k ↦ C r * canA .hypNeg k + C s * canB .hypNeg k
      have hAB_eval : eval4Hom Q_can A' B' =
          C c1 * (∏ j ∈ S, A' j) * (∏ j ∈ Sᶜ, B' j) + C c2 * (∏ j ∈ Sᶜ, A' j) * (∏ j ∈ S, B' j) := by
        rw [eval4Hom]
        have hS_ne_Sc : S ≠ Sᶜ := fun h ↦ by have := congrArg (fun T : Finset (Fin 4) ↦ (3 : Fin 4) ∈ T) h; simp at this
        have hcoeff_bin : ∀ T : Finset (Fin 4),
            Q_can.coeff (∑ j ∈ T, Finsupp.single j 1) = if T = S then c1 else if T = Sᶜ then c2 else 0 := fun T ↦ by
          have hprod_mon : ∀ U : Finset (Fin 4), ∏ j ∈ U, (X j : MvPolynomial (Fin 4) K) =
              monomial (∑ j ∈ U, Finsupp.single j 1) (1 : K) := by
            intro U; induction U using Finset.induction_on with
            | empty => simp [monomial_zero']
            | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
          have hsum_inj : ∀ U V : Finset (Fin 4), (∑ j ∈ U, Finsupp.single j (1 : ℕ)) = ∑ j ∈ V, Finsupp.single j 1 ↔ U = V := fun U V ↦ by
            constructor
            · intro h; ext j; have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f j) h
              simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Finset.filter_eq'] at this
              by_cases hU : j ∈ U <;> by_cases hV : j ∈ V <;> simp_all
            · rintro rfl; rfl
          dsimp only [Q_can]; rw [hQbin, hprod_mon S, hprod_mon Sᶜ]
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_monomial,
            mul_ite, mul_one, mul_zero, eq_comm (a := ∑ j ∈ S, Finsupp.single j 1),
            eq_comm (a := ∑ j ∈ Sᶜ, Finsupp.single j 1), hsum_inj]
          by_cases hTS : T = S
          · subst hTS; simp [hS_ne_Sc]
          · by_cases hTSc : T = Sᶜ
            · subst hTSc; simp [hS_ne_Sc.symm]
            · simp [hTS, hTSc]
        simp_rw [hcoeff_bin]
        rw [Finset.sum_eq_add S Sᶜ hS_ne_Sc (fun T _ h12 ↦ by simp [h12.1, h12.2])
          (fun h ↦ absurd (mem_univ S) h) (fun h ↦ absurd (mem_univ Sᶜ) h)]
        simp [hS_ne_Sc, hS_ne_Sc.symm, compl_compl]
      let T8 : Finset (Fin 8) :=
        (S.image (fun j ↦ (edge2Pair j).1)) ∪ (Sᶜ.image (fun j ↦ (edge2Pair j).2))
      have h1inj : Function.Injective (fun j : Fin 4 ↦ (edge2Pair j).1) := by decide
      have h2inj : Function.Injective (fun j : Fin 4 ↦ (edge2Pair j).2) := by decide
      have hdisj12 : ∀ i j : Fin 4, (edge2Pair i).1 ≠ (edge2Pair j).2 := by decide
      have hT8_compl : T8ᶜ =
          (Sᶜ.image (fun j ↦ (edge2Pair j).1)) ∪ (S.image (fun j ↦ (edge2Pair j).2)) := by
        ext v; simp only [T8, mem_compl, mem_union, mem_image]
        have hcov : ∀ w : Fin 8, (∃ j : Fin 4, (edge2Pair j).1 = w) ∨ (∃ j : Fin 4, (edge2Pair j).2 = w) := by decide
        rcases hcov v with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · constructor
          · intro h; left; refine ⟨k, fun hkS ↦ h (Or.inl ⟨k, hkS, rfl⟩), rfl⟩
          · rintro (⟨j, hjSc, hj⟩ | ⟨j, -, hj⟩)
            · rintro (⟨i, hiS, hi⟩ | ⟨i, -, hi⟩)
              · exact hjSc (h1inj (hj.trans hi.symm) ▸ hiS)
              · exact hdisj12 k i hi.symm
            · exact (hdisj12 k j hj.symm).elim
        · constructor
          · intro h; right; refine ⟨k, by_contra fun hk ↦ h (Or.inr ⟨k, hk, rfl⟩), rfl⟩
          · rintro (⟨j, -, hj⟩ | ⟨j, hjS, hj⟩)
            · exact (hdisj12 j k hj).elim
            · rintro (⟨i, -, hi⟩ | ⟨i, hiSc, hi⟩)
              · exact hdisj12 i k hi
              · exact hiSc (h2inj (hi.trans hj.symm) ▸ hjS)
      have hprod_T8 : (∏ j ∈ S, (X (edge2Pair j).1 : MvPolynomial (Fin 8) K)) *
          (∏ j ∈ Sᶜ, X (edge2Pair j).2) = ∏ v ∈ T8, X v := by
        have hdisj : Disjoint (S.image (fun j ↦ (edge2Pair j).1)) (Sᶜ.image (fun j ↦ (edge2Pair j).2)) := by
          refine Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h2
          exact hdisj12 i j hj.symm
        rw [Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h ↦ h1inj h),
          Finset.prod_image (fun a _ b _ h ↦ h2inj h)]
      have hprod_T8c : (∏ j ∈ Sᶜ, (X (edge2Pair j).1 : MvPolynomial (Fin 8) K)) *
          (∏ j ∈ S, X (edge2Pair j).2) = ∏ v ∈ T8ᶜ, X v := by
        rw [hT8_compl]
        have hdisj : Disjoint (Sᶜ.image (fun j ↦ (edge2Pair j).1)) (S.image (fun j ↦ (edge2Pair j).2)) := by
          refine Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h2
          exact hdisj12 i j hj.symm
        rw [Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h ↦ h1inj h),
          Finset.prod_image (fun a _ b _ h ↦ h2inj h)]
      rw [hAB_eval] at hP_from_Qcan
      rcases hdiag with ⟨hq0, hr0⟩ | ⟨hp0, hs0⟩
      · have hp_ne : p ≠ 0 := fun h ↦ hΔ (by simp [h, hr0])
        have hs_ne : s ≠ 0 := fun h ↦ hΔ (by simp [h, hr0])
        have hA'_eq : ∀ j : Fin 4, A' j = C p * X (edge2Pair j).1 := fun j ↦ by simp [A', hq0, canA]
        have hB'_eq : ∀ j : Fin 4, B' j = C s * X (edge2Pair j).2 := fun j ↦ by simp [B', hr0, canB]
        let a' := (gdet γ ^ 4)⁻¹ * (c1 * p ^ S.card * s ^ Sᶜ.card)
        let b' := (gdet γ ^ 4)⁻¹ * (c2 * p ^ Sᶜ.card * s ^ S.card)
        have ha'_ne : a' ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 4 hγ))
          (mul_ne_zero (mul_ne_zero hc1 (pow_ne_zero _ hp_ne)) (pow_ne_zero _ hs_ne))
        have hb'_ne : b' ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 4 hγ))
          (mul_ne_zero (mul_ne_zero hc2 (pow_ne_zero _ hp_ne)) (pow_ne_zero _ hs_ne))
        have hP_bin : P = C a' * (∏ v ∈ T8, X v) + C b' * (∏ v ∈ T8ᶜ, X v) := by
          rw [hP_from_Qcan, ← hprod_T8, ← hprod_T8c]
          simp_rw [hA'_eq, hB'_eq, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow]
          simp only [a', b', map_mul, map_pow]; ring
        rw [hP_bin] at hGA ⊢
        exact O2Direct.irrClass_of_complementary_binomial T8 ha'_ne hb'_ne hGA
      · have hq_ne : q ≠ 0 := fun h ↦ hΔ (by simp [h, hp0])
        have hr_ne : r ≠ 0 := fun h ↦ hΔ (by simp [h, hp0])
        have hA'_eq : ∀ j : Fin 4, A' j = C q * X (edge2Pair j).2 := fun j ↦ by simp [A', hp0, canB]
        have hB'_eq : ∀ j : Fin 4, B' j = C r * X (edge2Pair j).1 := fun j ↦ by simp [B', hs0, canA]
        let a' := (gdet γ ^ 4)⁻¹ * (c2 * q ^ Sᶜ.card * r ^ S.card)
        let b' := (gdet γ ^ 4)⁻¹ * (c1 * q ^ S.card * r ^ Sᶜ.card)
        have ha'_ne : a' ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 4 hγ))
          (mul_ne_zero (mul_ne_zero hc2 (pow_ne_zero _ hq_ne)) (pow_ne_zero _ hr_ne))
        have hb'_ne : b' ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 4 hγ))
          (mul_ne_zero (mul_ne_zero hc1 (pow_ne_zero _ hq_ne)) (pow_ne_zero _ hr_ne))
        have hP_bin : P = C a' * (∏ v ∈ T8, X v) + C b' * (∏ v ∈ T8ᶜ, X v) := by
          rw [hP_from_Qcan, ← hprod_T8, ← hprod_T8c]
          simp_rw [hA'_eq, hB'_eq, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow]
          simp only [a', b', map_mul, map_pow]; ring
        rw [hP_bin] at hGA ⊢
        exact O2Direct.irrClass_of_complementary_binomial T8 ha'_ne hb'_ne hGA

/-- **Main Theorem of `O2-EDGE2-PAIR` (`irrClass_of_edge2PairRankLE2`)**: over an algebraically
closed field of characteristic `0`, every irreducible, full-support, multi-affine, generically
agreeing 3D cube rule satisfying `Edge2PairRankLE2 P` lies in `IrrClass P`.

Covers all edge quadrics (generic & exceptional), all affine rules, and all agreeing complementary
binomials, with ZERO dependence on the 27-chart jet tower. -/
theorem irrClass_of_edge2PairRankLE2 [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P)) (hedge : Edge2PairRankLE2 P) :
    IrrClass P := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨β, Q', hβ, hQ', hnorm⟩ := edge2_uniform_normal hirr hMA hvars hGA hedge
  have hirr' : Irreducible (cubePull P (fun _ ↦ β)) :=
    irreducible_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hβ)
  have hMA' : PolyMA (cubePull P (fun _ ↦ β)) := polyMA_cubePull P _
  have hvars' : (cubePull P (fun _ ↦ β)).vars = Finset.univ :=
    vars_cubePull_of_det_ne_zero hirr hMA hvars (fun _ ↦ hβ)
  have hGA' : GenericAgree (evalP (cubePull P (fun _ ↦ β))) :=
    genericAgree_cubePull_const_of_irrFull hirr hMA hvars hGA hβ
  have hIrr' : IrrClass (cubePull P (fun _ ↦ β)) := by
    rcases hnorm with ⟨c, hc, hP'⟩ | hP' | hP'
    · exact irrClass_of_edge2_can (.par c hc) hirr' hMA' hvars' hGA' hQ' hP'
    · exact irrClass_of_edge2_can .hypPos hirr' hMA' hvars' hGA' hQ' hP'
    · exact irrClass_of_edge2_can .hypNeg hirr' hMA' hvars' hGA' hQ' hP'
  exact (irrClass_iff_cubePull_const_of_irrFull hirr hMA hvars hGA hβ).mp hIrr'

end

end IntegrableSystems.CubeType.O2DirectPhase2
