module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17LL
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R2Bridge
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin562

/-!
# S1.7, case (L), `c_s ≡ 0`: tools at the rule (O2F-82, lane L52)

Jet tower `docs/conjectures/o2-jet-tower.md` §§56, 58, 64 (Lemma 56.1, Lemma 56.2, Lemma 64.1,
Theorem 64.5 (L)).

* **`pairConsAll16_at`**: in the S1.6/S1.7 setting the first pair `(R_a, R_{a′})` has all six
  cleared top equalities (`PairConsAll`), from `pairTower_of_frame_all` (lane L32).
* `hqLo`, **`eval_hqLo`**: the value of the lower 2-jet at a fixed vector `y`, cleared by `eD(a)`,
  is a polynomial in `a`. An identity among these polynomials that holds at the generic point holds
  everywhere, in particular at the upper point `a′`; this is the step "the `c_v` are rational in `a`
  and regular wherever `λ_a ≠ 0`" of Lemma 56.1.
* **`linRule_of_bRule_E4`** (Lemma 56.1 in `E₄`, by four evaluations): a `bRule` with
  `λ₁ = λ₂ = 0` whose values at `e₄ + e₆`, `e₅ + e₆` vanish and whose values at `e_v + e₄`,
  `e_v + e₅` (`v = 1, 2`) are proportional to `(λ₄, λ₅)` is `λ·(X₇ − ε₀X₀ − c₁X₁ − c₂X₂ − c₃X₃)` with
  `c₁ + c₂ + c₃ = ε₁`, `ε₂ = 0`.
* `dLinP`, **`upperAV2_ne_of`** (Lemma 64.1): the first-order slope `D_m` of upper cube `m` of two
  linear rules, as a polynomial in the ten deviations; `D_m ≢ 0` makes the cube regular.
* **`nine_E4`** (Lemma 56.2 with `c′₄ = c′₅ = c′₆ = 0`, the proof of Theorem 64.5 (L)): in `E₄`
  with level-one vectors `c`, `c′`, if `λ′₆c₁ ≠ 0`, or `λ′₄c₃ ≠ 0`, or `λ′₆c₂ ≠ 0` and `c′₁ = 0`, or
  `λ′₄c₂ ≠ 0` and `c′₃ = 0`, then `ε′₀ = 0` and `c′ = 0`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open O2Thm5Segre O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

/-! ## The first pair for every pair of upper faces -/

/-- Leading pair of two vanishing towers, every pair `(i, j)` (copy of the private lemma of
`CubeTypeO2ConjS1S18R2Second`). -/
private theorem q1_leading_all {Plo Pup : MvPolynomial (Fin 8) K} {m n : ℕ} (hm1 : 1 ≤ m)
    (hn1 : 1 ≤ n) (hm : ∀ k < m, homogeneousComponent k Plo = 0)
    (hn : ∀ k < n, homogeneousComponent k Pup = 0) (hT : PairTowerAll Plo Pup) (i j : Fin 4) :
    crossPolyV2 (tab (homogeneousComponent m Plo)) (tab (homogeneousComponent n Pup)) i j = 0 := by
  obtain ⟨ql, hql, hql0⟩ := vTab_factorR2 Plo hm1 hm
  obtain ⟨qu, hqu, hqu0⟩ := vTab_factorR2 Pup hn1 hn
  have h := hT i j
  have e1 : vTab Plo 0 = fun S ↦ Polynomial.X ^ (m - 1) * ql S := funext hql
  have e2 : vTab Pup 0 = fun S ↦ Polynomial.X ^ (n - 1) * qu S := funext hqu
  rw [e1, e2, crossPolyV2_smul] at h
  have hne : (MvPolynomial.C (((Polynomial.X : Polynomial K) ^ (m - 1)) ^ 6 *
      ((Polynomial.X : Polynomial K) ^ (n - 1)) ^ 2) : MvPolynomial (Fin 11) (Polynomial K)) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
      (pow_ne_zero _ (pow_ne_zero _ Polynomial.X_ne_zero))
  have h0 := (mul_eq_zero.mp h).resolve_left hne
  have h1 := congrArg (MvPolynomial.map (Polynomial.evalRingHom (0 : K))) h0
  rw [O2PairTable.map_crossPolyV2, map_zero] at h1
  convert h1 using 2
  · funext S; exact (hql0 S).symm
  · funext S; exact (hqu0 S).symm

variable {R : MvPolynomial (Fin 8) K}

theorem loPt_upA (E : ExitData R) (a : Fin 3 → K) (t : K) :
    loPt (E.upA a 0) (E.upA a 1) (E.upA a 2) t = loPt (a 1) (a 2) (E.exitAt a) t := by
  simp [ExitData.upA]

/-- The lower 2-jet at the upper point is the upper 2-jet. -/
theorem lowJet_upA (E : ExitData R) (a : Fin 3 → K) : lowJet R E (E.upA a) = upJet R E a := by
  rw [lowJet, upJet, loPt_upA]

/-- **The first pair, all pairs of upper faces**, at a point with finite lower and upper exit. -/
theorem pairConsAll16_at [CharZero K] (hR : PolyMA R) (hG : GenericAgree (evalP R))
    (hα : TypeAlpha R) (E : ExitData R) (a : Fin 3 → K) (h1 : eval a E.eD ≠ 0)
    (h2 : eval (E.upA a) E.eD ≠ 0) : PairConsAll (lowJet R E a) (upJet R E a) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hlow := (hess_eq_bRule hR hα E a h1).1
  have hupp := (hess_eq_bRule hR hα E (E.upA a) h2).1
  rw [loPt_upA] at hupp
  set e := E.exitAt a
  set e' := E.exitAt (E.upA a)
  have hlo : eval (fun v ↦ (![a 0, a 1, a 2, e, e'] : Fin 5 → K) (lvLo v)) R = 0 := by
    rw [← loPt_eq]; exact eval_R_exit hα a e
  have hup : eval (fun v ↦ (![a 0, a 1, a 2, e, e'] : Fin 5 → K) (lvUp v)) R = 0 := by
    rw [← loPt_eq_up, ← loPt_upA E a e']; exact eval_R_exit hα (E.upA a) e'
  have hT := pairTower_of_frame_all hR hG (![a 0, a 1, a 2, e, e'] : Fin 5 → K) hlo hup
  rw [← loPt_eq, ← loPt_eq_up] at hT
  intro i j
  exact q1_leading_all (by norm_num) (by norm_num) hlow hupp hT i j

/-! ## The lower 2-jet as a polynomial in the level point -/

/-- Numerators of the lower level point `(a₀, a₁³, a₂³, e(a))`. -/
def ExitData.nLo (E : ExitData R) : Fin 8 → R3 := ![X 0, X 1, X 1, X 1, X 2, X 2, X 2, -E.eN]

/-- Denominators of the lower level point. -/
def ExitData.dLo (E : ExitData R) : Fin 8 → R3 := ![1, 1, 1, 1, 1, 1, 1, E.eD]

/-- `eD(a)·R_a(y)` as a polynomial in `a`. -/
def hqLo (R : MvPolynomial (Fin 8) K) (E : ExitData R) (y : Fin 8 → K) : R3 :=
  (hyND R E.nLo E.dLo y).coeff 2

theorem eval_hqLo (E : ExitData R) (y : Fin 8 → K) {b : Fin 3 → K} (hb : eval b E.eD ≠ 0) :
    eval b (hqLo R E y) = eval b E.eD * eval y (lowJet R E b) := by
  have hd : ∀ v, eval b (E.dLo v) ≠ 0 := fun v ↦ by
    fin_cases v <;> simp [ExitData.dLo, hb]
  rw [hqLo, eval_hyND_coeff R E.nLo E.dLo b y 2 hd, lowJet]
  have hp : (fun v ↦ eval b (E.nLo v) / eval b (E.dLo v)) =
      loPt (b 0) (b 1) (b 2) (E.exitAt b) := by
    funext v
    fin_cases v <;> simp [ExitData.nLo, ExitData.dLo, loPt, ExitData.exitAt, neg_div]
  rw [hp]
  congr 1
  simp [Fin.prod_univ_eight, ExitData.dLo]

/-- An identity among the `hqLo` that holds at the generic point holds at every point. -/
theorem eval_upA_of_generic [Infinite K] {F : R3} (h : Generic3 (fun b ↦ eval b F = 0))
    (E : ExitData R) (a : Fin 3 → K) : eval (E.upA a) F = 0 := by
  obtain ⟨g, hg, hF⟩ := h
  rw [eq_zero_of_generic hg hF, map_zero]

/-! ## Lemma 56.1 in `E₄`, by evaluations -/

/-- The vector `e_u + e_v`. -/
def ptq (u v : Fin 8) : Fin 8 → K := Pi.single u 1 + Pi.single v 1

theorem eval_ptq_bRule (l : Fin 4 → K) (ε : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) :
    eval (ptq 4 6) (bRule l ε κ) = ε 2 * l 3 ∧ eval (ptq 5 6) (bRule l ε κ) = ε 2 * l 2 ∧
    eval (ptq 1 4) (bRule l ε κ) = κ 0 0 ∧ eval (ptq 1 5) (bRule l ε κ) = κ 0 1 ∧
    eval (ptq 2 4) (bRule l ε κ) = κ 1 0 ∧ eval (ptq 2 5) (bRule l ε κ) = κ 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ptq, bRule]

private theorem q1_prop {x y l2 l3 : K} (hl : l2 ≠ 0 ∨ l3 ≠ 0) (h : x * l3 = y * l2) :
    ∃ c : K, x = -(c * l2) ∧ y = -(c * l3) := by
  by_cases h2 : l2 = 0
  · have h3 : l3 ≠ 0 := hl.resolve_left (not_not.mpr h2)
    refine ⟨-y / l3, ?_, ?_⟩
    · rw [h2, mul_zero] at h
      rw [h2]; simp only [mul_zero, neg_zero]
      exact (mul_eq_zero.mp h).resolve_right h3
    · field_simp
  · refine ⟨-x / l2, ?_, ?_⟩
    · field_simp
    · field_simp; linear_combination -h

/-- **Lemma 56.1 in `E₄`** (`λ₁ = λ₂ = 0`): four evaluations decide whether the rule is linear with a
level-one vector. -/
theorem linRule_of_bRule_E4 {l : Fin 4 → K} (hl0 : l 0 = 0) (hl1 : l 1 = 0)
    (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) {ε : Fin 3 → K} {κ : Fin 2 → Fin 2 → K}
    (h46 : eval (ptq 4 6) (bRule l ε κ) = 0) (h56 : eval (ptq 5 6) (bRule l ε κ) = 0)
    (h1 : eval (ptq 1 4) (bRule l ε κ) * l 3 = eval (ptq 1 5) (bRule l ε κ) * l 2)
    (h2 : eval (ptq 2 4) (bRule l ε κ) * l 3 = eval (ptq 2 5) (bRule l ε κ) * l 2) :
    ε 2 = 0 ∧ ∃ c : Fin 6 → K, c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 ∧ c 0 + c 1 + c 2 = ε 1 ∧
      bRule l ε κ = linRule l (ε 0) c := by
  obtain ⟨e46, e56, e14, e15, e24, e25⟩ := eval_ptq_bRule l ε κ
  rw [e46] at h46; rw [e56] at h56
  rw [e14, e15] at h1; rw [e24, e25] at h2
  have hε : ε 2 = 0 := by
    rcases hl with h | h
    · exact (mul_eq_zero.mp h56).resolve_right h
    · exact (mul_eq_zero.mp h46).resolve_right h
  obtain ⟨c1, k00, k01⟩ := q1_prop hl h1
  obtain ⟨c2, k10, k11⟩ := q1_prop hl h2
  refine ⟨hε, ![c1, c2, ε 1 - c1 - c2, 0, 0, 0], rfl, rfl, rfl, by simp, ?_⟩
  simp only [bRule, linRule, linL56, lamLin, hl0, hl1, hε, k00, k01, k10, k11]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_mul,
    map_sub, map_add, map_zero]
  ring

/-- The four evaluations of a linear rule with a level-one vector. -/
theorem eval_ptq_linRule {l : Fin 4 → K} (hl0 : l 0 = 0) (hl1 : l 1 = 0) (e0 : K)
    {c : Fin 6 → K} (hc3 : c 3 = 0) (hc4 : c 4 = 0) (hc5 : c 5 = 0) :
    eval (ptq 4 6) (linRule l e0 c) = 0 ∧ eval (ptq 5 6) (linRule l e0 c) = 0 ∧
    eval (ptq 1 4) (linRule l e0 c) = -(l 2 * c 0) ∧ eval (ptq 1 5) (linRule l e0 c) = -(l 3 * c 0) ∧
    eval (ptq 2 4) (linRule l e0 c) = -(l 2 * c 1) ∧ eval (ptq 2 5) (linRule l e0 c) = -(l 3 * c 1) ∧
    eval (ptq 3 4) (linRule l e0 c) = -(l 2 * c 2) ∧ eval (ptq 3 5) (linRule l e0 c) = -(l 3 * c 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ptq, linRule, linL56, lamLin, hl0, hl1, hc3, hc4, hc5]

/-- The evaluations of `λ·(X₇ − e₀X₀ − Σ c_vX_v)` (the form of `LowLin1`). -/
theorem eval_ptq_low1 {l : Fin 4 → K} (hl0 : l 0 = 0) (hl1 : l 1 = 0) (e0 : K)
    {c : Fin 8 → K} (hc4 : c 4 = 0) (hc5 : c 5 = 0) (hc6 : c 6 = 0) :
    eval (ptq 4 6) (lamLin l * (X 7 - C e0 * X 0 - ∑ v, C (c v) * X v)) = 0 ∧
    eval (ptq 5 6) (lamLin l * (X 7 - C e0 * X 0 - ∑ v, C (c v) * X v)) = 0 ∧
    eval (ptq 1 4) (lamLin l * (X 7 - C e0 * X 0 - ∑ v, C (c v) * X v)) * l 3 =
      eval (ptq 1 5) (lamLin l * (X 7 - C e0 * X 0 - ∑ v, C (c v) * X v)) * l 2 ∧
    eval (ptq 2 4) (lamLin l * (X 7 - C e0 * X 0 - ∑ v, C (c v) * X v)) * l 3 =
      eval (ptq 2 5) (lamLin l * (X 7 - C e0 * X 0 - ∑ v, C (c v) * X v)) * l 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [ptq, lamLin, hl0, hl1, hc4, hc5, hc6, Fin.sum_univ_eight] <;> ring

/-! ## Lemma 64.1: regular upper cubes of two linear rules -/

/-- The first-order slope `D_m = λ′(v^m)` of upper cube `m` of two linear rules (lower tops
`e₀x + c·ξ`), as a polynomial in the ten deviations. -/
def dLinP (l' : Fin 4 → K) (e0 : K) (c : Fin 6 → K) (m : Fin 4) : MvPolynomial (Fin 11) K :=
  t48linV (C ∘ l') (t48upv X (fun ℓ ↦ linVal (C e0) (C ∘ c) (lowerVecVal X 0 ℓ)) m)

theorem eval_dLinP (l' : Fin 4 → K) (e0 : K) (c : Fin 6 → K) (m : Fin 4) (z : Fin 11 → K) :
    eval z (dLinP l' e0 c m) =
      t48linV l' (t48upv z (fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ)) m) := by
  have e1 : (⇑(MvPolynomial.eval z) ∘ (X : Fin 11 → MvPolynomial (Fin 11) K)) = z :=
    funext fun k ↦ by simp
  have e3 : ∀ {n : ℕ} (d : Fin n → K),
      (⇑(MvPolynomial.eval z) ∘ (C ∘ d : Fin n → MvPolynomial (Fin 11) K)) = d :=
    fun d ↦ funext fun k ↦ eval_C _
  have e2 : (⇑(MvPolynomial.eval z) ∘ fun ℓ ↦ linVal (C e0) (C ∘ c)
      (lowerVecVal (X : Fin 11 → MvPolynomial (Fin 11) K) 0 ℓ)) =
      fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ) := by
    funext ℓ
    rw [comp_apply, map_linVal, map_lowerVecVal0, e1, e3, eval_C]
  rw [dLinP, t48map_linV, map_t48upv, e1, e2, e3]

/-- The upper slope of two linear rules at a point with nonzero lower slopes. -/
theorem eval_upperAV2_lin {l l' : Fin 4 → K} {e0 e0' : K} {c c' : Fin 6 → K}
    (hc : ∀ k, c k * lam6 l k = 0) (hc' : ∀ k, c' k * lam6 l' k = 0) (z : Fin 11 → K)
    (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0) (m : Fin 4) :
    eval z (upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) m) =
      dProd (evalP (linRule l e0 c)) z m *
        t48linV l' (t48upv z (fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ)) m) := by
  have hQl := multiAffine_linRule (e0 := e0) hc
  have hQu := multiAffine_linRule (e0 := e0') hc'
  have hlow : ∀ i k, lowA (evalP (linRule l e0 c)) z (upLow i k) ≠ 0 := fun i k ↦ by
    rw [lowA_linRule]; exact hlin _
  have h := t48eval_upperAV2 (evalP (linRule l e0 c)) (evalP (linRule l' e0' c')) z m
  rw [upperAG2_eq hQl hQu z m (hlow m), upVec_linRule z hlin, upVec_linRule z hlin] at h
  rw [show tab (linRule l e0 c) = fun S ↦ evalP (linRule l e0 c) (boolVec S) from rfl,
    show tab (linRule l' e0' c') = fun S ↦ evalP (linRule l' e0' c') (boolVec S) from rfl, h]
  simp only [evalP_linRule, t48linV_update7', linVal_update7, update_self]
  ring

/-- **A cube with `D_m ≢ 0` is regular.** -/
theorem upperAV2_ne_of [Infinite K] {l l' : Fin 4 → K} {e0 e0' : K} {c c' : Fin 6 → K}
    (hl : l ≠ 0) (hc : ∀ k, c k * lam6 l k = 0) (hc' : ∀ k, c' k * lam6 l' k = 0) {m : Fin 4}
    (hD : dLinP l' e0 c m ≠ 0) :
    upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) m ≠ 0 := by
  intro h0
  apply hD
  set g := lowSlopeP l 0 * lowSlopeP l 1 * lowSlopeP l 2 * lowSlopeP l 3
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (lowSlopeP_ne_zero hl 0) (lowSlopeP_ne_zero hl 1)) (lowSlopeP_ne_zero hl 2))
    (lowSlopeP_ne_zero hl 3)
  refine eq_zero_of_generic hg fun z hz ↦ ?_
  simp only [g, map_mul] at hz
  have hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0 := by
    intro ℓ
    rw [← eval_lowSlopeP]
    fin_cases ℓ
    · exact fun h ↦ hz (by simp only [Fin.zero_eta] at h; rw [h]; ring)
    · exact fun h ↦ hz (by simp only [Fin.mk_one] at h; rw [h]; ring)
    · exact fun h ↦ hz (by rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl] at h; rw [h]; ring)
    · exact fun h ↦ hz (by rw [show ((⟨3, by norm_num⟩ : Fin 4)) = 3 from rfl] at h; rw [h]; ring)
  have h := eval_upperAV2_lin (e0 := e0) (e0' := e0') hc hc' z hlin m
  rw [h0, map_zero] at h
  have hd : dProd (evalP (linRule l e0 c)) z m ≠ 0 := by
    have hlow : ∀ k, lowA (evalP (linRule l e0 c)) z (upLow m k) ≠ 0 := fun k ↦ by
      rw [lowA_linRule]; exact hlin _
    have := hlow 0; have := hlow 1; have := hlow 2
    simp only [dProd]; positivity
  rw [eval_dLinP]
  exact (mul_eq_zero.mp h.symm).resolve_left hd

private theorem q1_ev {l' : Fin 4 → K} {e0 : K} {c : Fin 6 → K} {m : Fin 4}
    (h : dLinP l' e0 c m = 0) (k : Fin 11) :
    t48linV l' (t48upv (Pi.single k 1) (fun ℓ ↦ linVal e0 c (lowerVecVal (Pi.single k 1) 0 ℓ)) m)
      = 0 := by
  rw [← eval_dLinP, h, map_zero]

theorem lam6_E4 {l : Fin 4 → K} (hl0 : l 0 = 0) (hl1 : l 1 = 0) {c : Fin 6 → K} (hc3 : c 3 = 0)
    (hc4 : c 4 = 0) (hc5 : c 5 = 0) : ∀ k, c k * lam6 l k = 0 := by
  intro k
  fin_cases k <;> simp [lam6, hl0, hl1, hc3, hc4, hc5]

/-- **The nine equations in `E₄`** (Lemma 56.2 with `c′₄ = c′₅ = c′₆ = 0`, Lemma 64.1; the proof of
Theorem 64.5 (L), `c_s ≡ 0`). Indices: `c k = c_{k+1}`, `l′ 2 = λ′₄`, `l′ 3 = λ′₅`,
`−(l′ 2 + l′ 3) = λ′₆`. -/
theorem nine_E4 [Infinite K] {l l' : Fin 4 → K} {e0 e0' : K} {c c' : Fin 6 → K}
    (hl0 : l 0 = 0) (hl1 : l 1 = 0) (hl : l ≠ 0) (hl'0 : l' 0 = 0) (hl'1 : l' 1 = 0)
    (hc3 : c 3 = 0) (hc4 : c 4 = 0) (hc5 : c 5 = 0)
    (hc'3 : c' 3 = 0) (hc'4 : c' 4 = 0) (hc'5 : c' 5 = 0)
    (hX : PairConsAll (linRule l e0 c) (linRule l' e0' c'))
    (hcase : (l' 2 + l' 3) * c 0 ≠ 0 ∨ l' 2 * c 2 ≠ 0 ∨ ((l' 2 + l' 3) * c 1 ≠ 0 ∧ c' 0 = 0) ∨
      (l' 2 * c 1 ≠ 0 ∧ c' 2 = 0)) :
    e0' = 0 ∧ c' = 0 := by
  have hc := lam6_E4 hl0 hl1 hc3 hc4 hc5
  have hc' := lam6_E4 hl'0 hl'1 hc'3 hc'4 hc'5
  have reg : ∀ m, dLinP l' e0 c m ≠ 0 →
      upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) m ≠ 0 :=
    fun m hm ↦ upperAV2_ne_of hl hc hc' hm
  obtain ⟨n01, n12, n23⟩ := lemma56_2 l l' e0 e0' c c' hl hc hc' hX
  have fin : ∀ x : Fin 6 → K, x 0 = 0 → x 1 = 0 → x 2 = 0 → x 3 = 0 → x 4 = 0 → x 5 = 0 →
      x = 0 := fun x h0 h1 h2 h3 h4 h5 ↦ by
    funext k; fin_cases k <;> assumption
  rcases hcase with hA | hB | ⟨hC, hc'0⟩ | ⟨hD, hc'2⟩
  · have r : ∀ m : Fin 4, m ≠ 0 → dLinP l' e0 c m ≠ 0 := by
      intro m hm h
      have e := q1_ev h 1
      fin_cases m
      · exact hm rfl
      all_goals
        simp [t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow, Pi.single_apply, hl'0, hl'1,
          -mul_eq_zero] at e
        exact hA (by linear_combination e)
    obtain ⟨a1, a2, a3⟩ := n12 (reg 1 (r 1 (by decide))) (reg 2 (r 2 (by decide)))
    obtain ⟨b1, b2, b3⟩ := n23 (reg 2 (r 2 (by decide))) (reg 3 (r 3 (by decide)))
    simp only [hc'3, hc'4, hc'5, zero_mul, add_zero] at a1 a2 a3 b1 b2 b3
    exact ⟨a1, fin c' a2 b3 a3 hc'3 hc'4 hc'5⟩
  · have r : ∀ m : Fin 4, m ≠ 3 → dLinP l' e0 c m ≠ 0 := by
      intro m hm h
      have e := q1_ev h 4
      fin_cases m
      rotate_right
      · exact hm rfl
      all_goals
        simp [t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow, Pi.single_apply, hl'0, hl'1,
          -mul_eq_zero] at e
        exact hB (by linear_combination e)
    obtain ⟨a1, a2, a3⟩ := n01 (reg 0 (r 0 (by decide))) (reg 1 (r 1 (by decide)))
    obtain ⟨b1, b2, b3⟩ := n12 (reg 1 (r 1 (by decide))) (reg 2 (r 2 (by decide)))
    simp only [hc'3, hc'4, hc'5, zero_mul, add_zero] at a1 a2 a3 b1 b2 b3
    exact ⟨a1, fin c' b2 a2 a3 hc'3 hc'4 hc'5⟩
  · have r0 : dLinP l' e0 c 0 ≠ 0 := by
      intro h
      have e := q1_ev h 2
      simp [t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow, Pi.single_apply, hl'0, hl'1,
        -mul_eq_zero] at e
      exact hC (by linear_combination e)
    have r1 : dLinP l' e0 c 1 ≠ 0 := by
      intro h
      have e1 := q1_ev h 1
      have e2 := q1_ev h 2
      simp [t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow, Pi.single_apply, hl'0, hl'1,
        -mul_eq_zero] at e1 e2
      exact hC (by linear_combination e1 + e2)
    obtain ⟨a1, a2, a3⟩ := n01 (reg 0 r0) (reg 1 r1)
    simp only [hc'3, hc'4, hc'5, zero_mul, add_zero] at a1 a2 a3
    exact ⟨a1, fin c' hc'0 a2 a3 hc'3 hc'4 hc'5⟩
  · have r3 : dLinP l' e0 c 3 ≠ 0 := by
      intro h
      have e := q1_ev h 3
      simp [t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow, Pi.single_apply, hl'0, hl'1,
        -mul_eq_zero] at e
      exact hD (by linear_combination e)
    have r2 : dLinP l' e0 c 2 ≠ 0 := by
      intro h
      have e3 := q1_ev h 3
      have e4 := q1_ev h 4
      simp [t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow, Pi.single_apply, hl'0, hl'1,
        -mul_eq_zero] at e3 e4
      exact hD (by linear_combination e4 - e3)
    obtain ⟨a1, a2, a3⟩ := n23 (reg 2 r2) (reg 3 r3)
    simp only [hc'3, hc'4, hc'5, zero_mul, add_zero] at a1 a2 a3
    exact ⟨a1, fin c' a2 a3 hc'2 hc'3 hc'4 hc'5⟩

end

end IntegrableSystems.CubeType.O2ConjS1
