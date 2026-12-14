module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Q4

/-!
# S1.7, case (L), `c_s ≢ 0`: `Prop64_4R` from the `κ`-branch (O2F-82, lane L52)

Jet tower `docs/conjectures/o2-jet-tower.md` §58 ("(L) regular with `c_s ≢ 0`"), §64 (Theorem 64.5 (L),
Proposition 64.4).

The named step `Prop64_4R` (`CubeTypeO2ConjS1S17LL`): in `E₄` with a linear lower rule whose vector is
not of level one, the hypotheses of Theorem 63.1 hold for a slot `s`. The paper's argument has an
algebraic part (Lemma 56.1, Lemma 56.2, Lemma 56.5) and an analytic part (Proposition 64.4, `κ ≡ 0`).
The algebraic part is proved here:

1. Lemma 56.1 with multiaffinity (`lowLin_c`): `c_vλ_v = 0` for `v ∈ {4, 5, 6}`. If `λ₄λ₅λ₆ ≢ 0`,
   then `c₄ = c₅ = c₆ = 0` and the rule is `LowLin1`; so some `λ_s ≡ 0` (`exists_lamS`): the class
   `B_s`.
2. On `B_s` the rule is `λ_a·(X₇ − ε₀X₀ − c₁X₁ − c₂X₂ − c₃X₃ − ε₂X_s)` at every point with `λ_a ≠ 0`
   (`linB_at`, by the polynomial identities `lin1Polys`, which hold at the generic point), in
   particular at the upper point. `ε₂ ≢ 0`, i.e. `∂₂e ≢ 0`, since otherwise the rule is `LowLin1`.
3. The nine equations (`nine_B4`, `nine_B5`, `nine_B6`; all four upper cubes are regular) give
   `ε′₀ = 0`, `c′₁ = c′₂ = c′₃ = 0` (so `∂₀e = ∂₁e = 0` at `a′` and Lemma 56.5: `e = φ(a₂)`), and
   `c′_s c_p = 0` with `c′_s = φ′(e(a)) ≢ 0`: `c_p ≡ 0`. With `ε₀ = ε₁ = 0`:
   `R_a = λ_a·(X₇ − φ′X_s − κ_a(X_p − X_q))`, `(s; p, q) = (4; 1, 2), (5; 1, 3), (6; 2, 3)`, and the
   upper rule is `λ_{a′}·(X₇ − φ′(a′₂)X_s)` (`κ = 0` on the upper points).

The analytic part is the named Prop `Prop64_4K` (Proposition 64.4: then `κ ≡ 0`).
**`prop64_4R_of`** (characteristic zero): `Prop64_4K → Prop64_4R`.

Not claimed: `Prop64_4K`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K
local notation "Fr" => FractionRing (MvPolynomial (Fin 3) K)

variable {R : MvPolynomial (Fin 8) K}

/-- The slot `s = 4, 5, 6`, and the pair `(p, q)` of Proposition 64.4. -/
def sOf : Fin 3 → Fin 8 := ![4, 5, 6]
def pOf : Fin 3 → Fin 8 := ![1, 1, 2]
def qOf : Fin 3 → Fin 8 := ![2, 3, 3]

/-- **Proposition 64.4, the `κ`-branch** (analytic part): in `B_s` with `e = φ(a₂)`, `φ` not constant,
`R_a = λ_a·(X₇ − φ′(a₂)X_s − κ_a(X_p − X_q))` at the generic point and `κ = 0` on the upper points,
`κ ≡ 0`. -/
def Prop64_4K : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  E.E4 → ∀ j : Fin 3, E.lam (sOf j) = 0 →
  pderiv 0 E.eN = 0 → pderiv 0 E.eD = 0 → pderiv 1 E.eN = 0 → pderiv 1 E.eD = 0 →
  pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD ≠ 0 →
  Generic3 (fun a ↦ ∃ κ : K, lowJet R E a = lamLin (E.lamAt a) *
    (X 7 - C (E.exitGrad a 2) * X (sOf j) - C κ * (X (pOf j) - X (qOf j)))) →
  Generic3 (fun a ↦ upJet R E a = lamLin (E.lamAt (E.upA a)) *
    (X 7 - C (E.exitGrad (E.upA a) 2) * X (sOf j))) →
  Generic3 (fun a ↦ lowJet R E a = (X 7 - C (E.exitGrad a 2) * X (sOf j)) * lamLin (E.lamAt a))

variable [CharZero K]

/-! ## Lemma 56.1 with multiaffinity -/

theorem lowLin_c (hS : S16Setting R E) (hE4 : E.E4) {b : Fin 3 → K} (hb : eval b E.eD ≠ 0)
    (hl : E.lamAt b 2 ≠ 0 ∨ E.lamAt b 3 ≠ 0) {ℓ : MvPolynomial (Fin 8) K}
    (hj : lowJet R E b = lamLin (E.lamAt b) * ℓ) :
    ∃ c : Fin 8 → K, c 0 = 0 ∧ c 7 = 0 ∧
      lowJet R E b = lamLin (E.lamAt b) * (X 7 - C (E.exitGrad b 0) * X 0 - ∑ v, C (c v) * X v) ∧
      c 4 * E.lamAt b 2 = 0 ∧ c 5 * E.lamAt b 3 = 0 ∧ c 6 * (E.lamAt b 2 + E.lamAt b 3) = 0 := by
  obtain ⟨-, κ, hκ⟩ := hess_eq_bRule hS.ma hS.ord.1 E b hb
  have hκ' : lowJet R E b = bRule (E.lamAt b) (E.exitGrad b) κ := hκ
  obtain ⟨hl0, hl1⟩ := lamAt_E4 hE4 b
  have hl' : E.lamAt b ≠ 0 := by
    intro h0; rcases hl with h | h <;> exact h (by rw [h0]; rfl)
  obtain ⟨c, hc0, hc7, -, -, hb'⟩ := lemma56_1 (E.lamAt b) (E.exitGrad b) κ hl'
    ⟨ℓ, by rw [← hκ', hj]⟩
  have ev : ∀ v : Fin 8, eval (Pi.single v 1) (bRule (E.lamAt b) (E.exitGrad b) κ) =
      eval (Pi.single v 1) (lamLin (E.lamAt b) *
        (X 7 - C (E.exitGrad b 0) * X 0 - ∑ v, C (c v) * X v)) := fun v ↦ by rw [hb']
  have e4 := ev 4; have e5 := ev 5; have e6 := ev 6
  simp [bRule, lamLin, Fin.sum_univ_eight, hl0, hl1, hc0, hc7, -mul_eq_zero] at e4 e5 e6
  refine ⟨c, hc0, hc7, hκ'.trans hb', ?_, ?_, ?_⟩
  · linear_combination e4
  · linear_combination e5
  · first | linear_combination e6 | linear_combination -e6

/-- **Some `λ_s` vanishes identically** if the lower rule is linear but not `LowLin1`. -/
theorem exists_lamS (hS : S16Setting R E) (hE4 : E.E4) (hL : LowLin R E) (hL1 : ¬ LowLin1 R E) :
    E.lam 4 = 0 ∨ E.lam 5 = 0 ∨ E.lam 6 = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  by_contra h
  push Not at h
  obtain ⟨h4, h5, h6⟩ := h
  obtain ⟨a0, ha0⟩ := exists_eval_ne_zero' hS.eD
  have hl6 := lam_six E hS.ord.1 a0 ha0
  apply hL1
  refine generic3_imp (fun a ⟨⟨ℓ, _, hj⟩, ha⟩ ↦ ?_)
    (generic3_and hL (generic3_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hS.eD h4) h5) h6)))
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at ha
  obtain ⟨⟨⟨hb, a4⟩, a5⟩, a6⟩ := ha
  have l2 : E.lamAt a 2 ≠ 0 := by rw [lamAt_two]; exact mul_ne_zero hb a4
  have l3 : E.lamAt a 3 ≠ 0 := by rw [lamAt_three]; exact mul_ne_zero hb a5
  have l23 : E.lamAt a 2 + E.lamAt a 3 ≠ 0 := by
    rw [lamAt_two, lamAt_three]
    intro h0
    apply mul_ne_zero hb a6
    rw [hl6, map_sub, map_neg]
    linear_combination -h0
  obtain ⟨c, -, -, hlow, c4, c5, c6⟩ := lowLin_c hS hE4 hb (Or.inl l2) hj
  exact ⟨E.exitGrad a 0, c, (mul_eq_zero.mp c4).resolve_right l2,
    (mul_eq_zero.mp c5).resolve_right l3, (mul_eq_zero.mp c6).resolve_right l23, hlow⟩

/-! ## The rule at every point of `B_s` -/

/-- `λ_s ≡ 0` at every point. -/
theorem lamS_at {E : ExitData R} (hS : S16Setting R E) {j : Fin 3} (hj : E.lam (sOf j) = 0)
    (b : Fin 3 → K) : LamS (E.lamAt b) j := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨a0, ha0⟩ := exists_eval_ne_zero' hS.eD
  have hl6 := lam_six E hS.ord.1 a0 ha0
  fin_cases j
  · left; refine ⟨rfl, ?_⟩
    have h : E.lam 4 = 0 := hj
    rw [lamAt_two, h, map_zero, mul_zero]
  · right; left; refine ⟨rfl, ?_⟩
    have h : E.lam 5 = 0 := hj
    rw [lamAt_three, h, map_zero, mul_zero]
  · right; right; refine ⟨rfl, ?_⟩
    have h : E.lam 6 = 0 := hj
    rw [h] at hl6
    have h5 : E.lam 5 = -E.lam 4 := by linear_combination hl6
    rw [lamAt_two, lamAt_three, h5, map_neg]; ring

/-- The two identities `lin1Polys 2`, `lin1Polys 3` hold for a linear lower rule in `E₄`. -/
theorem lin1Polys_23 (hS : S16Setting R E) (hE4 : E.E4) (hL : LowLin R E) :
    lin1Polys R E 2 = 0 ∧ lin1Polys R E 3 = 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have key : ∀ i : Fin 4, i = 2 ∨ i = 3 → lin1Polys R E i = 0 := by
    intro i hi
    obtain ⟨g, hg, hgen⟩ := generic3_and hL (generic_lamLo hS)
    refine eq_zero_of_generic hg fun a ha ↦ ?_
    obtain ⟨⟨ℓ, -, hj⟩, hb, hl⟩ := hgen a ha
    obtain ⟨c, hc0, hc7, hlow, c4, c5, -⟩ := lowLin_c hS hE4 hb hl hj
    obtain ⟨hl0, hl1⟩ := lamAt_E4 hE4 a
    have ev : ∀ y : Fin 8 → K, eval y (lowJet R E a) = eval y (lamLin (E.lamAt a) *
        (X 7 - C (E.exitGrad a 0) * X 0 - ∑ v, C (c v) * X v)) := fun y ↦ by rw [hlow]
    have q14 := ev (ptq 1 4); have q15 := ev (ptq 1 5)
    have q24 := ev (ptq 2 4); have q25 := ev (ptq 2 5)
    simp [ptq, lamLin, Fin.sum_univ_eight, hl0, hl1, hc0, hc7] at q14 q15 q24 q25
    rcases hi with rfl | rfl
    · simp only [lin1Polys, Matrix.cons_val, map_sub, map_mul, eval_hqLo E _ hb, ← lamAt_two,
        ← lamAt_three, ptq]
      rw [q14, q15]
      linear_combination (-(eval a E.eD) * E.lamAt a 3) * c4 + (eval a E.eD * E.lamAt a 2) * c5
    · simp only [lin1Polys, Matrix.cons_val, map_sub, map_mul, eval_hqLo E _ hb, ← lamAt_two,
        ← lamAt_three, ptq]
      rw [q24, q25]
      linear_combination (-(eval a E.eD) * E.lamAt a 3) * c4 + (eval a E.eD * E.lamAt a 2) * c5
  exact ⟨key 2 (Or.inl rfl), key 3 (Or.inr rfl)⟩

/-- **The rule on `B_s` at a point** with `eD ≠ 0` and `λ ≠ 0`. -/
theorem linB_at (hS : S16Setting R E) (hE4 : E.E4) (hL : LowLin R E) {j : Fin 3}
    (hj : E.lam (sOf j) = 0) {b : Fin 3 → K} (hb : eval b E.eD ≠ 0)
    (hl : E.lamAt b 2 ≠ 0 ∨ E.lamAt b 3 ≠ 0) :
    ∃ c1 c2 : K, lowJet R E b = linRule (E.lamAt b) (E.exitGrad b 0) ![c1, c2,
      E.exitGrad b 1 - c1 - c2, slotVec j (E.exitGrad b 2) 0, slotVec j (E.exitGrad b 2) 1,
      slotVec j (E.exitGrad b 2) 2] := by
  obtain ⟨p2, p3⟩ := lin1Polys_23 hS hE4 hL
  obtain ⟨-, κ, hκ⟩ := hess_eq_bRule hS.ma hS.ord.1 E b hb
  have hκ' : lowJet R E b = bRule (E.lamAt b) (E.exitGrad b) κ := hκ
  obtain ⟨hl0, hl1⟩ := lamAt_E4 hE4 b
  have h2 : eval b (lin1Polys R E 2) = 0 := by rw [p2, map_zero]
  have h3 : eval b (lin1Polys R E 3) = 0 := by rw [p3, map_zero]
  simp only [lin1Polys, Matrix.cons_val, map_sub, map_mul, eval_hqLo E _ hb, ← lamAt_two,
    ← lamAt_three, hκ'] at h2 h3
  obtain ⟨c1, c2, h⟩ := linRule_of_bRule_B hl0 hl1 hl (lamS_at hS hj b)
    (by
      have : eval b E.eD * (eval (ptq 1 4) (bRule (E.lamAt b) (E.exitGrad b) κ) * E.lamAt b 3 -
        eval (ptq 1 5) (bRule (E.lamAt b) (E.exitGrad b) κ) * E.lamAt b 2) = 0 := by
        linear_combination h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb))
    (by
      have : eval b E.eD * (eval (ptq 2 4) (bRule (E.lamAt b) (E.exitGrad b) κ) * E.lamAt b 3 -
        eval (ptq 2 5) (bRule (E.lamAt b) (E.exitGrad b) κ) * E.lamAt b 2) = 0 := by
        linear_combination h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb))
  exact ⟨c1, c2, hκ'.trans h⟩

/-! ## The nine equations on `B_s`, uniformly in `s` -/

theorem nine_Bj [Infinite K] {j : Fin 3} {l l' : Fin 4 → K} {e0 e0' x x' c1 c2 c3 d1 d2 d3 : K}
    (hl0 : l 0 = 0) (hl1 : l 1 = 0) (hl'0 : l' 0 = 0) (hl'1 : l' 1 = 0) (hl : l ≠ 0)
    (hj : LamS l j) (hj' : LamS l' j)
    (hX : PairConsAll (linRule l e0 ![c1, c2, c3, slotVec j x 0, slotVec j x 1, slotVec j x 2])
      (linRule l' e0' ![d1, d2, d3, slotVec j x' 0, slotVec j x' 1, slotVec j x' 2]))
    (hx : x ≠ 0) (hr0 : j = 0 → l' 3 ≠ 0) (hr : j ≠ 0 → l' 2 ≠ 0) :
    e0' = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ x' * (![c3, c2, c1] : Fin 3 → K) j = 0 := by
  fin_cases j
  · rcases hj with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rcases hj' with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · have := nine_B4 hl0 hl1 hl hl'0 hl'1 h h' (by simp [slotVec]) (by simp [slotVec])
          (by simp [slotVec]) (by simp [slotVec]) hX
          (by simpa [slotVec] using mul_ne_zero (hr0 rfl) hx)
        simpa [slotVec] using this
      all_goals exact absurd h' (by decide)
    all_goals exact absurd h (by decide)
  · rcases hj with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · rcases hj' with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩
      · exact absurd h' (by decide)
      · have := nine_B5 hl0 hl1 hl hl'0 hl'1 h h' (by simp [slotVec]) (by simp [slotVec])
          (by simp [slotVec]) (by simp [slotVec]) hX
          (by simpa [slotVec] using mul_ne_zero (hr (by decide)) hx)
        simpa [slotVec] using this
      · exact absurd h' (by decide)
    · exact absurd h (by decide)
  · rcases hj with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rcases hj' with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · have := nine_B6 hl0 hl1 hl hl'0 hl'1 h h' (by simp [slotVec]) (by simp [slotVec])
          (by simp [slotVec]) (by simp [slotVec]) hX
          (by simpa [slotVec] using mul_ne_zero (hr (by decide)) hx)
        simpa [slotVec] using this

/-- The lower rule of the `κ`-branch. -/
theorem linRule_kappa (j : Fin 3) (l : Fin 4 → K) {c1 c2 x : K}
    (hp : x * (![0 - c1 - c2, c2, c1] : Fin 3 → K) j = 0) (hx : x ≠ 0) :
    ∃ κ : K, linRule l 0 ![c1, c2, 0 - c1 - c2, slotVec j x 0, slotVec j x 1, slotVec j x 2] =
      lamLin l * (X 7 - C x * X (sOf j) - C κ * (X (pOf j) - X (qOf j))) := by
  have hp' := (mul_eq_zero.mp hp).resolve_left hx
  fin_cases j
  · change 0 - c1 - c2 = 0 at hp'
    refine ⟨c1, ?_⟩
    rw [linRule]; congr 1
    simp only [linL56, slotVec, sOf, pOf, qOf, Matrix.cons_val, Pi.single_apply]
    simp
    rw [show c2 = -c1 by linear_combination -hp']
    simp only [map_neg]; ring
  · change c2 = 0 at hp'
    refine ⟨c1, ?_⟩
    rw [linRule]; congr 1
    simp [linL56, slotVec, sOf, pOf, qOf, hp']
    ring
  · change c1 = 0 at hp'
    refine ⟨c2, ?_⟩
    rw [linRule]; congr 1
    simp [linL56, slotVec, sOf, pOf, qOf, hp']
    ring

/-- The upper rule of the `κ`-branch. -/
theorem linRule_up (j : Fin 3) (l : Fin 4 → K) (x : K) :
    linRule l 0 ![0, 0, 0, slotVec j x 0, slotVec j x 1, slotVec j x 2] =
      lamLin l * (X 7 - C x * X (sOf j)) := by
  fin_cases j <;> simp [linRule, linL56, slotVec, sOf]

/-! ## The exit gradient at the upper point -/

/-- A nonzero polynomial free of `a₀, a₁` does not vanish at the upper point `(a₁, a₂, e(a))` when
`∂₂e ≢ 0`. -/
theorem aeval_upPt_ne_of_free {E : ExitData R} (hD : E.eD ≠ 0)
    (hW : pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD ≠ 0) {F : R3} (hF : F ≠ 0)
    (hFv : ∀ j : Fin 3, j ≠ 2 → j ∉ F.vars) : aeval E.upPt F ≠ 0 := by
  intro h
  set F' : MvPolynomial (Fin 1) K := aeval ![0, 0, X 0] F with hF'
  have back : aeval ![(X 2 : R3)] F' = F := by
    rw [hF', ← AlgHom.comp_apply, comp_aeval]
    have := hom_congr_vars
      (f₁ := (aeval fun i ↦ aeval ![(X 2 : R3)]
        ((![0, 0, X 0] : Fin 3 → MvPolynomial (Fin 1) K) i)).toRingHom)
      (f₂ := RingHom.id _) (p₁ := F) (p₂ := F) (RingHom.ext fun r ↦ by simp)
      (fun i hi _ ↦ by
        fin_cases i
        · exact absurd hi (hFv 0 (by decide))
        · exact absurd hi (hFv 1 (by decide))
        · simp) rfl
    simpa using this
  have hev : aeval ![algebraMap R3 Fr (-E.eN) / algebraMap R3 Fr E.eD] F' = 0 := by
    have e : aeval E.upPt (aeval ![(X 2 : R3)] F') =
        aeval (fun i ↦ aeval E.upPt ((![X 2] : Fin 1 → R3) i)) F' := by
      rw [← AlgHom.comp_apply, comp_aeval]
    rw [← h, ← back, e]
    refine congrArg (fun f ↦ aeval f F') (funext fun i ↦ ?_)
    fin_cases i
    simp [ExitData.upPt, ExitData.exit, neg_div]
  have hW' : pderiv 2 (-E.eN) * E.eD - (-E.eN) * pderiv 2 E.eD ≠ 0 := by
    intro h0; apply hW; rw [map_neg] at h0; linear_combination -h0
  have hz := eq_zero_of_aeval_exit1 hD hW' hev
  exact hF (by rw [← back, hz, map_zero])

theorem exitGrad_ne_zero {E : ExitData R} {b : Fin 3 → K} (hb : eval b E.eD ≠ 0) {i : Fin 3}
    (h : eval b (pderiv i E.eN * E.eD - E.eN * pderiv i E.eD) ≠ 0) : E.exitGrad b i ≠ 0 := by
  intro h0
  exact h (wr_eval_of_exitGrad E b hb i h0)

/-! ## `Prop64_4R` -/

/-- **O2F-82, Theorem 64.5 (L) with `c_s ≢ 0`, from Proposition 64.4** (characteristic zero). -/
theorem prop64_4R_of (hK : Prop64_4K (K := K)) : Prop64_4R (K := K) := by
  intro R E hS hE4 hL hL1
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hD := hS.eD
  obtain ⟨a0, ha0⟩ := exists_eval_ne_zero' hD
  have hl6 := lam_six E hS.ord.1 a0 ha0
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, E.lam (sOf j) = 0 := by
    rcases exists_lamS hS hE4 hL hL1 with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  refine ⟨sOf j, by fin_cases j <;> decide, ?_⟩
  -- `∂₂e ≢ 0`
  have hW2 : pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD ≠ 0 := by
    intro hW
    obtain ⟨n2, d2⟩ := pderiv_eq_zero_of_wr E.cop hW
    apply hL1
    refine generic3_imp (fun a ⟨hb, hl⟩ ↦ ?_) (generic_lamLo hS)
    obtain ⟨c1, c2, h⟩ := linB_at hS hE4 hL hj hb hl
    rw [exitGrad_eq_zero_of_pderiv n2 d2 a] at h
    refine ⟨E.exitGrad a 0, ![0, c1, c2, E.exitGrad a 1 - c1 - c2, 0, 0, 0, 0], rfl, rfl, rfl, ?_⟩
    rw [h, linRule_eq_sum]
    fin_cases j <;> simp [slotVec]
  -- the other level-two index at the upper point
  have hZ : ∀ v ∈ ({1, 2, 3} : Finset (Fin 8)), E.ZUp v := fun v hv ↦ by
    show aeval E.upPt (E.lam v) = 0; rw [hE4 v hv, map_zero]
  have hnot45 : ¬ (E.ZUp 4 ∧ E.ZUp 5) := by
    rintro ⟨h4, h5⟩
    apply hS.zup
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hZ 1 (by decide)
    · exact hZ 2 (by decide)
    · exact hZ 3 (by decide)
    · exact h4
    · exact h5
    · show aeval E.upPt (E.lam 6) = 0
      have h4' : aeval E.upPt (E.lam 4) = 0 := h4
      have h5' : aeval E.upPt (E.lam 5) = 0 := h5
      rw [hl6, map_sub, map_neg, h4', h5']; ring
  have hr : Generic3 (fun a ↦ eval (E.upA a) E.eD ≠ 0 →
      (j = 0 → E.lamAt (E.upA a) 3 ≠ 0) ∧ (j ≠ 0 → E.lamAt (E.upA a) 2 ≠ 0)) := by
    fin_cases j
    · have h5 : ¬ E.ZUp 5 := fun h5 ↦ hnot45 ⟨by
        show aeval E.upPt (E.lam 4) = 0; rw [show E.lam 4 = 0 from hj, map_zero], h5⟩
      refine generic3_imp (fun a ha hb ↦ ⟨fun _ ↦ ?_, fun h ↦ absurd rfl h⟩)
        (generic_lamUp_ne hD h5)
      rw [lamAt_three]; exact mul_ne_zero hb ha
    · have h4 : ¬ E.ZUp 4 := fun h4 ↦ hnot45 ⟨h4, by
        show aeval E.upPt (E.lam 5) = 0; rw [show E.lam 5 = 0 from hj, map_zero]⟩
      refine generic3_imp (fun a ha hb ↦ ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩)
        (generic_lamUp_ne hD h4)
      rw [lamAt_two]; exact mul_ne_zero hb ha
    · have h4 : ¬ E.ZUp 4 := fun h4 ↦ hnot45 ⟨h4, by
        have h4' : aeval E.upPt (E.lam 4) = 0 := h4
        have h6 : E.lam 6 = 0 := hj
        rw [h6] at hl6
        show aeval E.upPt (E.lam 5) = 0
        rw [show E.lam 5 = -E.lam 4 by linear_combination hl6, map_neg, h4', neg_zero]⟩
      refine generic3_imp (fun a ha hb ↦ ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩)
        (generic_lamUp_ne hD h4)
      rw [lamAt_two]; exact mul_ne_zero hb ha
  -- the generic data of the first pair
  have hup0 := aeval_upPt_eD_ne_zero E hD
  obtain ⟨gU, hgU, hgenU⟩ := exists_generic_exit E hD E.eD hup0
  have hU : Generic3 (fun a ↦ eval (E.upA a) E.eD ≠ 0) := ⟨gU, hgU, fun a ha ↦ (hgenU a ha).2⟩
  have hdat := generic3_and (generic3_and (generic_lamLo hS) hU)
    (generic3_and hr (generic3_ne_zero hW2))
  -- at such a point: the nine equations
  have nine : ∀ a, ((eval a E.eD ≠ 0 ∧ (E.lamAt a 2 ≠ 0 ∨ E.lamAt a 3 ≠ 0)) ∧
      eval (E.upA a) E.eD ≠ 0) ∧ ((eval (E.upA a) E.eD ≠ 0 →
      (j = 0 → E.lamAt (E.upA a) 3 ≠ 0) ∧ (j ≠ 0 → E.lamAt (E.upA a) 2 ≠ 0)) ∧
      eval a (pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD) ≠ 0) →
      ∃ c1 c2 c1' c2' : K,
        lowJet R E a = linRule (E.lamAt a) (E.exitGrad a 0) ![c1, c2, E.exitGrad a 1 - c1 - c2,
          slotVec j (E.exitGrad a 2) 0, slotVec j (E.exitGrad a 2) 1,
          slotVec j (E.exitGrad a 2) 2] ∧
        upJet R E a = linRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a) 0) ![c1', c2',
          E.exitGrad (E.upA a) 1 - c1' - c2', slotVec j (E.exitGrad (E.upA a) 2) 0,
          slotVec j (E.exitGrad (E.upA a) 2) 1, slotVec j (E.exitGrad (E.upA a) 2) 2] ∧
        E.exitGrad (E.upA a) 0 = 0 ∧ c1' = 0 ∧ c2' = 0 ∧
        E.exitGrad (E.upA a) 1 - c1' - c2' = 0 ∧
        E.exitGrad (E.upA a) 2 *
          (![E.exitGrad a 1 - c1 - c2, c2, c1] : Fin 3 → K) j = 0 := by
    intro a ⟨⟨⟨hb, hl⟩, hb'⟩, hra, hwa⟩
    obtain ⟨hr0, hr1⟩ := hra hb'
    have hl' : E.lamAt (E.upA a) 2 ≠ 0 ∨ E.lamAt (E.upA a) 3 ≠ 0 := by
      by_cases h0 : j = 0
      · exact Or.inr (hr0 h0)
      · exact Or.inl (hr1 h0)
    obtain ⟨c1, c2, hlow⟩ := linB_at hS hE4 hL hj hb hl
    obtain ⟨c1', c2', hupp⟩ := linB_at hS hE4 hL hj hb' hl'
    rw [lowJet_upA] at hupp
    have hX := pairConsAll16_at hS.ma hS.ga hS.ord.1 E a hb hb'
    rw [hlow, hupp] at hX
    obtain ⟨hl0, hl1⟩ := lamAt_E4 hE4 a
    obtain ⟨hl'0, hl'1⟩ := lamAt_E4 hE4 (E.upA a)
    have hlne : E.lamAt a ≠ 0 := by
      intro h0; rcases hl with h | h <;> exact h (by rw [h0]; rfl)
    obtain ⟨e1, e2, e3, e4, e5⟩ := nine_Bj hl0 hl1 hl'0 hl'1 hlne (lamS_at hS hj a)
      (lamS_at hS hj (E.upA a)) hX (exitGrad_ne_zero hb hwa) hr0 hr1
    exact ⟨c1, c2, c1', c2', hlow, hupp, e1, e2, e3, e4, e5⟩
  -- Lemma 56.5: `e = φ(a₂)`
  obtain ⟨n0, d0, n1, d1⟩ := lemma56_5 R E hD (generic3_imp (fun a ha ↦ by
    obtain ⟨c1, c2, c1', c2', -, -, e0, e1, e2, e3, -⟩ := nine a ha
    show E.exitGrad (E.upA a) 0 = 0 ∧ E.exitGrad (E.upA a) 1 = 0
    exact ⟨e0, by linear_combination e3 + e1 + e2⟩) hdat)
  -- `φ′(e(a)) ≢ 0`
  have hWup : aeval E.upPt (pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD) ≠ 0 := by
    refine aeval_upPt_ne_of_free hD hW2 hW2 fun i hi ↦ ?_
    have nN0 := notMem_vars_of_pderiv_eq_zero n0
    have nD0 := notMem_vars_of_pderiv_eq_zero d0
    have nN1 := notMem_vars_of_pderiv_eq_zero n1
    have nD1 := notMem_vars_of_pderiv_eq_zero d1
    have nN : i ∉ E.eN.vars := by fin_cases i <;> simp_all
    have nD : i ∉ E.eD.vars := by fin_cases i <;> simp_all
    exact notMem_vars_sub (notMem_vars_mul' (notMem_vars_pderiv 2 nN) nD)
      (notMem_vars_mul' nN (notMem_vars_pderiv 2 nD))
  obtain ⟨gW, hgW, hgenW⟩ := exists_generic_exit E hD _ hWup
  have hW' : Generic3 (fun a ↦ eval (E.upA a)
      (pderiv 2 E.eN * E.eD - E.eN * pderiv 2 E.eD) ≠ 0) := ⟨gW, hgW, fun a ha ↦ (hgenW a ha).2⟩
  have hfin := generic3_and hdat hW'
  have hε0 := exitGrad_eq_zero_of_pderiv (E := E) n0 d0
  have hε1 := exitGrad_eq_zero_of_pderiv (E := E) n1 d1
  have hlowK : Generic3 (fun a ↦ ∃ κ : K, lowJet R E a = lamLin (E.lamAt a) *
      (X 7 - C (E.exitGrad a 2) * X (sOf j) - C κ * (X (pOf j) - X (qOf j)))) := by
    refine generic3_imp (fun a ⟨ha, hw⟩ ↦ ?_) hfin
    obtain ⟨c1, c2, c1', c2', hlow, -, -, -, -, -, e5⟩ := nine a ha
    have hb' := ha.1.2
    have hx' : E.exitGrad (E.upA a) 2 ≠ 0 := exitGrad_ne_zero hb' hw
    rw [hε0 a, hε1 a] at hlow
    rw [hε1 a] at e5
    obtain ⟨κ, hκ⟩ := linRule_kappa j (E.lamAt a) (x := E.exitGrad a 2) (c1 := c1) (c2 := c2)
      (by
        have := (mul_eq_zero.mp e5).resolve_left hx'
        rw [this, mul_zero])
      (exitGrad_ne_zero ha.1.1.1 ha.2.2)
    exact ⟨κ, hlow.trans hκ⟩
  have hupK : Generic3 (fun a ↦ upJet R E a = lamLin (E.lamAt (E.upA a)) *
      (X 7 - C (E.exitGrad (E.upA a) 2) * X (sOf j))) := by
    refine generic3_imp (fun a ha ↦ ?_) hdat
    obtain ⟨c1, c2, c1', c2', -, hupp, e0, e1, e2, e3, -⟩ := nine a ha
    rw [hupp, e0, e3, e1, e2, ← linRule_up j]
  exact ⟨n0, d0, n1, d1, hW2, hK R E hS hE4 j hj n0 d0 n1 d1 hW2 hlowK hupK⟩

end

end IntegrableSystems.CubeType.O2ConjS1
