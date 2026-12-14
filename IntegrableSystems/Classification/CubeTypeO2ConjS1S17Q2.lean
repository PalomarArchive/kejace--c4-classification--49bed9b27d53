module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Q1
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16LU

/-!
# S1.7, case (L), `c_s ≡ 0`: `Thm64L1Reg` (O2F-82, lane L52)

Jet tower `docs/conjectures/o2-jet-tower.md` §§56, 58, 64 (Lemma 56.1, Lemma 56.2, Lemma 56.5,
Lemma 64.1, Theorem 64.5 (L), the part `c_s ≡ 0`).

**`thm64L1Reg`** (characteristic zero) proves the named step `Thm64L1Reg`
(`CubeTypeO2ConjS1S17LL`). In `E₄` with a level-one vector `c` (`LowLin1`):

1. At the generic point, the lower 2-jet is `linRule λ_a ε₀ c` with `c` of level one and
   `c₁ + c₂ + c₃ = ε₁`, `ε₂ = 0` (`linRule_of_bRule_E4`).
2. The four evaluations that make a rule linear with a level-one vector are polynomial identities in
   `a` (`hqLo`); they hold at the generic point, hence everywhere, in particular at the upper point
   `a′`: the upper 2-jet is `linRule λ_{a′} ε′₀ c′` with `c′` of level one (Lemma 56.1 at `a′`).
   In the same way `c_v ≡ 0` gives `c′_v = 0`.
3. The first pair has all six top equalities (`pairConsAll16_at`), and `nine_E4` (Lemma 56.2,
   Lemma 64.1) gives `ε′₀ = 0`, `c′ = 0` unless `c ≡ 0` (Lemma 56.3: `L563Hyp`), or `c₁ ≡ c₂ ≡ 0`
   and `4 ∈ Z_up` (`Low3 R E 3`), or `c₂ ≡ c₃ ≡ 0` and `6 ∈ Z_up` (`Low3 R E 1`).
4. `ε′₀ = 0`, `c′ = 0` is case (U) (`UpTriv`), and the exit is constant (`exit_const_of_upTriv`,
   Proposition 45.2 (2) with Lemma 56.5).

The case split is on polynomials: `ZcPoly R E v` (both `hqLo` at `e_v + e₄`, `e_v + e₅` are zero, i.e.
`c_v ≡ 0`), `E.ZUp 4`, `E.ZUp 6` (not both, since `λ ≢ 0` on the upper points).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

local notation "R3" => MvPolynomial (Fin 3) K

variable {R : MvPolynomial (Fin 8) K}

/-! ## The data at the generic point -/

/-- `c_v ≡ 0` (`v ∈ {1, 2, 3}`) as two polynomial identities. -/
def ZcPoly (R : MvPolynomial (Fin 8) K) (E : ExitData R) (v : Fin 8) : Prop :=
  hqLo R E (ptq v 4) = 0 ∧ hqLo R E (ptq v 5) = 0

/-- The linear data of the first pair at a point (both rules linear with level-one vectors). -/
def GoodQ1 (R : MvPolynomial (Fin 8) K) (E : ExitData R) (a : Fin 3 → K) : Prop :=
  eval a E.eD ≠ 0 ∧ eval (E.upA a) E.eD ≠ 0 ∧ (E.lamAt a 2 ≠ 0 ∨ E.lamAt a 3 ≠ 0) ∧
    (E.lamAt (E.upA a) 2 ≠ 0 ∨ E.lamAt (E.upA a) 3 ≠ 0) ∧
    ∃ c c' : Fin 6 → K, c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 ∧ c' 3 = 0 ∧ c' 4 = 0 ∧ c' 5 = 0 ∧
      E.exitGrad a 2 = 0 ∧ c 0 + c 1 + c 2 = E.exitGrad a 1 ∧
      lowJet R E a = linRule (E.lamAt a) (E.exitGrad a 0) c ∧
      upJet R E a = linRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a) 0) c'

theorem lamAt_E4 {E : ExitData R} (hE4 : E.E4) (b : Fin 3 → K) :
    E.lamAt b 0 = 0 ∧ E.lamAt b 1 = 0 := by
  have h1 : E.lam 1 = 0 := hE4 1 (by decide)
  have h2 : E.lam 2 = 0 := hE4 2 (by decide)
  simp [ExitData.lamAt, h1, h2]

theorem lamAt_two (E : ExitData R) (b : Fin 3 → K) :
    E.lamAt b 2 = eval b E.eD * eval b (E.lam 4) := by
  simp [ExitData.lamAt]

theorem lamAt_three (E : ExitData R) (b : Fin 3 → K) :
    E.lamAt b 3 = eval b E.eD * eval b (E.lam 5) := by
  simp [ExitData.lamAt]

theorem exists_eval_ne_zero' [Infinite K] {f : R3} (hf : f ≠ 0) : ∃ a, eval a f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPolynomial.funext fun a ↦ by rw [h a, map_zero])

/-- The four evaluations of the lower jet, as polynomials in `a`. -/
def lin1Polys (R : MvPolynomial (Fin 8) K) (E : ExitData R) : Fin 4 → R3 :=
  ![hqLo R E (ptq 4 6), hqLo R E (ptq 5 6),
    hqLo R E (ptq 1 4) * (E.eD * E.lam 5) - hqLo R E (ptq 1 5) * (E.eD * E.lam 4),
    hqLo R E (ptq 2 4) * (E.eD * E.lam 5) - hqLo R E (ptq 2 5) * (E.eD * E.lam 4)]

variable [CharZero K]

/-- At a point with `eD ≠ 0`, `λ ≠ 0` (in `E₄`), the four polynomials vanish iff the 2-jet is linear
with a level-one vector. -/
theorem lin_of_lin1Polys (hS : S16Setting R E) (hE4 : E.E4) {b : Fin 3 → K}
    (hb : eval b E.eD ≠ 0) (hl : E.lamAt b 2 ≠ 0 ∨ E.lamAt b 3 ≠ 0)
    (h : ∀ i, eval b (lin1Polys R E i) = 0) :
    E.exitGrad b 2 = 0 ∧ ∃ c : Fin 6 → K, c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 ∧
      c 0 + c 1 + c 2 = E.exitGrad b 1 ∧ lowJet R E b = linRule (E.lamAt b) (E.exitGrad b 0) c := by
  obtain ⟨-, κ, hκ⟩ := hess_eq_bRule hS.ma hS.ord.1 E b hb
  have hκ' : lowJet R E b = bRule (E.lamAt b) (E.exitGrad b) κ := hκ
  obtain ⟨hl0, hl1⟩ := lamAt_E4 hE4 b
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [lin1Polys, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub,
    map_mul, eval_hqLo E _ hb] at h0 h1 h2 h3
  rw [← lamAt_two, ← lamAt_three, hκ'] at h2 h3
  rw [hκ'] at h0 h1
  obtain ⟨hε, c, hc3, hc4, hc5, hs, hb'⟩ := linRule_of_bRule_E4 hl0 hl1 hl
    ((mul_eq_zero.mp h0).resolve_left hb) ((mul_eq_zero.mp h1).resolve_left hb)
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
  exact ⟨hε, c, hc3, hc4, hc5, hs, hκ'.trans hb'⟩

/-- **The data at the generic point** (steps 1, 2 of the module docstring). -/
theorem goodQ1_generic (hS : S16Setting R E) (hE4 : E.E4) (hL1 : LowLin1 R E) :
    Generic3 (GoodQ1 R E) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hD := hS.eD
  -- the lower `λ` is generically nonzero
  have hlo : Generic3 (fun a : Fin 3 → K ↦ eval a E.eD ≠ 0 ∧ (E.lamAt a 2 ≠ 0 ∨ E.lamAt a 3 ≠ 0)) := by
    rcases lam45_of_notSubC E hS.notC with h4 | h5
    · refine ⟨E.eD * E.lam 4, mul_ne_zero hD h4, fun a ha ↦ ⟨left_ne_zero_of_mul (by
        rwa [map_mul] at ha), Or.inl (by rwa [lamAt_two, ← map_mul])⟩⟩
    · refine ⟨E.eD * E.lam 5, mul_ne_zero hD h5, fun a ha ↦ ⟨left_ne_zero_of_mul (by
        rwa [map_mul] at ha), Or.inr (by rwa [lamAt_three, ← map_mul])⟩⟩
  -- the upper `λ` is generically nonzero
  have hup : Generic3 (fun a : Fin 3 → K ↦ eval (E.upA a) E.eD ≠ 0 ∧
      (E.lamAt (E.upA a) 2 ≠ 0 ∨ E.lamAt (E.upA a) 3 ≠ 0)) := by
    have hw : aeval E.upPt (E.lam 4) ≠ 0 ∨ aeval E.upPt (E.lam 5) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hS.zup
      obtain ⟨a0, ha0⟩ := exists_eval_ne_zero' hD
      have h6 := lam_six E hS.ord.1 a0 ha0
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · show aeval E.upPt (E.lam 1) = 0; rw [hE4 1 (by decide), map_zero]
      · show aeval E.upPt (E.lam 2) = 0; rw [hE4 2 (by decide), map_zero]
      · show aeval E.upPt (E.lam 3) = 0; rw [hE4 3 (by decide), map_zero]
      · exact hc.1
      · exact hc.2
      · show aeval E.upPt (E.lam 6) = 0; rw [h6, map_sub, map_neg, hc.1, hc.2]; ring
    have hup0 := aeval_upPt_eD_ne_zero E hD
    rcases hw with h4 | h5
    · obtain ⟨g, hg, hgen⟩ := exists_generic_exit E hD (E.eD * E.lam 4)
        (by rw [map_mul]; exact mul_ne_zero hup0 h4)
      refine ⟨g, hg, fun a ha ↦ ?_⟩
      have h := (hgen a ha).2
      exact ⟨left_ne_zero_of_mul (by rwa [map_mul] at h), Or.inl (by rw [lamAt_two, ← map_mul]; exact h)⟩
    · obtain ⟨g, hg, hgen⟩ := exists_generic_exit E hD (E.eD * E.lam 5)
        (by rw [map_mul]; exact mul_ne_zero hup0 h5)
      refine ⟨g, hg, fun a ha ↦ ?_⟩
      have h := (hgen a ha).2
      exact ⟨left_ne_zero_of_mul (by rwa [map_mul] at h), Or.inr (by rw [lamAt_three, ← map_mul]; exact h)⟩
  -- the four polynomials vanish
  have hP : ∀ i, lin1Polys R E i = 0 := by
    intro i
    obtain ⟨g, hg, hgen⟩ := generic3_and hL1 hlo
    refine eq_zero_of_generic hg fun a ha ↦ ?_
    obtain ⟨⟨e0, c, hc4, hc5, hc6, hj⟩, hb, hl⟩ := hgen a ha
    obtain ⟨hl0, hl1⟩ := lamAt_E4 hE4 a
    obtain ⟨q0, q1, q2, q3⟩ := eval_ptq_low1 hl0 hl1 e0 hc4 hc5 hc6
    rw [← hj] at q0 q1 q2 q3
    fin_cases i <;>
      simp only [lin1Polys, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub,
        map_mul, eval_hqLo E _ hb, ← lamAt_two, ← lamAt_three, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk]
    · rw [q0, mul_zero]
    · rw [q1, mul_zero]
    · linear_combination eval a E.eD * q2
    · linear_combination eval a E.eD * q3
  refine generic3_imp (fun a ⟨⟨hb, hl⟩, hb', hl'⟩ ↦ ?_) (generic3_and hlo hup)
  obtain ⟨hε, c, hc3, hc4, hc5, hs, hlow⟩ :=
    lin_of_lin1Polys hS hE4 hb hl fun i ↦ by rw [hP i, map_zero]
  obtain ⟨-, c', hc'3, hc'4, hc'5, -, hupp⟩ :=
    lin_of_lin1Polys hS hE4 hb' hl' fun i ↦ by rw [hP i, map_zero]
  rw [lowJet_upA] at hupp
  exact ⟨hb, hb', hl, hl', c, c', hc3, hc4, hc5, hc'3, hc'4, hc'5, hε, hs, hlow, hupp⟩

/-! ## Values of the `hqLo` at a linear rule -/

theorem hq_vals {E : ExitData R} (hE4 : E.E4) {b : Fin 3 → K} (hb : eval b E.eD ≠ 0) {e0 : K}
    {c : Fin 6 → K} (hc3 : c 3 = 0) (hc4 : c 4 = 0) (hc5 : c 5 = 0)
    (hj : lowJet R E b = linRule (E.lamAt b) e0 c) :
    eval b (hqLo R E (ptq 1 4)) = eval b E.eD * -(E.lamAt b 2 * c 0) ∧
    eval b (hqLo R E (ptq 1 5)) = eval b E.eD * -(E.lamAt b 3 * c 0) ∧
    eval b (hqLo R E (ptq 2 4)) = eval b E.eD * -(E.lamAt b 2 * c 1) ∧
    eval b (hqLo R E (ptq 2 5)) = eval b E.eD * -(E.lamAt b 3 * c 1) ∧
    eval b (hqLo R E (ptq 3 4)) = eval b E.eD * -(E.lamAt b 2 * c 2) ∧
    eval b (hqLo R E (ptq 3 5)) = eval b E.eD * -(E.lamAt b 3 * c 2) := by
  obtain ⟨hl0, hl1⟩ := lamAt_E4 hE4 b
  obtain ⟨-, -, v14, v15, v24, v25, v34, v35⟩ := eval_ptq_linRule hl0 hl1 e0 hc3 hc4 hc5
  simp only [eval_hqLo E _ hb, hj]
  exact ⟨by rw [v14], by rw [v15], by rw [v24], by rw [v25], by rw [v34], by rw [v35]⟩

private theorem q2_ne {x d l2 l3 p4 p5 : K} (h4 : p4 = d * -(l2 * x)) (h5 : p5 = d * -(l3 * x))
    (h : p4 ≠ 0 ∨ p5 ≠ 0) : x ≠ 0 := by
  rintro rfl
  rcases h with h | h
  · exact h (by rw [h4]; ring)
  · exact h (by rw [h5]; ring)

private theorem q2_zero {x d l2 l3 : K} (hd : d ≠ 0) (hl : l2 ≠ 0 ∨ l3 ≠ 0)
    (h4 : (0 : K) = d * -(l2 * x)) (h5 : (0 : K) = d * -(l3 * x)) : x = 0 := by
  rcases hl with hl | hl
  · have : d * l2 * x = 0 := by linear_combination h4
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hd hl)
  · have : d * l3 * x = 0 := by linear_combination h5
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hd hl)

/-- `¬ c_v ≡ 0` makes one of the two `hqLo` generically nonzero. -/
theorem generic_hq_ne {E : ExitData R} {v : Fin 8} (h : ¬ ZcPoly R E v) :
    Generic3 (fun a ↦ eval a (hqLo R E (ptq v 4)) ≠ 0 ∨ eval a (hqLo R E (ptq v 5)) ≠ 0) := by
  by_cases h4 : hqLo R E (ptq v 4) = 0
  · have h5 : hqLo R E (ptq v 5) ≠ 0 := fun h5 ↦ h ⟨h4, h5⟩
    exact generic3_imp (fun a h ↦ Or.inr h) (generic3_ne_zero h5)
  · exact generic3_imp (fun a h ↦ Or.inl h) (generic3_ne_zero h4)

/-- A level-two zero `r` off `Z_up`: `λ_r(a′) ≠ 0` at the generic point. -/
theorem generic_lamUp_ne {E : ExitData R} (hD : E.eD ≠ 0) {r : Fin 8} (h : ¬ E.ZUp r) :
    Generic3 (fun a ↦ eval (E.upA a) (E.lam r) ≠ 0) := by
  obtain ⟨g, hg, hgen⟩ := exists_generic_exit E hD (E.lam r) h
  exact ⟨g, hg, fun a ha ↦ (hgen a ha).2⟩

/-- `bRule λ ε 0` with `ε₁ = ε₂ = 0` is `linRule λ ε₀ 0`. -/
theorem bRule_zero_eq_linRule (l : Fin 4 → K) {ε : Fin 3 → K} (h1 : ε 1 = 0) (h2 : ε 2 = 0) :
    bRule l ε 0 = linRule l (ε 0) 0 := by
  simp only [bRule, linRule, linL56, lamLin, h1, h2, Pi.zero_apply, map_zero, zero_mul,
    sub_zero, add_zero]
  ring

/-! ## The regular case: `ε′₀ = 0`, `c′ = 0` -/

/-- The four regular configurations of `nine_E4`, at the data of `GoodQ1`. -/
def CondQ1 (l' : Fin 4 → K) (c c' : Fin 6 → K) : Prop :=
  (l' 2 + l' 3) * c 0 ≠ 0 ∨ l' 2 * c 2 ≠ 0 ∨ ((l' 2 + l' 3) * c 1 ≠ 0 ∧ c' 0 = 0) ∨
    (l' 2 * c 1 ≠ 0 ∧ c' 2 = 0)

/-- **The regular case gives case (U).** -/
theorem upTriv_of_cond (hS : S16Setting R E) (hE4 : E.E4)
    (h : Generic3 (fun a ↦ GoodQ1 R E a ∧ ∀ c c' : Fin 6 → K, c 3 = 0 → c 4 = 0 → c 5 = 0 →
      c' 3 = 0 → c' 4 = 0 → c' 5 = 0 →
      lowJet R E a = linRule (E.lamAt a) (E.exitGrad a 0) c →
      upJet R E a = linRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a) 0) c' →
      CondQ1 (E.lamAt (E.upA a)) c c')) : UpTriv R E := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  refine generic3_imp (fun a hA ↦ ?_) h
  obtain ⟨⟨hb, hb', hl, -, c, c', hc3, hc4, hc5, hc'3, hc'4, hc'5, -, -, hlow, hupp⟩, hcond⟩ := hA
  have hX := pairConsAll16_at hS.ma hS.ga hS.ord.1 E a hb hb'
  rw [hlow, hupp] at hX
  obtain ⟨hl0, hl1⟩ := lamAt_E4 hE4 a
  obtain ⟨hl'0, hl'1⟩ := lamAt_E4 hE4 (E.upA a)
  have hl' : E.lamAt a ≠ 0 := by
    intro h0; rcases hl with h | h <;> exact h (by rw [h0]; rfl)
  obtain ⟨he, hc⟩ := nine_E4 hl0 hl1 hl' hl'0 hl'1 hc3 hc4 hc5 hc'3 hc'4 hc'5 hX
    (hcond c c' hc3 hc4 hc5 hc'3 hc'4 hc'5 hlow hupp)
  intro y hy
  rw [hupp, he, hc]
  simp [linRule, linL56, hy]

/-! ## `Thm64L1Reg` -/

theorem constAt_of_derivs {E : ExitData R} (hD : E.eD ≠ 0)
    (h : ∀ i, pderiv i E.eN = 0 ∧ pderiv i E.eD = 0) : ∃ y, E.ConstAt y :=
  ⟨-(eval 0 E.eN) / eval 0 E.eD, E.eD, hD, fun a _ ↦ by
    show -(eval a E.eN) / eval a E.eD = _
    rw [eval_eq_of_pderiv_eq_zero (fun i ↦ (h i).1) a 0,
      eval_eq_of_pderiv_eq_zero (fun i ↦ (h i).2) a 0]⟩

theorem linRule_low3 (l : Fin 4 → K) (e0 : K) {c : Fin 6 → K} (h0 : c 0 = 0) (h1 : c 1 = 0)
    (h3 : c 3 = 0) (h4 : c 4 = 0) (h5 : c 5 = 0) :
    linRule l e0 c = lamLin l * (X 7 - C e0 * X 0 - C (c 2) * X 3) := by
  simp only [linRule, linL56, h0, h1, h3, h4, h5, map_zero, zero_mul, zero_add, add_zero]

theorem linRule_low1 (l : Fin 4 → K) (e0 : K) {c : Fin 6 → K} (h1 : c 1 = 0) (h2 : c 2 = 0)
    (h3 : c 3 = 0) (h4 : c 4 = 0) (h5 : c 5 = 0) :
    linRule l e0 c = lamLin l * (X 7 - C e0 * X 0 - C (c 0) * X 1) := by
  simp only [linRule, linL56, h1, h2, h3, h4, h5, map_zero, zero_mul, add_zero]

/-- **O2F-82, Theorem 64.5 (L) with `c_s ≡ 0`** (characteristic zero): `Thm64L1Reg`. -/
theorem thm64L1Reg : Thm64L1Reg (K := K) := by
  intro R E hS hE4 hL1
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hD := hS.eD
  have hG := goodQ1_generic hS hE4 hL1
  obtain ⟨a0, ha0⟩ := exists_eval_ne_zero' hD
  have h6 := lam_six E hS.ord.1 a0 ha0
  -- the regular cases give case (U) with a constant exit
  have regU : Generic3 (fun a ↦ GoodQ1 R E a ∧ ∀ c c' : Fin 6 → K, c 3 = 0 → c 4 = 0 → c 5 = 0 →
      c' 3 = 0 → c' 4 = 0 → c' 5 = 0 →
      lowJet R E a = linRule (E.lamAt a) (E.exitGrad a 0) c →
      upJet R E a = linRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a) 0) c' →
      CondQ1 (E.lamAt (E.upA a)) c c') →
      L563Hyp R E ∨ (∃ y, E.ConstAt y ∧ UpTriv R E) ∨ (E.ZUp 4 ∧ Low3 R E 3) ∨
        (E.ZUp 6 ∧ Low3 R E 1) := fun h ↦ by
    have hT := upTriv_of_cond hS hE4 h
    obtain ⟨y, hy⟩ := constAt_of_derivs hD (exit_const_of_upTriv hS.ma hS.ord.1 E hD hS.zup hT)
    exact Or.inr (Or.inl ⟨y, hy, hT⟩)
  -- upper `λ′₄ ≠ 0`, `λ′₆ ≠ 0`
  have lp4 : ∀ a, eval (E.upA a) E.eD ≠ 0 → eval (E.upA a) (E.lam 4) ≠ 0 →
      E.lamAt (E.upA a) 2 ≠ 0 := fun a h1 h2 ↦ by rw [lamAt_two]; exact mul_ne_zero h1 h2
  have lp6 : ∀ a, eval (E.upA a) E.eD ≠ 0 → eval (E.upA a) (E.lam 6) ≠ 0 →
      E.lamAt (E.upA a) 2 + E.lamAt (E.upA a) 3 ≠ 0 := fun a h1 h2 ↦ by
    rw [lamAt_two, lamAt_three, h6] at *
    rw [map_sub, map_neg] at h2
    intro h0
    apply mul_ne_zero h1 h2
    linear_combination -h0
  -- upper values of the `hqLo`
  have upv : ∀ a, GoodQ1 R E a → ∀ c' : Fin 6 → K, c' 3 = 0 → c' 4 = 0 → c' 5 = 0 →
      upJet R E a = linRule (E.lamAt (E.upA a)) (E.exitGrad (E.upA a) 0) c' →
      ∀ v k, ((v = 1 ∧ k = 0) ∨ (v = 2 ∧ k = 1) ∨ (v = 3 ∧ k = 2)) → ZcPoly R E v → c' k = 0 := by
    intro a hA c' h3 h4 h5 hupp v k hvk hz
    obtain ⟨-, hb', -, hl', -⟩ := hA
    rw [← lowJet_upA] at hupp
    obtain ⟨v14, v15, v24, v25, v34, v35⟩ := hq_vals hE4 hb' h3 h4 h5 hupp
    rcases hvk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hz.1, map_zero] at v14; rw [hz.2, map_zero] at v15; exact q2_zero hb' hl' v14 v15
    · rw [hz.1, map_zero] at v24; rw [hz.2, map_zero] at v25; exact q2_zero hb' hl' v24 v25
    · rw [hz.1, map_zero] at v34; rw [hz.2, map_zero] at v35; exact q2_zero hb' hl' v34 v35
  -- lower values
  have lov : ∀ a, GoodQ1 R E a → ∀ c : Fin 6 → K, c 3 = 0 → c 4 = 0 → c 5 = 0 →
      lowJet R E a = linRule (E.lamAt a) (E.exitGrad a 0) c →
      ∀ v k, ((v = 1 ∧ k = 0) ∨ (v = 2 ∧ k = 1) ∨ (v = 3 ∧ k = 2)) →
        (ZcPoly R E v → c k = 0) ∧
        (eval a (hqLo R E (ptq v 4)) ≠ 0 ∨ eval a (hqLo R E (ptq v 5)) ≠ 0 → c k ≠ 0) := by
    intro a hA c h3 h4 h5 hlow v k hvk
    obtain ⟨hb, -, hl, -⟩ := hA
    obtain ⟨v14, v15, v24, v25, v34, v35⟩ := hq_vals hE4 hb h3 h4 h5 hlow
    rcases hvk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun hz ↦ ?_, q2_ne v14 v15⟩
      rw [hz.1, map_zero] at v14; rw [hz.2, map_zero] at v15; exact q2_zero hb hl v14 v15
    · refine ⟨fun hz ↦ ?_, q2_ne v24 v25⟩
      rw [hz.1, map_zero] at v24; rw [hz.2, map_zero] at v25; exact q2_zero hb hl v24 v25
    · refine ⟨fun hz ↦ ?_, q2_ne v34 v35⟩
      rw [hz.1, map_zero] at v34; rw [hz.2, map_zero] at v35; exact q2_zero hb hl v34 v35
  -- `c ≡ 0`: Lemma 56.3
  by_cases hz : ZcPoly R E 1 ∧ ZcPoly R E 2 ∧ ZcPoly R E 3
  · left
    refine generic3_imp (fun a hA ↦ ?_) hG
    obtain ⟨-, -, -, -, c, -, hc3, hc4, hc5, -, -, -, hε2, hs, hlow, -⟩ := id hA
    have c0 := (lov a hA c hc3 hc4 hc5 hlow 1 0 (Or.inl ⟨rfl, rfl⟩)).1 hz.1
    have c1 := (lov a hA c hc3 hc4 hc5 hlow 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))).1 hz.2.1
    have c2 := (lov a hA c hc3 hc4 hc5 hlow 3 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))).1 hz.2.2
    have hε1 : E.exitGrad a 1 = 0 := by rw [← hs, c0, c1, c2]; ring
    have hc : c = 0 := by funext k; fin_cases k <;> assumption
    refine ⟨hε1, hε2, ?_⟩
    rw [hlow, hc, bRule_zero_eq_linRule _ hε1 hε2]
  have hnot46 : ¬ (E.ZUp 4 ∧ E.ZUp 6) := by
    rintro ⟨h4, h6'⟩
    apply hS.zup
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · show aeval E.upPt (E.lam 1) = 0; rw [hE4 1 (by decide), map_zero]
    · show aeval E.upPt (E.lam 2) = 0; rw [hE4 2 (by decide), map_zero]
    · show aeval E.upPt (E.lam 3) = 0; rw [hE4 3 (by decide), map_zero]
    · exact h4
    · have h6'' : aeval E.upPt (E.lam 6) = 0 := h6'
      have h4' : aeval E.upPt (E.lam 4) = 0 := h4
      show aeval E.upPt (E.lam 5) = 0
      rw [h6, map_sub, map_neg, h4'] at h6''
      linear_combination -h6''
    · exact h6'
  by_cases hu6 : E.ZUp 6
  · have hu4 : ¬ E.ZUp 4 := fun h ↦ hnot46 ⟨h, hu6⟩
    by_cases hz3 : ZcPoly R E 3
    · by_cases hz2 : ZcPoly R E 2
      · -- `c₂ ≡ c₃ ≡ 0`, `6 ∈ Z_up`: the support `{1}`
        refine Or.inr (Or.inr (Or.inr ⟨hu6, generic3_imp (fun a hA ↦ ?_) hG⟩))
        obtain ⟨-, -, -, -, c, -, hc3, hc4, hc5, -, -, -, -, -, hlow, -⟩ := id hA
        have c1 := (lov a hA c hc3 hc4 hc5 hlow 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))).1 hz2
        have c2 := (lov a hA c hc3 hc4 hc5 hlow 3 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))).1 hz3
        exact ⟨_, _, hlow.trans (linRule_low1 _ _ c1 c2 hc3 hc4 hc5)⟩
      · -- case D: `λ′₄c₂ ≠ 0`, `c′₃ = 0`
        refine regU (generic3_imp (fun a hA ↦ ?_) (generic3_and hG (generic3_and
          (generic_hq_ne hz2) (generic_lamUp_ne hD hu4))))
        obtain ⟨hA, hne, h4⟩ := hA
        refine ⟨hA, fun c c' hc3 hc4 hc5 hc'3 hc'4 hc'5 hlow hupp ↦ ?_⟩
        have c1 := (lov a hA c hc3 hc4 hc5 hlow 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))).2 hne
        have c'2 := upv a hA c' hc'3 hc'4 hc'5 hupp 3 2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hz3
        exact Or.inr (Or.inr (Or.inr ⟨mul_ne_zero (lp4 a hA.2.1 h4) c1, c'2⟩))
    · -- case B: `λ′₄c₃ ≠ 0`
      refine regU (generic3_imp (fun a hA ↦ ?_) (generic3_and hG (generic3_and
        (generic_hq_ne hz3) (generic_lamUp_ne hD hu4))))
      obtain ⟨hA, hne, h4⟩ := hA
      refine ⟨hA, fun c c' hc3 hc4 hc5 hc'3 hc'4 hc'5 hlow hupp ↦ ?_⟩
      have c2 := (lov a hA c hc3 hc4 hc5 hlow 3 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))).2 hne
      exact Or.inr (Or.inl (mul_ne_zero (lp4 a hA.2.1 h4) c2))
  · by_cases hz1 : ZcPoly R E 1
    · by_cases hz2 : ZcPoly R E 2
      · by_cases hu4 : E.ZUp 4
        · -- `c₁ ≡ c₂ ≡ 0`, `4 ∈ Z_up`: the support `{3}`
          refine Or.inr (Or.inr (Or.inl ⟨hu4, generic3_imp (fun a hA ↦ ?_) hG⟩))
          obtain ⟨-, -, -, -, c, -, hc3, hc4, hc5, -, -, -, -, -, hlow, -⟩ := id hA
          have c0 := (lov a hA c hc3 hc4 hc5 hlow 1 0 (Or.inl ⟨rfl, rfl⟩)).1 hz1
          have c1 := (lov a hA c hc3 hc4 hc5 hlow 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))).1 hz2
          exact ⟨_, _, hlow.trans (linRule_low3 _ _ c0 c1 hc3 hc4 hc5)⟩
        · -- case B: `λ′₄c₃ ≠ 0` (`c₃ ≢ 0` since `c ≢ 0`)
          have hz3 : ¬ ZcPoly R E 3 := fun h ↦ hz ⟨hz1, hz2, h⟩
          refine regU (generic3_imp (fun a hA ↦ ?_) (generic3_and hG (generic3_and
            (generic_hq_ne hz3) (generic_lamUp_ne hD hu4))))
          obtain ⟨hA, hne, h4⟩ := hA
          refine ⟨hA, fun c c' hc3 hc4 hc5 hc'3 hc'4 hc'5 hlow hupp ↦ ?_⟩
          have c2 := (lov a hA c hc3 hc4 hc5 hlow 3 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))).2 hne
          exact Or.inr (Or.inl (mul_ne_zero (lp4 a hA.2.1 h4) c2))
      · -- case C: `λ′₆c₂ ≠ 0`, `c′₁ = 0`
        refine regU (generic3_imp (fun a hA ↦ ?_) (generic3_and hG (generic3_and
          (generic_hq_ne hz2) (generic_lamUp_ne hD hu6))))
        obtain ⟨hA, hne, h6a⟩ := hA
        refine ⟨hA, fun c c' hc3 hc4 hc5 hc'3 hc'4 hc'5 hlow hupp ↦ ?_⟩
        have c1 := (lov a hA c hc3 hc4 hc5 hlow 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))).2 hne
        have c'0 := upv a hA c' hc'3 hc'4 hc'5 hupp 1 0 (Or.inl ⟨rfl, rfl⟩) hz1
        exact Or.inr (Or.inr (Or.inl ⟨mul_ne_zero (lp6 a hA.2.1 h6a) c1, c'0⟩))
    · -- case A: `λ′₆c₁ ≠ 0`
      refine regU (generic3_imp (fun a hA ↦ ?_) (generic3_and hG (generic3_and
        (generic_hq_ne hz1) (generic_lamUp_ne hD hu6))))
      obtain ⟨hA, hne, h6a⟩ := hA
      refine ⟨hA, fun c c' hc3 hc4 hc5 hc'3 hc'4 hc'5 hlow hupp ↦ ?_⟩
      have c0 := (lov a hA c hc3 hc4 hc5 hlow 1 0 (Or.inl ⟨rfl, rfl⟩)).2 hne
      exact Or.inl (mul_ne_zero (lp6 a hA.2.1 h6a) c0)

/-- `Thm64L` (Theorem 64.5 (L)) from the remaining named steps of case (L). -/
theorem thm64L_of' (h3 : Prop64_3R (K := K)) (h3m : Prop64_3Rm (K := K))
    (h4 : Prop64_4R (K := K)) (h582 : Prop58_2R (K := K)) : Thm64L (K := K) :=
  thm64L_of thm64L1Reg h3 h3m h4 h582

end

end IntegrableSystems.CubeType.O2ConjS1
