module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S17Q3

/-!
# S1.7, case (L), `c_s ≢ 0`: pointwise algebra on `B_s` (O2F-82, lane L52)

Jet tower `docs/conjectures/o2-jet-tower.md` §§56, 58, 64 (Lemma 56.1, Lemma 56.2, Theorem 64.5 (L),
the part `c_s ≢ 0`; §58 "(L) regular with `c_s ≢ 0`").

In `B_s` (`λ_s ≡ 0`, `s ∈ {4, 5, 6}`) a linear rule has the vector `c = (c₁, c₂, c₃)` on level one and
`c_s` on level two.

* `linRule_of_bRule_B` (Lemma 56.1 on `B_s`): a `bRule` with `λ₁ = λ₂ = λ_s = 0` whose values at
  `e_v + e₄`, `e_v + e₅` (`v = 1, 2`) are proportional to `(λ₄, λ₅)` is
  `λ·(X₇ − ε₀X₀ − c₁X₁ − c₂X₂ − c₃X₃ − ε₂X_s)` with `c₁ + c₂ + c₃ = ε₁`. (No condition on `ε₂`: the
  level-two part of a rule with `λ_s = 0` is always divisible by `λ`.)
* `nine_B4`, `nine_B5`, `nine_B6` (Lemma 56.2 with `c_r = c_t = c′_r = c′_t = 0`): if `λ′_r c_s ≠ 0`,
  all four upper cubes are regular (`D_m` contains `c_sλ′_r` times a difference of two level-two
  deviations), and the nine equations give `ε′₀ = 0`, `c′₁ = c′₂ = c′₃ = 0` and `c′_s·c_p = 0`
  (`p = 3, 2, 1` for `s = 4, 5, 6`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

private theorem q4_prop {x y l2 l3 : K} (hl : l2 ≠ 0 ∨ l3 ≠ 0) (h : x * l3 = y * l2) :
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

/-- The level-two vector of slot `s` (`j = s − 4`) with value `x`. -/
def slotVec (j : Fin 3) (x : K) : Fin 3 → K := Pi.single j x

/-- The condition `λ_s = 0` for `s = j + 4` (`λ₆ = −λ₄ − λ₅`). -/
def LamS (l : Fin 4 → K) (j : Fin 3) : Prop :=
  (j = 0 ∧ l 2 = 0) ∨ (j = 1 ∧ l 3 = 0) ∨ (j = 2 ∧ l 3 = -l 2)

/-- **Lemma 56.1 on `B_s`**, by two evaluations. -/
theorem linRule_of_bRule_B {l : Fin 4 → K} (hl0 : l 0 = 0) (hl1 : l 1 = 0)
    (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) {j : Fin 3} (hj : LamS l j) {ε : Fin 3 → K}
    {κ : Fin 2 → Fin 2 → K}
    (h1 : eval (ptq 1 4) (bRule l ε κ) * l 3 = eval (ptq 1 5) (bRule l ε κ) * l 2)
    (h2 : eval (ptq 2 4) (bRule l ε κ) * l 3 = eval (ptq 2 5) (bRule l ε κ) * l 2) :
    ∃ c1 c2 : K, bRule l ε κ = linRule l (ε 0) ![c1, c2, ε 1 - c1 - c2,
      slotVec j (ε 2) 0, slotVec j (ε 2) 1, slotVec j (ε 2) 2] := by
  obtain ⟨-, -, e14, e15, e24, e25⟩ := eval_ptq_bRule l ε κ
  rw [e14, e15] at h1; rw [e24, e25] at h2
  obtain ⟨c1, k00, k01⟩ := q4_prop hl h1
  obtain ⟨c2, k10, k11⟩ := q4_prop hl h2
  refine ⟨c1, c2, ?_⟩
  rcases hj with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  all_goals
    simp only [bRule, linRule, linL56, lamLin, hl0, hl1, hs, k00, k01, k10, k11, slotVec,
      Pi.single_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_mul,
      map_sub, map_add, map_zero, Fin.reduceEq, ite_true, ite_false]
    ring

/-- A linear rule in the sum form of `LowLin1`. -/
theorem linRule_eq_sum (l : Fin 4 → K) (e0 : K) (c : Fin 6 → K) :
    linRule l e0 c = lamLin l * (X 7 - C e0 * X 0 -
      ∑ v, C ((![0, c 0, c 1, c 2, c 3, c 4, c 5, 0] : Fin 8 → K) v) * X v) := by
  simp [linRule, linL56, Fin.sum_univ_eight]

private theorem q4_ev {l' : Fin 4 → K} {e0 : K} {c : Fin 6 → K} {m : Fin 4}
    (h : dLinP l' e0 c m = 0) (k : Fin 11) :
    t48linV l' (t48upv (Pi.single k 1) (fun ℓ ↦ linVal e0 c (lowerVecVal (Pi.single k 1) 0 ℓ)) m)
      = 0 := by
  rw [← eval_dLinP, h, map_zero]

/-- **The nine equations on `B₄`** (`λ₄ = λ′₄ = 0`, `c₅ = c₆ = c′₅ = c′₆ = 0`, `λ′₅c₄ ≠ 0`). -/
theorem nine_B4 [Infinite K] {l l' : Fin 4 → K} {e0 e0' : K} {c c' : Fin 6 → K}
    (hl0 : l 0 = 0) (hl1 : l 1 = 0) (hl : l ≠ 0) (hl'0 : l' 0 = 0) (hl'1 : l' 1 = 0)
    (hl2 : l 2 = 0) (hl'2 : l' 2 = 0) (hc4 : c 4 = 0) (hc5 : c 5 = 0) (hc'4 : c' 4 = 0)
    (hc'5 : c' 5 = 0) (hX : PairConsAll (linRule l e0 c) (linRule l' e0' c'))
    (hne : l' 3 * c 3 ≠ 0) :
    e0' = 0 ∧ c' 0 = 0 ∧ c' 1 = 0 ∧ c' 2 = 0 ∧ c' 3 * c 2 = 0 := by
  have hc : ∀ k, c k * lam6 l k = 0 := fun k ↦ by
    fin_cases k <;> simp [lam6, hl0, hl1, hl2, hc4, hc5]
  have hc' : ∀ k, c' k * lam6 l' k = 0 := fun k ↦ by
    fin_cases k <;> simp [lam6, hl'0, hl'1, hl'2, hc'4, hc'5]
  have r : ∀ m, upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) m ≠ 0 := by
    intro m
    refine upperAV2_ne_of hl hc hc' fun h ↦ hne ?_
    have e5 := q4_ev h 5
    have e6 := q4_ev h 6
    fin_cases m <;>
      simp [t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow, hl'0, hl'1,
        hl'2, -mul_eq_zero] at e5 e6
    all_goals first | linear_combination e5 | linear_combination -e5 | linear_combination e6
  obtain ⟨n01, n12, n23⟩ := lemma56_2 l l' e0 e0' c c' hl hc hc' hX
  obtain ⟨a1, a2, a3⟩ := n01 (r 0) (r 1)
  obtain ⟨b1, b2, b3⟩ := n12 (r 1) (r 2)
  obtain ⟨d1, d2, d3⟩ := n23 (r 2) (r 3)
  simp only [hc'4, hc'5, zero_mul, add_zero] at a1 a2 a3 b1 b2 b3
  exact ⟨a1, b2, a2, a3, by linear_combination d1 - a1⟩

/-- **The nine equations on `B₅`** (`λ₅ = λ′₅ = 0`, `c₄ = c₆ = c′₄ = c′₆ = 0`, `λ′₄c₅ ≠ 0`). -/
theorem nine_B5 [Infinite K] {l l' : Fin 4 → K} {e0 e0' : K} {c c' : Fin 6 → K}
    (hl0 : l 0 = 0) (hl1 : l 1 = 0) (hl : l ≠ 0) (hl'0 : l' 0 = 0) (hl'1 : l' 1 = 0)
    (hl3 : l 3 = 0) (hl'3 : l' 3 = 0) (hc3 : c 3 = 0) (hc5 : c 5 = 0) (hc'3 : c' 3 = 0)
    (hc'5 : c' 5 = 0) (hX : PairConsAll (linRule l e0 c) (linRule l' e0' c'))
    (hne : l' 2 * c 4 ≠ 0) :
    e0' = 0 ∧ c' 0 = 0 ∧ c' 1 = 0 ∧ c' 2 = 0 ∧ c' 4 * c 1 = 0 := by
  have hc : ∀ k, c k * lam6 l k = 0 := fun k ↦ by
    fin_cases k <;> simp [lam6, hl0, hl1, hl3, hc3, hc5]
  have hc' : ∀ k, c' k * lam6 l' k = 0 := fun k ↦ by
    fin_cases k <;> simp [lam6, hl'0, hl'1, hl'3, hc'3, hc'5]
  have r : ∀ m, upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) m ≠ 0 := by
    intro m
    refine upperAV2_ne_of hl hc hc' fun h ↦ hne ?_
    have e6 := q4_ev h 6
    have e7 := q4_ev h 7
    fin_cases m <;>
      simp [t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow, hl'0, hl'1,
        hl'3, -mul_eq_zero] at e6 e7
    all_goals first | linear_combination e6 | linear_combination -e6 | linear_combination e7
  obtain ⟨n01, n12, n23⟩ := lemma56_2 l l' e0 e0' c c' hl hc hc' hX
  obtain ⟨a1, a2, a3⟩ := n01 (r 0) (r 1)
  obtain ⟨b1, b2, b3⟩ := n12 (r 1) (r 2)
  obtain ⟨d1, d2, d3⟩ := n23 (r 2) (r 3)
  simp only [hc'3, hc'5, zero_mul, add_zero] at a1 a2 a3 d1 d2 d3
  exact ⟨a1, d2, a2, a3, by linear_combination b1 - a1⟩

/-- **The nine equations on `B₆`** (`λ₆ = λ′₆ = 0`, `c₄ = c₅ = c′₄ = c′₅ = 0`, `λ′₄c₆ ≠ 0`). -/
theorem nine_B6 [Infinite K] {l l' : Fin 4 → K} {e0 e0' : K} {c c' : Fin 6 → K}
    (hl0 : l 0 = 0) (hl1 : l 1 = 0) (hl : l ≠ 0) (hl'0 : l' 0 = 0) (hl'1 : l' 1 = 0)
    (hl3 : l 3 = -l 2) (hl'3 : l' 3 = -l' 2) (hc3 : c 3 = 0) (hc4 : c 4 = 0) (hc'3 : c' 3 = 0)
    (hc'4 : c' 4 = 0) (hX : PairConsAll (linRule l e0 c) (linRule l' e0' c'))
    (hne : l' 2 * c 5 ≠ 0) :
    e0' = 0 ∧ c' 0 = 0 ∧ c' 1 = 0 ∧ c' 2 = 0 ∧ c' 5 * c 0 = 0 := by
  have hc : ∀ k, c k * lam6 l k = 0 := fun k ↦ by
    fin_cases k <;> simp [lam6, hl0, hl1, hl3, hc3, hc4]
  have hc' : ∀ k, c' k * lam6 l' k = 0 := fun k ↦ by
    fin_cases k <;> simp [lam6, hl'0, hl'1, hl'3, hc'3, hc'4]
  have r : ∀ m, upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) m ≠ 0 := by
    intro m
    refine upperAV2_ne_of hl hc hc' fun h ↦ hne ?_
    have e8 := q4_ev h 8
    have e9 := q4_ev h 9
    fin_cases m <;>
      simp [t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow, hl'0, hl'1,
        hl'3, -mul_eq_zero] at e8 e9
    all_goals first | linear_combination e8 | linear_combination -e8 | linear_combination e9
  obtain ⟨n01, n12, n23⟩ := lemma56_2 l l' e0 e0' c c' hl hc hc' hX
  obtain ⟨a1, a2, a3⟩ := n01 (r 0) (r 1)
  obtain ⟨b1, b2, b3⟩ := n12 (r 1) (r 2)
  obtain ⟨d1, d2, d3⟩ := n23 (r 2) (r 3)
  simp only [hc'3, hc'4, zero_mul, add_zero] at b1 b2 b3 d1 d2 d3
  exact ⟨b1, b2, d3, b3, by linear_combination a1 - b1⟩

end

end IntegrableSystems.CubeType.O2ConjS1
