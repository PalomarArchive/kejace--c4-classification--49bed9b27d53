module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin562

/-!
# S1.6, case (L): regular upper cubes of a pair of linear rules (second half of Lemma 56.2;
O2F-81, lane L50)

Jet tower `docs/conjectures/o2-jet-tower.md` §56, Lemma 56.2 (which supports give singular upper
cubes). For a pair of linear rules `linRule l e₀ c`, `linRule l′ e₀′ c′` the cleared upper slope
`upperAV2 … i` of upper face `i` is `D_i = λ′(v^i)` times the three lower slopes (`dProd`), where `v^i`
is the vector of values of the upper face (the lower values `η = linVal e₀ c (lower face)`).

* `upDv l′ e₀ c i z = λ′(v^i)` at the deviations `z`.
* **`upperAV2_ne_zero_of_upDv`**: `D_i(z₀) ≠ 0` at one `z₀` gives `upperAV2 … i ≠ 0`.
* The singular faces, by the coefficients of the linear form `D_i` (`L_w = lam6 l′ (w − 1)`,
  `c_w = c (w − 1)`):
  - `sing_v1`: support `{1, s}`, `c₁ ≠ 0`, `L₁ = 0`: face 2 or 3 singular gives `L₆ = 0`, `L₃ = L₄c₆`;
  - `sing_v3`: support `{3, s}`, `c₃ ≠ 0`, `L₃ = 0`: face 0 or 1 singular gives `L₄ = 0`, `L₁ = L₆c₄`;
  - `sing_v2`: support `{2, s}`, `c₂ ≠ 0`, `L₂ = 0`: faces `0` or `1` and `2` or `3` are never both
    singular;
  - `sing_s4`, `sing_s5`, `sing_s6`: level-one part zero, support `{s}`: face 1 or 2 singular gives
    `L₃ = L₄ = 0`, `L₁ = L₆c₄` (`s = 4`), is impossible (`s = 5`), gives `L₁ = L₆ = 0`, `L₃ = L₄c₆`
    (`s = 6`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-- `D_i = λ′(v^i)` of upper face `i` of a pair of linear rules, at the deviations `z`. -/
def upDv (l' : Fin 4 → K) (e0 : K) (c : Fin 6 → K) (i : Fin 4) (z : Fin 11 → K) : K :=
  t48linV l' (t48upv z (fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ)) i)

/-- `D_i` as a polynomial in the deviations. -/
def upDvP (l' : Fin 4 → K) (e0 : K) (c : Fin 6 → K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  t48linV (C ∘ l') (t48upv X (fun ℓ ↦ linVal (C e0) (C ∘ c) (lowerVecVal X 0 ℓ)) i)

theorem eval_upDvP (l' : Fin 4 → K) (e0 : K) (c : Fin 6 → K) (i : Fin 4) (z : Fin 11 → K) :
    eval z (upDvP l' e0 c i) = upDv l' e0 c i z := by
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
  rw [upDvP, t48map_linV, map_t48upv, e1, e2, e3, upDv]

/-- **A regular upper face**: `D_i(z₀) ≠ 0` at one point gives `upperAV2 … i ≠ 0`. -/
theorem upperAV2_ne_zero_of_upDv [Infinite K] {l l' : Fin 4 → K} {e0 e0' : K} {c c' : Fin 6 → K}
    (hl : l ≠ 0) (hc : ∀ k, c k * lam6 l k = 0) (hc' : ∀ k, c' k * lam6 l' k = 0) (i : Fin 4)
    (z₀ : Fin 11 → K) (hz : upDv l' e0 c i z₀ ≠ 0) :
    upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) i ≠ 0 := by
  intro h0
  have hQl := multiAffine_linRule (e0 := e0) hc
  have hQu := multiAffine_linRule (e0 := e0') hc'
  apply hz
  rw [← eval_upDvP]
  have hP : upDvP l' e0 c i = 0 := by
    refine eq_zero_of_generic (g := lowSlopeP l 0 * lowSlopeP l 1 * lowSlopeP l 2 * lowSlopeP l 3)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (lowSlopeP_ne_zero hl 0) (lowSlopeP_ne_zero hl 1))
        (lowSlopeP_ne_zero hl 2)) (lowSlopeP_ne_zero hl 3)) fun z hz ↦ ?_
    simp only [map_mul] at hz
    have hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0 := by
      intro ℓ
      rw [← eval_lowSlopeP]
      fin_cases ℓ
      · exact fun h ↦ hz (by simp only [Fin.zero_eta] at h; rw [h]; ring)
      · exact fun h ↦ hz (by simp only [Fin.mk_one] at h; rw [h]; ring)
      · exact fun h ↦ hz (by rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl] at h; rw [h]; ring)
      · exact fun h ↦ hz (by rw [show ((⟨3, by norm_num⟩ : Fin 4)) = 3 from rfl] at h; rw [h]; ring)
    have hlow : ∀ i k, lowA (evalP (linRule l e0 c)) z (upLow i k) ≠ 0 := fun i k ↦ by
      rw [lowA_linRule]; exact hlin _
    have h := t48eval_upperAV2 (evalP (linRule l e0 c)) (evalP (linRule l' e0' c')) z i
    rw [upperAG2_eq hQl hQu z i (hlow i), upVec_linRule z hlin, upVec_linRule z hlin] at h
    have h0' : upperAV2 (fun S ↦ evalP (linRule l e0 c) (boolVec S))
        (fun S ↦ evalP (linRule l' e0' c') (boolVec S)) i = 0 := h0
    rw [h0', map_zero] at h
    simp only [evalP_linRule, t48linV_update7', linVal_update7, update_self] at h
    have hd : dProd (evalP (linRule l e0 c)) z i ≠ 0 := by
      have := hlow i 0; have := hlow i 1; have := hlow i 2
      simp only [dProd]; positivity
    rw [eval_upDvP, upDv]
    have h' : dProd (evalP (linRule l e0 c)) z i *
        t48linV l' (t48upv z (fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ)) i) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp h').resolve_left hd
  rw [hP, map_zero]

/-! ## Singular upper faces -/

section Sing

variable {m : Fin 4 → K} {e0 : K} {c : Fin 6 → K}

/-- The coefficient of `z_k` in `D_i`. -/
private theorem s16lb_coef {i : Fin 4} (hs : ∀ k, upDv m e0 c i (Pi.single k 1) = 0) (k : Fin 11) :
    upDv m e0 c i (Pi.single k 1) = 0 := hs k

/-- Support `{1, s}`, `c₁ ≠ 0`, `L₁ = 0`: face 2 or 3 singular gives `L₆ = 0` and `L₃ = L₄c₆`. -/
theorem sing_v1 (hc0 : c 0 ≠ 0) (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hL : m 0 = 0) {i : Fin 4}
    (hi : i = 2 ∨ i = 3) (hs : ∀ k, upDv m e0 c i (Pi.single k 1) = 0) :
    m 2 + m 3 = 0 ∧ -m 0 - m 1 = m 2 * c 5 := by
  have a := hs 1; have b := hs 10
  rcases hi with rfl | rfl <;>
    simp [upDv, t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow, hc1, hc2, hL]
      at a b <;>
    refine ⟨?_, by linear_combination b - hL⟩ <;>
    exact (mul_eq_zero.mp (show (m 2 + m 3) * c 0 = 0 by linear_combination a)).resolve_right hc0

local macro "dvsimp" h:ident* : tactic =>
  `(tactic| simp [upDv, t48linV, t48upv, t48wv, linVal, lowerVecVal, upLow] at $h*)

/-- Support `{3, s}`, `c₃ ≠ 0`, `L₃ = 0`: face 0 or 1 singular gives `L₄ = 0` and `L₁ = L₆c₄`. -/
theorem sing_v3 (hc2 : c 2 ≠ 0) (hL : -m 0 - m 1 = 0) {i : Fin 4}
    (hi : i = 0 ∨ i = 1) (hs : ∀ k, upDv m e0 c i (Pi.single k 1) = 0) :
    m 2 = 0 ∧ m 0 = (-m 2 - m 3) * c 3 := by
  have a := hs 4; have b := hs 5
  rcases hi with rfl | rfl <;> dvsimp a b <;> grind

/-- Support `{2, s}`, `c₂ ≠ 0`, `L₂ = 0`: a singular face among `0, 1` and one among `2, 3` force
`λ′ = 0`. -/
theorem sing_v2 (hc1 : c 1 ≠ 0) (hc0 : c 0 = 0) (hc2 : c 2 = 0) (hL : m 1 = 0) (hm : m ≠ 0)
    {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hs : ∀ k, upDv m e0 c i (Pi.single k 1) = 0) (ht : ∀ k, upDv m e0 c j (Pi.single k 1) = 0) :
    False := by
  apply hm
  have a := hs 2; have b := hs 5; have d := ht 3
  have h23 : m 2 = 0 ∧ m 3 = 0 := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> dvsimp a d <;> grind
  rcases hi with rfl | rfl <;> dvsimp b <;>
    funext k <;> fin_cases k <;> simp <;> grind

/-- Support `{4}`, `L₄ = 0`: face 1 or 2 singular gives `L₃ = 0` and
`L₁ = L₆c₄`. -/
theorem sing_s4 (hL : m 2 = 0) {i : Fin 4} (hi : i = 1 ∨ i = 2)
    (hs : ∀ k, upDv m e0 c i (Pi.single k 1) = 0) :
    -m 0 - m 1 = 0 ∧ m 0 = (-m 2 - m 3) * c 3 := by
  have a := hs 5; have b := hs 6; have d := hs 8; have e := hs 10
  rcases hi with rfl | rfl <;> dvsimp a b d e <;>
    grind

/-- Support `{5}`: faces 1 and 2 are regular (if `λ′ ≠ 0`). -/
theorem sing_s5 (hc3 : c 3 = 0) (hc4 : c 4 ≠ 0)
    (hc5 : c 5 = 0) (hL : m 3 = 0) (hm : m ≠ 0) {i : Fin 4} (hi : i = 1 ∨ i = 2)
    (hs : ∀ k, upDv m e0 c i (Pi.single k 1) = 0) : False := by
  apply hm
  have a := hs 5; have b := hs 6; have d := hs 8; have e := hs 9; have f := hs 10
  rcases hi with rfl | rfl <;> dvsimp a b d e f <;>
    funext k <;> fin_cases k <;> simp <;> grind

/-- Support `{6}` (`c₄ = c₅ = 0`), `L₆ = 0`: face 1 or 2 singular gives `L₁ = 0` and `L₃ = L₄c₆`. -/
theorem sing_s6 (hc3 : c 3 = 0) (hc4 : c 4 = 0) (hL : m 2 + m 3 = 0) {i : Fin 4} (hi : i = 1 ∨ i = 2)
    (hs : ∀ k, upDv m e0 c i (Pi.single k 1) = 0) :
    m 0 = 0 ∧ -m 0 - m 1 = m 2 * c 5 := by
  have a := hs 5; have b := hs 6; have d := hs 9; have e := hs 10
  rcases hi with rfl | rfl <;> dvsimp a b d e <;>
    grind

end Sing

end

end IntegrableSystems.CubeType.O2ConjS1
