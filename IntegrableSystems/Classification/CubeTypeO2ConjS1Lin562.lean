module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Lin56
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48Pair

/-!
# S1 sub-case (B): Lemma 56.2, the nine equations of a pair of linear rules (O2F-80)

Jet tower `docs/conjectures/o2-jet-tower.md` §56, Lemma 56.2. A *linear rule* is
`linRule l e₀ c = λ(Δ; Δ′)·(X₇ − e₀X₀ − Σ_{v=1}^{6} c_v X_v)` (`c k` is `c_{k+1}`); it is multiaffine
when `c_v λ_v = 0` for every `v` (`lam6`). Its lower values are `η = e₀x + Σ c_v·(slot v)`, and the
top of a regular upper face `i` is `ζ_i = e′₀ξ_i + Σ c′_v·(slot v of up-i)`.

* `PairConsAll`: all six cleared top equalities (`crossPolyV2 … i j = 0` for all `i, j`).
  `PairCons` only has the pairs `(0, j)`; when face `0` is singular it says nothing about the
  other pairs, so Lemma 56.2 is stated with `PairConsAll`.
* **`lemma56_2`** (infinite field): for two adjacent regular upper faces (`upperAV2 … i ≠ 0`, i.e.
  `D_i ≢ 0`) the three equations of the paper hold:
  faces `(0,1)`: `e′₀ + c′₆c₁ = 0`, `c′₂ + c′₆c₄ = 0`, `c′₃ + c′₆c₅ = 0`;
  faces `(1,2)`: `e′₀ + c′₅c₂ = 0`, `c′₁ + c′₅c₄ = 0`, `c′₃ + c′₅c₆ = 0`;
  faces `(2,3)`: `e′₀ + c′₄c₃ = 0`, `c′₁ + c′₄c₅ = 0`, `c′₂ + c′₄c₆ = 0`.
  The convention was checked against the Python mirror of `crossPolyV2`
  (`scripts/cas/o2-conjS1/s18/cp2.py`): the tops agree with `ζ_i` exactly, and `ζ_i − ζ_j` has
  exactly these coefficients (no other convention needed beyond multiaffinity).

Not claimed: the list of singular cubes (second half of Lemma 56.2).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open Function MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

/-- `e₀v₀ + Σ_{v=1}^{6} c_v v_v`. -/
def linVal (e0 : R) (c : Fin 6 → R) (v : Fin 8 → R) : R :=
  e0 * v 0 + c 0 * v 1 + c 1 * v 2 + c 2 * v 3 + c 3 * v 4 + c 4 * v 5 + c 5 * v 6

theorem map_linVal {S : Type*} [CommRing S] (φ : R →+* S) (e0 : R) (c : Fin 6 → R) (v : Fin 8 → R) :
    φ (linVal e0 c v) = linVal (φ e0) (φ ∘ c) (φ ∘ v) := by
  simp [linVal]

theorem map_lowerVecVal0 {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 11 → R) (ℓ : Fin 4) :
    φ ∘ lowerVecVal z 0 ℓ = lowerVecVal (φ ∘ z) 0 ℓ := by
  funext j; fin_cases ℓ <;> fin_cases j <;> simp [lowerVecVal]

theorem map_t48upv {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 11 → R) (τ : Fin 4 → R)
    (i : Fin 4) : φ ∘ t48upv z τ i = t48upv (φ ∘ z) (φ ∘ τ) i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [t48upv, t48wv]

end Ring

variable {K : Type*} [Field K]

/-- The linear factor `X₇ − e₀X₀ − Σ c_v X_v`. -/
def linL56 (e0 : K) (c : Fin 6 → K) : MvPolynomial (Fin 8) K :=
  X 7 - C e0 * X 0 - (C (c 0) * X 1 + C (c 1) * X 2 + C (c 2) * X 3 + C (c 3) * X 4 +
    C (c 4) * X 5 + C (c 5) * X 6)

/-- A linear rule `λ·(X₇ − e₀X₀ − Σ c_v X_v)` (Lemma 56.1). -/
def linRule (l : Fin 4 → K) (e0 : K) (c : Fin 6 → K) : MvPolynomial (Fin 8) K :=
  lamLin l * linL56 e0 c

/-- All six cleared top equalities of a pair. -/
def PairConsAll (Plo Pup : MvPolynomial (Fin 8) K) : Prop :=
  ∀ i j, crossPolyV2 (tab Plo) (tab Pup) i j = 0

theorem evalP_linRule (l : Fin 4 → K) (e0 : K) (c : Fin 6 → K) (v : Fin 8 → K) :
    evalP (linRule l e0 c) v = t48linV l v * (v 7 - linVal e0 c v) := by
  simp only [evalP, linRule, linL56, lamLin, map_mul, map_sub, map_add, eval_X, eval_C, t48linV,
    linVal]
  ring

theorem multiAffine_linRule {l : Fin 4 → K} {e0 : K} {c : Fin 6 → K}
    (hc : ∀ k, c k * lam6 l k = 0) : MultiAffine (evalP (linRule l e0 c)) := by
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  have h3 := hc 3; have h4 := hc 4; have h5 := hc 5
  simp only [lam6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  intro f i y
  fin_cases i <;>
    simp only [evalP, linRule, linL56, lamLin, map_mul, map_sub, map_add, eval_X, eval_C,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [update_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    first
    | ring1
    | linear_combination (y - y ^ 2) * h0
    | linear_combination (y - y ^ 2) * h1
    | linear_combination (y - y ^ 2) * h2
    | linear_combination (y - y ^ 2) * h3
    | linear_combination (y - y ^ 2) * h4
    | linear_combination (y - y ^ 2) * h5
    | linear_combination (y ^ 2 - y) * h2
    | linear_combination (y ^ 2 - y) * h5

theorem linVal_update7 (e0 : K) (c : Fin 6 → K) (v : Fin 8 → K) (a : K) :
    linVal e0 c (update v 7 a) = linVal e0 c v := by
  simp [linVal, update]

theorem t48linV_update7' (l : Fin 4 → K) (v : Fin 8 → K) (a : K) :
    t48linV l (update v 7 a) = t48linV l v := by
  simp [t48linV, update]

theorem lowA_linRule (l : Fin 4 → K) (e0 : K) (c : Fin 6 → K) (z : Fin 11 → K) (ℓ : Fin 4) :
    lowA (evalP (linRule l e0 c)) z ℓ = t48linV l (lowerVecVal z 0 ℓ) := by
  have h1 : lowerVecVal z 1 ℓ = update (lowerVecVal z 0 ℓ) 7 1 := by
    funext j; fin_cases ℓ <;> fin_cases j <;> simp [lowerVecVal, update]
  have h0 : lowerVecVal z 0 ℓ 7 = 0 := by fin_cases ℓ <;> simp [lowerVecVal]
  rw [lowA, h1, evalP_linRule, evalP_linRule, t48linV_update7', linVal_update7, update_self, h0]
  ring

theorem lowB_linRule (l : Fin 4 → K) (e0 : K) (c : Fin 6 → K) (z : Fin 11 → K) (ℓ : Fin 4) :
    lowB (evalP (linRule l e0 c)) z ℓ =
      -(t48linV l (lowerVecVal z 0 ℓ) * linVal e0 c (lowerVecVal z 0 ℓ)) := by
  have h0 : lowerVecVal z 0 ℓ 7 = 0 := by fin_cases ℓ <;> simp [lowerVecVal]
  rw [lowB, evalP_linRule, h0]; ring

theorem upVec_linRule {l : Fin 4 → K} {e0 : K} {c : Fin 6 → K} (z : Fin 11 → K)
    (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0) (i : Fin 4) (a : K) :
    upVec (evalP (linRule l e0 c)) z i a =
      update (t48upv z (fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ)) i) 7 a := by
  have hs : ∀ ℓ, sTop (evalP (linRule l e0 c)) z ℓ = linVal e0 c (lowerVecVal z 0 ℓ) := fun ℓ ↦ by
    rw [sTop, lowB_linRule, lowA_linRule, neg_neg, mul_div_cancel_left₀ _ (hlin ℓ)]
  ext k
  fin_cases i <;> fin_cases k <;> simp [upVec, t48upv, t48wv, hs]

theorem t48upv_seven (z : Fin 11 → K) (τ : Fin 4 → K) (i : Fin 4) : t48upv z τ i 7 = 0 := by
  fin_cases i <;> rfl

/-- **The top relation at a point**: at a point with all lower slopes nonzero, the cleared pair
equation of faces `i`, `j` of two linear rules is `D_i D_j (ζ_j − ζ_i) = 0` (times the lower slopes). -/
theorem top_eq_of_pairConsAll {l l' : Fin 4 → K} {e0 e0' : K} {c c' : Fin 6 → K}
    (hc : ∀ k, c k * lam6 l k = 0) (hc' : ∀ k, c' k * lam6 l' k = 0)
    (hX : PairConsAll (linRule l e0 c) (linRule l' e0' c')) (z : Fin 11 → K)
    (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0) (i j : Fin 4)
    (hi : eval z (upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) i) ≠ 0)
    (hj : eval z (upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) j) ≠ 0) :
    linVal e0' c' (t48upv z (fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ)) i) =
      linVal e0' c' (t48upv z (fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ)) j) := by
  have hQl := multiAffine_linRule (e0 := e0) hc
  have hQu := multiAffine_linRule (e0 := e0') hc'
  have hlow : ∀ i k, lowA (evalP (linRule l e0 c)) z (upLow i k) ≠ 0 := fun i k ↦ by
    rw [lowA_linRule]; exact hlin _
  set τ : Fin 4 → K := fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ)
  have hA : ∀ m, eval z (upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) m) =
      dProd (evalP (linRule l e0 c)) z m * t48linV l' (t48upv z τ m) := fun m ↦ by
    have h := t48eval_upperAV2 (evalP (linRule l e0 c)) (evalP (linRule l' e0' c')) z m
    rw [upperAG2_eq hQl hQu z m (hlow m), upVec_linRule z hlin, upVec_linRule z hlin] at h
    rw [show tab (linRule l e0 c) = fun S ↦ evalP (linRule l e0 c) (boolVec S) from rfl,
      show tab (linRule l' e0' c') = fun S ↦ evalP (linRule l' e0' c') (boolVec S) from rfl, h]
    simp only [evalP_linRule, t48linV_update7', linVal_update7, update_self]
    ring
  have hli : t48linV l' (t48upv z τ i) ≠ 0 := fun h0 ↦ hi (by rw [hA, h0, mul_zero])
  have hlj : t48linV l' (t48upv z τ j) ≠ 0 := fun h0 ↦ hj (by rw [hA, h0, mul_zero])
  have h := eval_crossPolyV2_tab hQl hQu z i j (hlow i) (hlow j)
  rw [show (fun S ↦ evalP (linRule l e0 c) (boolVec S)) = tab (linRule l e0 c) from rfl,
    show (fun S ↦ evalP (linRule l' e0' c') (boolVec S)) = tab (linRule l' e0' c') from rfl,
    hX i j, map_zero] at h
  simp only [upVec_linRule z hlin, evalP_linRule, t48linV_update7', linVal_update7,
    update_self] at h
  have hd : ∀ m, dProd (evalP (linRule l e0 c)) z m ≠ 0 := fun m ↦ by
    have := hlow m 0; have := hlow m 1; have := hlow m 2
    simp only [dProd]; positivity
  have h2 := (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (hd i) (hd j))
  have h3 : t48linV l' (t48upv z τ i) * t48linV l' (t48upv z τ j) *
      (linVal e0' c' (t48upv z τ i) - linVal e0' c' (t48upv z τ j)) = 0 := by
    linear_combination -h2
  have := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hli hlj)
  exact sub_eq_zero.mp this

/-! ## Polynomial form -/

/-- The lower slope of lower face `ℓ` as a polynomial in the ten deviations. -/
def lowSlopeP (l : Fin 4 → K) (ℓ : Fin 4) : MvPolynomial (Fin 11) K :=
  t48linV (C ∘ l) (lowerVecVal X 0 ℓ)

theorem eval_lowSlopeP (l : Fin 4 → K) (ℓ : Fin 4) (z : Fin 11 → K) :
    eval z (lowSlopeP l ℓ) = t48linV l (lowerVecVal z 0 ℓ) := by
  rw [lowSlopeP, t48map_linV, map_lowerVecVal0]
  congr 1
  · funext k; simp
  · congr 1; funext k; simp

theorem lowSlopeP_ne_zero {l : Fin 4 → K} (hl : l ≠ 0) (ℓ : Fin 4) : lowSlopeP l ℓ ≠ 0 := by
  intro h0
  apply hl
  have e : ∀ z, t48linV l (lowerVecVal z 0 ℓ) = 0 := fun z ↦ by
    rw [← eval_lowSlopeP, h0, map_zero]
  funext k
  fin_cases ℓ <;> fin_cases k
  all_goals first
    | (have := e (Pi.single 1 1); simp [t48linV, lowerVecVal, Pi.single_apply] at this; simpa using this)
    | (have := e (Pi.single 2 1); simp [t48linV, lowerVecVal, Pi.single_apply] at this; simpa using this)
    | (have := e (Pi.single 3 1); simp [t48linV, lowerVecVal, Pi.single_apply] at this; simpa using this)
    | (have := e (Pi.single 5 1); simp [t48linV, lowerVecVal, Pi.single_apply] at this; simpa using this)
    | (have := e (Pi.single 6 1); simp [t48linV, lowerVecVal, Pi.single_apply] at this; simpa using this)
    | (have := e (Pi.single 7 1); simp [t48linV, lowerVecVal, Pi.single_apply] at this; simpa using this)
    | (have := e (Pi.single 8 1); simp [t48linV, lowerVecVal, Pi.single_apply] at this; simpa using this)
    | (have := e (Pi.single 9 1); simp [t48linV, lowerVecVal, Pi.single_apply] at this; simpa using this)
    | (have := e (Pi.single 10 1); simp [t48linV, lowerVecVal, Pi.single_apply] at this; simpa using this)

/-- The top of upper face `i` of a pair of linear rules, as a polynomial. -/
def topLinP (e0 e0' : K) (c c' : Fin 6 → K) (i : Fin 4) : MvPolynomial (Fin 11) K :=
  linVal (C e0') (C ∘ c') (t48upv X (fun ℓ ↦ linVal (C e0) (C ∘ c) (lowerVecVal X 0 ℓ)) i)

theorem eval_topLinP (e0 e0' : K) (c c' : Fin 6 → K) (i : Fin 4) (z : Fin 11 → K) :
    eval z (topLinP e0 e0' c c' i) =
      linVal e0' c' (t48upv z (fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ)) i) := by
  have e1 : (⇑(MvPolynomial.eval z) ∘ (X : Fin 11 → MvPolynomial (Fin 11) K)) = z := funext fun k ↦ by simp
  have e3 : ∀ d : Fin 6 → K, (⇑(MvPolynomial.eval z) ∘ (C ∘ d : Fin 6 → MvPolynomial (Fin 11) K)) = d :=
    fun d ↦ funext fun k ↦ eval_C _
  have e2 : (⇑(MvPolynomial.eval z) ∘ fun ℓ ↦ linVal (C e0) (C ∘ c) (lowerVecVal (X : Fin 11 → MvPolynomial (Fin 11) K) 0 ℓ)) =
      fun ℓ ↦ linVal e0 c (lowerVecVal z 0 ℓ) := by
    funext ℓ
    rw [comp_apply, map_linVal, map_lowerVecVal0, e1, e3, eval_C]
  rw [topLinP, map_linVal, map_t48upv, e1, e2, e3, eval_C]

/-- The tops of two regular upper faces agree as polynomials. -/
theorem topLinP_eq [Infinite K] {l l' : Fin 4 → K} {e0 e0' : K} {c c' : Fin 6 → K} (hl : l ≠ 0)
    (hc : ∀ k, c k * lam6 l k = 0) (hc' : ∀ k, c' k * lam6 l' k = 0)
    (hX : PairConsAll (linRule l e0 c) (linRule l' e0' c')) (i j : Fin 4)
    (hi : upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) i ≠ 0)
    (hj : upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) j ≠ 0) :
    topLinP e0 e0' c c' i = topLinP e0 e0' c c' j := by
  set g := upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) i *
    upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) j *
    (lowSlopeP l 0 * lowSlopeP l 1 * lowSlopeP l 2 * lowSlopeP l 3)
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero hi hj) (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (lowSlopeP_ne_zero hl 0) (lowSlopeP_ne_zero hl 1)) (lowSlopeP_ne_zero hl 2))
    (lowSlopeP_ne_zero hl 3))
  refine sub_eq_zero.mp (eq_zero_of_generic hg fun z hz ↦ ?_)
  simp only [g, map_mul] at hz
  have hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0 := by
    intro ℓ
    rw [← eval_lowSlopeP]
    fin_cases ℓ
    · exact fun h ↦ hz (by simp only [Fin.zero_eta] at h; rw [h]; ring)
    · exact fun h ↦ hz (by simp only [Fin.mk_one] at h; rw [h]; ring)
    · exact fun h ↦ hz (by rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl] at h; rw [h]; ring)
    · exact fun h ↦ hz (by rw [show ((⟨3, by norm_num⟩ : Fin 4)) = 3 from rfl] at h; rw [h]; ring)
  have hi' : eval z (upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) i) ≠ 0 :=
    fun h ↦ hz (by rw [h]; ring)
  have hj' : eval z (upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) j) ≠ 0 :=
    fun h ↦ hz (by rw [h]; ring)
  rw [map_sub, eval_topLinP, eval_topLinP, top_eq_of_pairConsAll hc hc' hX z hlin i j hi' hj', sub_self]

/-- **Lemma 56.2 (the nine equations)**. -/
def Lemma56_2 : Prop := ∀ (l l' : Fin 4 → K) (e0 e0' : K) (c c' : Fin 6 → K), l ≠ 0 →
  (∀ k, c k * lam6 l k = 0) → (∀ k, c' k * lam6 l' k = 0) →
  PairConsAll (linRule l e0 c) (linRule l' e0' c') →
  (upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) 0 ≠ 0 →
    upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) 1 ≠ 0 →
    e0' + c' 5 * c 0 = 0 ∧ c' 1 + c' 5 * c 3 = 0 ∧ c' 2 + c' 5 * c 4 = 0) ∧
  (upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) 1 ≠ 0 →
    upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) 2 ≠ 0 →
    e0' + c' 4 * c 1 = 0 ∧ c' 0 + c' 4 * c 3 = 0 ∧ c' 2 + c' 4 * c 5 = 0) ∧
  (upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) 2 ≠ 0 →
    upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) 3 ≠ 0 →
    e0' + c' 3 * c 2 = 0 ∧ c' 0 + c' 3 * c 4 = 0 ∧ c' 1 + c' 3 * c 5 = 0)

theorem lemma56_2 [Infinite K] : Lemma56_2 (K := K) := by
  intro l l' e0 e0' c c' hl hc hc' hX
  have coef : ∀ i j, upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) i ≠ 0 →
      upperAV2 (tab (linRule l e0 c)) (tab (linRule l' e0' c')) j ≠ 0 → ∀ k : Fin 11,
      linVal e0' c' (t48upv (Pi.single k 1) (fun ℓ ↦ linVal e0 c (lowerVecVal (Pi.single k 1) 0 ℓ)) i) =
      linVal e0' c' (t48upv (Pi.single k 1) (fun ℓ ↦ linVal e0 c (lowerVecVal (Pi.single k 1) 0 ℓ)) j) :=
    fun i j hi hj k ↦ by
      rw [← eval_topLinP, ← eval_topLinP, topLinP_eq hl hc hc' hX i j hi hj]
  refine ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩
  · have e1 := coef 0 1 hi hj 1
    have e6 := coef 0 1 hi hj 6
    have e7 := coef 0 1 hi hj 7
    simp [linVal, t48upv, t48wv, lowerVecVal, upLow, Pi.single_apply] at e1 e6 e7
    exact ⟨by linear_combination e1, by linear_combination e6, by linear_combination e7⟩
  · have e1 := coef 1 2 hi hj 2
    have e6 := coef 1 2 hi hj 5
    have e7 := coef 1 2 hi hj 9
    simp [linVal, t48upv, t48wv, lowerVecVal, upLow, Pi.single_apply] at e1 e6 e7
    exact ⟨by linear_combination e1, by linear_combination e6, by linear_combination e7⟩
  · have e1 := coef 2 3 hi hj 3
    have e6 := coef 2 3 hi hj 6
    have e7 := coef 2 3 hi hj 8
    simp [linVal, t48upv, t48wv, lowerVecVal, upLow, Pi.single_apply] at e1 e6 e7
    exact ⟨by linear_combination e1, by linear_combination e6, by linear_combination e7⟩

end

end IntegrableSystems.CubeType.O2ConjS1
