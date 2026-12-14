module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48

/-!
# S1: the pair relations of two `bRule`s at a point (O2F-73)

Infrastructure for §48 of the jet tower: the cleared equality of two upper tops of a consistent
pair of §40 rules, at a point of any field over which the coefficients live.

* `t48linV`, `t48SV`: a rule `bRule l e κ` is `X₇ · t48linV l X − t48SV l e κ X` (`t48evalP_bRule`).
* `t48allPairs`: `PairCons` (the six pairs `(0, j)`) gives all pairs `(i, j)` when all twelve
  coefficients are nonzero (`upperAV2 … 0 ≠ 0` by one rational point).
* `t48pairRel`: at a point `z` of a field with all four lower slopes nonzero and the lower tops given
  by `τ`, `SV'(u_i) linV'(u_j) = SV'(u_j) linV'(u_i)` for the upper data `u_i = t48upv z τ i`.
* `t48pairRel_map`: the same for the rules with coefficients mapped by a ring hom `K →+* F`.

Theorem 48.2 itself: `CubeTypeO2ConjS1Thm48Proof`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

/-- `λ(Δ; Δ′)` at a vertex vector. -/
def t48linV (l : Fin 4 → R) (v : Fin 8 → R) : R :=
  l 0 * (v 1 - v 3) + l 1 * (v 2 - v 3) + l 2 * (v 4 - v 6) + l 3 * (v 5 - v 6)

/-- The numerator of the solved value: `bRule = X₇ · t48linV − t48SV`. -/
def t48SV (l : Fin 4 → R) (e : Fin 3 → R) (κ : Fin 2 → Fin 2 → R) (v : Fin 8 → R) : R :=
  (e 0 * v 0 + e 1 * v 3 + e 2 * v 6) * t48linV l v + e 1 * (l 0 + l 1) * (v 1 - v 3) * (v 2 - v 3)
    + e 2 * (l 2 + l 3) * (v 4 - v 6) * (v 5 - v 6)
    - (κ 0 0 * (v 1 - v 3) * (v 4 - v 6) + κ 0 1 * (v 1 - v 3) * (v 5 - v 6)
      + κ 1 0 * (v 2 - v 3) * (v 4 - v 6) + κ 1 1 * (v 2 - v 3) * (v 5 - v 6))

/-- The first four entries of upper face `i` (`ξ_i`, and `ξ_{ij}`). -/
def t48wv (z : Fin 11 → R) (i : Fin 4) : Fin 4 → R :=
  ![z ((![1, 2, 3, 4] : Fin 4 → Fin 11) i), z ((![5, 5, 6, 7] : Fin 4 → Fin 11) i),
    z ((![6, 8, 8, 9] : Fin 4 → Fin 11) i), z ((![7, 9, 10, 10] : Fin 4 → Fin 11) i)]

/-- The upper data of face `i`, with lower tops `τ` and last entry `0`. -/
def t48upv (z : Fin 11 → R) (τ : Fin 4 → R) (i : Fin 4) : Fin 8 → R :=
  ![t48wv z i 0, t48wv z i 1, t48wv z i 2, t48wv z i 3, τ (upLow i 0), τ (upLow i 1), τ (upLow i 2), 0]

theorem t48map_linV {S : Type*} [CommRing S] (φ : R →+* S) (l : Fin 4 → R) (v : Fin 8 → R) :
    φ (t48linV l v) = t48linV (φ ∘ l) (φ ∘ v) := by
  simp [t48linV]

theorem t48map_SV {S : Type*} [CommRing S] (φ : R →+* S) (l : Fin 4 → R) (e : Fin 3 → R)
    (κ : Fin 2 → Fin 2 → R) (v : Fin 8 → R) :
    φ (t48SV l e κ v) = t48SV (φ ∘ l) (φ ∘ e) (fun a b ↦ φ (κ a b)) (φ ∘ v) := by
  simp [t48SV, t48linV]

end Ring

variable {K : Type*} [Field K]

theorem t48evalP_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (v : Fin 8 → K) :
    evalP (bRule l e κ) v = v 7 * t48linV l v - t48SV l e κ v := by
  simp [evalP, bRule, t48linV, t48SV]; ring

theorem t48linV_update7 (l : Fin 4 → K) (v : Fin 8 → K) (c : K) : t48linV l (update v 7 c) = t48linV l v := by
  simp [t48linV, update]

theorem t48SV_update7 (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (v : Fin 8 → K) (c : K) :
    t48SV l e κ (update v 7 c) = t48SV l e κ v := by
  simp [t48SV, t48linV, update]

theorem t48lowA_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (z : Fin 11 → K)
    (ℓ : Fin 4) : lowA (evalP (bRule l e κ)) z ℓ = t48linV l (lowerVecVal z 0 ℓ) := by
  rw [lowA, t48evalP_bRule, t48evalP_bRule, ← lowerVecVal_update2 z 0 1, t48linV_update7, t48SV_update7]
  fin_cases ℓ <;> simp [lowerVecVal]

theorem t48lowB_bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) (z : Fin 11 → K)
    (ℓ : Fin 4) : lowB (evalP (bRule l e κ)) z ℓ = -t48SV l e κ (lowerVecVal z 0 ℓ) := by
  rw [lowB, t48evalP_bRule]
  fin_cases ℓ <;> simp [lowerVecVal]

/-! ## All pairs -/

theorem t48eval_upperAV2 (Qlo Qup : (Fin 8 → K) → K) (z : Fin 11 → K) (i : Fin 4) :
    MvPolynomial.eval z (upperAV2 (fun S ↦ Qlo (boolVec S)) (fun S ↦ Qup (boolVec S)) i) =
      upperAG2 (homog (A := K) Qlo) (homog (A := K) Qup) z 1 i := by
  have hB : ∀ ℓ, MvPolynomial.eval z (lowerB Qlo ℓ) = lowerBG (homog (A := K) Qlo) z 1 ℓ := fun ℓ ↦ by
    rw [lowerB, eval_homog, lowerBG]
    congr 1 <;> fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec, lowerVecVal]
  have hA : ∀ ℓ, MvPolynomial.eval z (lowerA Qlo ℓ) = lowerAG (homog (A := K) Qlo) z 1 ℓ := fun ℓ ↦ by
    rw [lowerA, map_sub, eval_homog, hB, lowerBG, lowerAG]
    have h := homog_update_seven Qlo (lowerVecVal z 1 ℓ) (lowerVecVal (1 : Fin 11 → K) 1 ℓ) 1 0
    simp only [lowerVecVal_update2] at h
    rw [h, show (fun j ↦ MvPolynomial.eval z (lowerVec (1 : MvPolynomial (Fin 11) K) ℓ j)) =
        lowerVecVal z 1 ℓ by fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVec, lowerVecVal],
      show (fun j ↦ MvPolynomial.eval z ((1 : Fin 8 → MvPolynomial (Fin 11) K) j)) =
        lowerVecVal (1 : Fin 11 → K) 1 ℓ by
          fin_cases ℓ <;> ext j <;> fin_cases j <;> simp [lowerVecVal]]
    ring
  show MvPolynomial.eval z (homog Qup (upperN Qlo 1 i) (upperD Qlo 0 i)) = _
  rw [eval_homog, upperAG2]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperN, upperD, upperNG, upperDG, hB, hA]

/-- With all twelve coefficients nonzero, the six pairs `(0, j)` give all pairs. -/
theorem t48allPairs {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (hl : ∀ v, lam6 l v ≠ 0) (hl' : ∀ v, lam6 l' v ≠ 0)
    (h : PairCons (bRule l e κ) (bRule l' e' κ')) (i j : Fin 4) :
    crossPolyV2 (tab (bRule l e κ)) (tab (bRule l' e' κ')) i j = 0 := by
  set Vl := tab (bRule l e κ)
  set Vu := tab (bRule l' e' κ')
  -- `upperAV2 … 0 ≠ 0`, by the point `ξ₁₂ = ξ₃₄ = 1`.
  have hA0 : upperAV2 Vl Vu 0 ≠ 0 := by
    intro h0
    set z : Fin 11 → K := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
    have hQl := multiAffine_bRule l e κ
    have hQu := multiAffine_bRule l' e' κ'
    have hz := congrArg (MvPolynomial.eval z) h0
    rw [map_zero] at hz
    have hlow : ∀ k, lowA (evalP (bRule l e κ)) z (upLow 0 k) ≠ 0 := by
      have h3 := hl 3; have h5 := hl 5
      intro k; rw [t48lowA_bRule]
      fin_cases k <;> simp_all [lam6, upLow, lowerVecVal, t48linV, z] <;>
        (intro hh; exact h5 (by linear_combination hh))
    have := t48eval_upperAV2 (evalP (bRule l e κ)) (evalP (bRule l' e' κ')) z 0
    rw [show (fun S ↦ evalP (bRule l e κ) (boolVec S)) = Vl from rfl,
      show (fun S ↦ evalP (bRule l' e' κ') (boolVec S)) = Vu from rfl, hz,
      upperAG2_eq hQl hQu z 0 hlow] at this
    have hd : dProd (evalP (bRule l e κ)) z 0 ≠ 0 := by
      have := hlow 0; have := hlow 1; have := hlow 2
      simp only [dProd]; positivity
    have h0' := hl' 0
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact hd h1
    · apply h0'
      simp only [t48evalP_bRule, upVec, sTop, t48lowB_bRule, t48lowA_bRule] at h1
      simp [lam6, t48linV, t48SV, upLow, lowerVecVal, z] at h1 ⊢
      linear_combination h1
  have key : upperAV2 Vl Vu 0 * crossPolyV2 Vl Vu i j =
      upperAV2 Vl Vu i * crossPolyV2 Vl Vu 0 j - upperAV2 Vl Vu j * crossPolyV2 Vl Vu 0 i := by
    simp only [crossPolyV2]; ring
  rw [h j, h i, mul_zero, mul_zero, sub_zero] at key
  exact (mul_eq_zero.mp key).resolve_left hA0

/-! ## The pair relation at a point -/

theorem t48upVec_eq {l : Fin 4 → K} {e : Fin 3 → K} {κ : Fin 2 → Fin 2 → K} (z : Fin 11 → K)
    (τ : Fin 4 → K) (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0)
    (hτ : ∀ ℓ, t48SV l e κ (lowerVecVal z 0 ℓ) = τ ℓ * t48linV l (lowerVecVal z 0 ℓ)) (i : Fin 4) (c : K) :
    upVec (evalP (bRule l e κ)) z i c = update (t48upv z τ i) 7 c := by
  have hs : ∀ ℓ, sTop (evalP (bRule l e κ)) z ℓ = τ ℓ := fun ℓ ↦ by
    rw [sTop, t48lowB_bRule, t48lowA_bRule, hτ, neg_neg, mul_div_cancel_right₀ _ (hlin ℓ)]
  ext k
  fin_cases i <;> fin_cases k <;> simp [upVec, t48upv, t48wv, hs]

/-- **The pair relation**: at a point with all lower slopes nonzero and lower tops `τ`, the upper
tops of faces `i` and `j` agree in cleared form. -/
theorem t48pairRel {l l' : Fin 4 → K} {e e' : Fin 3 → K} {κ κ' : Fin 2 → Fin 2 → K}
    (hX : ∀ i j, crossPolyV2 (tab (bRule l e κ)) (tab (bRule l' e' κ')) i j = 0)
    (z : Fin 11 → K) (τ : Fin 4 → K) (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0)
    (hτ : ∀ ℓ, t48SV l e κ (lowerVecVal z 0 ℓ) = τ ℓ * t48linV l (lowerVecVal z 0 ℓ)) (i j : Fin 4) :
    t48SV l' e' κ' (t48upv z τ i) * t48linV l' (t48upv z τ j) = t48SV l' e' κ' (t48upv z τ j) * t48linV l' (t48upv z τ i) := by
  have hQl := multiAffine_bRule l e κ
  have hQu := multiAffine_bRule l' e' κ'
  have hlow : ∀ i k, lowA (evalP (bRule l e κ)) z (upLow i k) ≠ 0 := fun i k ↦ by
    rw [t48lowA_bRule]; exact hlin _
  have h := eval_crossPolyV2_tab hQl hQu z i j (hlow i) (hlow j)
  rw [show (fun S ↦ evalP (bRule l e κ) (boolVec S)) = tab (bRule l e κ) from rfl,
    show (fun S ↦ evalP (bRule l' e' κ') (boolVec S)) = tab (bRule l' e' κ') from rfl, hX,
    t48upVec_eq z τ hlin hτ, t48upVec_eq z τ hlin hτ, t48upVec_eq z τ hlin hτ, t48upVec_eq z τ hlin hτ] at h
  simp only [t48evalP_bRule, t48linV_update7, t48SV_update7, update_self] at h
  have hd : ∀ i, dProd (evalP (bRule l e κ)) z i ≠ 0 := fun i ↦ by
    have := hlow i 0; have := hlow i 1; have := hlow i 2
    simp only [dProd]; positivity
  have := (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (hd i) (hd j))
  linear_combination -this

/-! ## Change of coefficient field -/

theorem t48tab_map {F : Type*} [Field F] (f : K →+* F) (l : Fin 4 → K) (e : Fin 3 → K)
    (κ : Fin 2 → Fin 2 → K) :
    tab (bRule (f ∘ l) (f ∘ e) (fun a b ↦ f (κ a b))) = f ∘ tab (bRule l e κ) := by
  ext S
  have hb : (boolVec S : Fin 8 → F) = f ∘ boolVec S := by
    ext j; simp only [boolVec, comp_apply]; split_ifs <;> simp
  simp only [tab, comp_apply]
  rw [hb]
  simp [bRule]

/-- `t48pairRel` for the rules with coefficients mapped into a field `F`. -/
theorem t48pairRel_map {F : Type*} [Field F] (f : K →+* F) {l l' : Fin 4 → K} {e e' : Fin 3 → K}
    {κ κ' : Fin 2 → Fin 2 → K} (hl : ∀ v, lam6 l v ≠ 0) (hl' : ∀ v, lam6 l' v ≠ 0)
    (h : PairCons (bRule l e κ) (bRule l' e' κ'))
    (z : Fin 11 → F) (τ : Fin 4 → F)
    (hlin : ∀ ℓ, t48linV (f ∘ l) (lowerVecVal z 0 ℓ) ≠ 0)
    (hτ : ∀ ℓ, t48SV (f ∘ l) (f ∘ e) (fun a b ↦ f (κ a b)) (lowerVecVal z 0 ℓ) =
      τ ℓ * t48linV (f ∘ l) (lowerVecVal z 0 ℓ)) (i j : Fin 4) :
    t48SV (f ∘ l') (f ∘ e') (fun a b ↦ f (κ' a b)) (t48upv z τ i) * t48linV (f ∘ l') (t48upv z τ j) =
      t48SV (f ∘ l') (f ∘ e') (fun a b ↦ f (κ' a b)) (t48upv z τ j) * t48linV (f ∘ l') (t48upv z τ i) := by
  refine t48pairRel (fun i j ↦ ?_) z τ hlin hτ i j
  rw [t48tab_map, t48tab_map, ← map_crossPolyV2, t48allPairs hl hl' h, map_zero]

end

end IntegrableSystems.CubeType.O2ConjS1
