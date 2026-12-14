module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Pair2
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48

/-!
# S1: Corollary 47.4, the constant-exit pair (O2F-78, partial)

Tickets `docs/formalization/o2-conjS-tickets.md` §7 (O2F-78, O2F-79); jet tower
`docs/conjectures/o2-jet-tower.md` §47.

Downstream (Theorem 49.1, Theorem 57.1 (U), `Thm57UK`) only uses the pointwise statement `Cor47_4`:
a consistent second pair with `(λ₄, λ₅) ≠ 0`, `λ′ ≠ 0`, `(λ₁, λ₂) ≠ 0` has `κ̃ = 0` or `κ = 0`. The
exceptional varieties of Theorems 47.2, 47.3 are not needed for it and are not formalized.

* `c47N`, `c47L`: the cleared values `D_i·C₀(up-i)` and `D_i·λ′(up-i)` of upper face `i` at a point
  `z` (lower tops `η = −K/λ` inserted, `D_i` the product of the three entering lower slopes);
  `c47E` the cleared pair expression of faces `0`, `j`.
* `c47E_eq_zero_of_good`: `SecondPairCons` gives `c47E = 0` at every point with nonzero lower slopes
  (evaluation of `crossPolV2` through `upperBG2_eq`, `upperAG2_eq`).
* **`c47E_eq_zero`** (`[Infinite K]`, `l ≠ 0`): the same identity at **every** point `z`, with no
  regularity hypothesis (density: the product of the lower slopes is a nonzero polynomial).
  This replaces the dominance step of §47 ("a nonzero `5 × 5` Jacobian minor makes
  `C₀ ∘ map ≡ 0` force `C₀ ≡ 0`"): the pair equations become polynomial identities in the
  coefficients at any chosen point, linear in `κ̃`.
* `Cor47_4`: **named Prop**, the exact statement of Corollary 47.4. Not proved here.

Not claimed: `Cor47_4`. Computations behind the route (sparse points where `c47E` factors into
linear forms, decision trees, the orbits `O1`, `O2`): `scripts/cas/o2-conjS1/cor47/`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

/-- `λ(Δ; Δ′)` at a vertex vector (local copy). -/
def c47lin (l : Fin 4 → R) (v : Fin 8 → R) : R :=
  l 0 * (v 1 - v 3) + l 1 * (v 2 - v 3) + l 2 * (v 4 - v 6) + l 3 * (v 5 - v 6)

/-- `−K(Δ; Δ′)` at a vertex vector: the numerator of the solved lower top `η = −K/λ`. -/
def c47num (κ : Fin 2 → Fin 2 → R) (v : Fin 8 → R) : R :=
  -(κ 0 0 * (v 1 - v 3) * (v 4 - v 6) + κ 0 1 * (v 1 - v 3) * (v 5 - v 6)
    + κ 1 0 * (v 2 - v 3) * (v 4 - v 6) + κ 1 1 * (v 2 - v 3) * (v 5 - v 6))

/-- Level-one differences `Δ^up` of upper face `i`. -/
def c47D1 (z : Fin 11 → R) (i : Fin 4) : R :=
  z ((![5, 5, 6, 7] : Fin 4 → Fin 11) i) - z ((![7, 9, 10, 10] : Fin 4 → Fin 11) i)

def c47D2 (z : Fin 11 → R) (i : Fin 4) : R :=
  z ((![6, 8, 8, 9] : Fin 4 → Fin 11) i) - z ((![7, 9, 10, 10] : Fin 4 → Fin 11) i)

/-- Numerator (`x`) and slope (`e`) of the lower top entering slot `q` of upper face `i`. -/
def c47x (κ : Fin 2 → Fin 2 → R) (z : Fin 11 → R) (i : Fin 4) (q : Fin 3) : R :=
  c47num κ (lowerVecVal z 0 (upLow i q))

def c47e (l : Fin 4 → R) (z : Fin 11 → R) (i : Fin 4) (q : Fin 3) : R :=
  c47lin l (lowerVecVal z 0 (upLow i q))

/-- **Cleared `C₀` at upper face `i`**: `D_i · C₀(up-i)`. -/
def c47N (l : Fin 4 → R) (κ κt : Fin 2 → Fin 2 → R) (z : Fin 11 → R) (i : Fin 4) : R :=
  (κt 0 0 * c47D1 z i + κt 1 0 * c47D2 z i) * c47x κ z i 1 *
      (c47x κ z i 0 * c47e l z i 2 - c47x κ z i 2 * c47e l z i 0) +
    (κt 0 1 * c47D1 z i + κt 1 1 * c47D2 z i) * c47x κ z i 0 *
      (c47x κ z i 1 * c47e l z i 2 - c47x κ z i 2 * c47e l z i 1)

/-- **Cleared `λ′` at upper face `i`**: `D_i · λ′(up-i)`. -/
def c47L (l : Fin 4 → R) (κ : Fin 2 → Fin 2 → R) (l' : Fin 4 → R) (z : Fin 11 → R) (i : Fin 4) : R :=
  (l' 0 * c47D1 z i + l' 1 * c47D2 z i) * c47e l z i 0 * c47e l z i 1 * c47e l z i 2 +
    l' 2 * (c47x κ z i 0 * c47e l z i 2 - c47x κ z i 2 * c47e l z i 0) * c47e l z i 1 +
    l' 3 * (c47x κ z i 1 * c47e l z i 2 - c47x κ z i 2 * c47e l z i 1) * c47e l z i 0

/-- The pointwise second-pair expression. -/
def c47E (l : Fin 4 → R) (κ : Fin 2 → Fin 2 → R) (l' : Fin 4 → R) (κt : Fin 2 → Fin 2 → R)
    (z : Fin 11 → R) (j : Fin 4) : R :=
  c47N l κ κt z 0 * c47L l κ l' z j - c47N l κ κt z j * c47L l κ l' z 0

variable {S : Type*} [CommRing S] (φ : R →+* S)

theorem map_c47E (l : Fin 4 → R) (κ : Fin 2 → Fin 2 → R) (l' : Fin 4 → R)
    (κt : Fin 2 → Fin 2 → R) (z : Fin 11 → R) (j : Fin 4) :
    φ (c47E l κ l' κt z j) =
      c47E (φ ∘ l) (fun a b ↦ φ (κ a b)) (φ ∘ l') (fun a b ↦ φ (κt a b)) (φ ∘ z) j := by
  fin_cases j <;>
    simp [c47E, c47N, c47L, c47x, c47e, c47D1, c47D2, c47num, c47lin, lowerVecVal, upLow]

end Ring

variable {K : Type*} [Field K]

/-- **Corollary 47.4 (the constant-exit pair)**, pointwise: lower rule `bRule l 0 κ`, upper leading
rule `X₇·λ′`, next upper form `c0Form κt` (Remark 47.1). If `(λ₄, λ₅) ≠ 0`, `λ′ ≠ 0`, `(λ₁, λ₂) ≠ 0`
and the second pair is consistent, then `κ̃ = 0` or `κ = 0`. -/
def Cor47_4 : Prop := ∀ (l l' : Fin 4 → K) (κ κt : Fin 2 → Fin 2 → K),
  (l 2 ≠ 0 ∨ l 3 ≠ 0) → l' ≠ 0 → (l 0 ≠ 0 ∨ l 1 ≠ 0) → SecondPairCons l κ l' κt → κt = 0 ∨ κ = 0

theorem c47_multiAffine_c0 (κt : Fin 2 → Fin 2 → K) : MultiAffine (evalP (c0Form κt)) := by
  intro f i y
  fin_cases i <;> simp [evalP, c0Form] <;> ring

theorem c47_multiAffine_x7 (l' : Fin 4 → K) : MultiAffine (evalP (X 7 * lamForm l')) := by
  intro f i y
  fin_cases i <;> simp [evalP, lamForm] <;> ring

theorem c47_eval_upperBV2 (Qlo Qup : (Fin 8 → K) → K) (z : Fin 11 → K) (i : Fin 4) :
    MvPolynomial.eval z (upperBV2 (fun S ↦ Qlo (boolVec S)) (fun S ↦ Qup (boolVec S)) i) =
      upperBG2 (homog (A := K) Qlo) (homog (A := K) Qup) z 1 i := by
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
  show MvPolynomial.eval z (homog Qup (upperN Qlo 0 i) (upperD Qlo 1 i)) = _
  rw [eval_homog, upperBG2]
  congr 1 <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [upperN, upperD, upperNG, upperDG, hB, hA]

theorem c47_eval_upperAV2 (Qlo Qup : (Fin 8 → K) → K) (z : Fin 11 → K) (i : Fin 4) :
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

theorem c47_lowA (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (z : Fin 11 → K) (ℓ : Fin 4) :
    lowA (evalP (bRule l 0 κ)) z ℓ = c47lin l (lowerVecVal z 0 ℓ) := by
  fin_cases ℓ <;> simp [lowA, evalP, bRule, lowerVecVal, c47lin]

theorem c47_lowB (l : Fin 4 → K) (κ : Fin 2 → Fin 2 → K) (z : Fin 11 → K) (ℓ : Fin 4) :
    lowB (evalP (bRule l 0 κ)) z ℓ = -c47num κ (lowerVecVal z 0 ℓ) := by
  fin_cases ℓ <;> simp [lowB, evalP, bRule, lowerVecVal, c47num]

/-- The second-pair identity at a point whose lower slopes are all nonzero. -/
theorem c47E_eq_zero_of_good {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K} {l' : Fin 4 → K}
    {κt : Fin 2 → Fin 2 → K} (h : SecondPairCons l κ l' κt) (z : Fin 11 → K)
    (hz : ∀ ℓ, c47lin l (lowerVecVal z 0 ℓ) ≠ 0) (j : Fin 4) : c47E l κ l' κt z j = 0 := by
  have hQl := multiAffine_bRule l 0 κ
  have hlow : ∀ i k, lowA (evalP (bRule l 0 κ)) z (upLow i k) ≠ 0 := fun i k ↦ by
    rw [c47_lowA]; exact hz _
  have h7 : ∀ S, 7 ∉ S → tab (X 7 * lamForm l') S = 0 := fun S hS ↦ tab_X7_mul_eq_zero _ S hS
  have hj := congrArg (MvPolynomial.eval z) (h j)
  rw [crossPolV2_of_seven _ _ h7, map_zero, map_sub, map_mul, map_mul] at hj
  have e1 : tab (bRule l 0 κ) = fun S ↦ evalP (bRule l 0 κ) (boolVec S) := rfl
  have e2 : tab (c0Form κt) = fun S ↦ evalP (c0Form κt) (boolVec S) := rfl
  have e3 : tab (X 7 * lamForm l') = fun S ↦ evalP (X 7 * lamForm l') (boolVec S) := rfl
  rw [e1, e2, e3, c47_eval_upperBV2, c47_eval_upperBV2, c47_eval_upperAV2, c47_eval_upperAV2,
    upperBG2_eq hQl (c47_multiAffine_c0 κt) z 0 (hlow 0),
    upperBG2_eq hQl (c47_multiAffine_c0 κt) z j (hlow j),
    upperAG2_eq hQl (c47_multiAffine_x7 l') z 0 (hlow 0),
    upperAG2_eq hQl (c47_multiAffine_x7 l') z j (hlow j)] at hj
  have key : ∀ i, (∀ k, lowA (evalP (bRule l 0 κ)) z (upLow i k) ≠ 0) →
      dProd (evalP (bRule l 0 κ)) z i * evalP (c0Form κt) (upVec (evalP (bRule l 0 κ)) z i 0) =
        c47N l κ κt z i ∧
      dProd (evalP (bRule l 0 κ)) z i * (evalP (X 7 * lamForm l') (upVec (evalP (bRule l 0 κ)) z i 1) -
        evalP (X 7 * lamForm l') (upVec (evalP (bRule l 0 κ)) z i 0)) = c47L l κ l' z i := by
    intro i hi
    have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    simp only [c47_lowA] at h0 h1 h2
    constructor
    · simp only [dProd, upVec, sTop, c47_lowA, c47_lowB, c47N, c47x, c47e, c47D1, c47D2, evalP,
        c0Form]
      fin_cases i <;> simp [upLow] at h0 h1 h2 ⊢ <;> field_simp
    · simp only [dProd, upVec, sTop, c47_lowA, c47_lowB, c47L, c47x, c47e, c47D1, c47D2, evalP,
        lamForm]
      fin_cases i <;> simp [upLow] at h0 h1 h2 ⊢ <;> field_simp
  obtain ⟨a0, b0⟩ := key 0 (hlow 0)
  obtain ⟨aj, bj⟩ := key j (hlow j)
  rw [c47E, ← a0, ← b0, ← aj, ← bj]
  linear_combination hj

theorem c47_lin_ne {l : Fin 4 → K} (hl : l ≠ 0) (ℓ : Fin 4) :
    ∃ z : Fin 11 → K, c47lin l (lowerVecVal z 0 ℓ) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hl
  fin_cases ℓ
  · have h1 := hc (Pi.single 1 1); have h2 := hc (Pi.single 2 1)
    have h3 := hc (Pi.single 5 1); have h4 := hc (Pi.single 6 1)
    simp [c47lin, lowerVecVal] at h1 h2 h3 h4
    ext i; fin_cases i <;> simp [*]
  · have h1 := hc (Pi.single 1 1); have h2 := hc (Pi.single 2 1)
    have h3 := hc (Pi.single 5 1); have h4 := hc (Pi.single 7 1)
    simp [c47lin, lowerVecVal] at h1 h2 h3 h4
    ext i; fin_cases i <;> simp [*]
  · have h1 := hc (Pi.single 1 1); have h2 := hc (Pi.single 3 1)
    have h3 := hc (Pi.single 6 1); have h4 := hc (Pi.single 7 1)
    simp [c47lin, lowerVecVal] at h1 h2 h3 h4
    ext i; fin_cases i <;> simp [*]
  · have h1 := hc (Pi.single 2 1); have h2 := hc (Pi.single 3 1)
    have h3 := hc (Pi.single 8 1); have h4 := hc (Pi.single 9 1)
    simp [c47lin, lowerVecVal] at h1 h2 h3 h4
    ext i; fin_cases i <;> simp [*]

/-- **The second pair at every point.** `SecondPairCons` gives the cleared pair identity of upper
faces `0`, `j` at every point `z`, with no regularity hypothesis (`l ≠ 0`, `K` infinite). -/
theorem c47E_eq_zero [Infinite K] {l : Fin 4 → K} {κ : Fin 2 → Fin 2 → K} {l' : Fin 4 → K}
    {κt : Fin 2 → Fin 2 → K} (h : SecondPairCons l κ l' κt) (hl : l ≠ 0) (z : Fin 11 → K)
    (j : Fin 4) : c47E l κ l' κt z j = 0 := by
  set lC : Fin 4 → MvPolynomial (Fin 11) K := fun a ↦ C (l a)
  set P : MvPolynomial (Fin 11) K :=
    c47E lC (fun a b ↦ C (κ a b)) (fun a ↦ C (l' a)) (fun a b ↦ C (κt a b)) X j
  set Q : MvPolynomial (Fin 11) K := ∏ ℓ, c47lin lC (lowerVecVal X 0 ℓ)
  have hev : ∀ w : Fin 11 → K, eval w P = c47E l κ l' κt w j := fun w ↦ by
    rw [map_c47E]
    congr 1 <;> funext <;> simp [lC]
  have hlin : ∀ (w : Fin 11 → K) ℓ, eval w (c47lin lC (lowerVecVal X 0 ℓ)) =
      c47lin l (lowerVecVal w 0 ℓ) := fun w ℓ ↦ by
    fin_cases ℓ <;> simp [lC, c47lin, lowerVecVal]
  have hQP : Q * P = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, map_zero, hev, map_prod]
    by_cases hw : ∀ ℓ, c47lin l (lowerVecVal w 0 ℓ) ≠ 0
    · rw [c47E_eq_zero_of_good h w hw j, mul_zero]
    · push Not at hw
      obtain ⟨ℓ, hℓ⟩ := hw
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) (by rw [hlin]; exact hℓ), zero_mul]
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ℓ _ h0
    obtain ⟨w, hw⟩ := c47_lin_ne hl ℓ
    apply hw
    rw [← hlin, h0, map_zero]
  have hP : P = 0 := (mul_eq_zero.mp hQP).resolve_left hQ
  rw [← hev, hP, map_zero]

end

end IntegrableSystems.CubeType.O2ConjS1

