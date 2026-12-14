module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18R2Bridge
public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Pat

/-!
# S1.8: the first pair for a lower rule of type (L), at every point (lane L32)

For a lower rule of type (L), `bRule l (0, p, 0) κ = λ·(X₇ − pX₃ − c·Δ)`, the lower tops are the
exact linear forms `τ_ℓ = p·x_k + c₁(x_i − x_k) + c₂(x_j − x_k)` (no poles). So the cleared first pair
`K′(u_i)·𝒜(u_j) = K′(u_j)·𝒜(u_i)` (`PolarConsAll`) is a polynomial identity in the data `z ∈ K¹¹`
that holds wherever the four lower slopes are nonzero, hence everywhere (`relE_eq_zero`).

On the slice where the three level-two values of the upper cube `l′` coincide (`Δ^{l′} = 0`), the
upper value `K′(u_{l′})` is zero, so `K′(u_l)·𝒜(u_{l′}) = 0` for every other cube `l`
(`relE_slice`). This is the shared step of Propositions 86.5, 86.8 and 87.2 (Step 1) of
`docs/conjectures/o2-jet-tower.md` ("part I on two regular cubes"), in the form suggested by lane L20
(research record `docs/research/O2/attempts/20261126T080626Z-l20-…`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable O2PairTower O2Thm12Pair
open SymmetricOctic (lowerVecVal)

noncomputable section

section Ring

variable {A : Type*} [CommRing A]

/-- The lower tops of a rule of type (L): `τ_ℓ = p·v₃ + c₁(v₁ − v₃) + c₂(v₂ − v₃)` on lower face `ℓ`. -/
def tauL (p : A) (c : Fin 2 → A) (z : Fin 11 → A) (ℓ : Fin 4) : A :=
  p * lowerVecVal z 0 ℓ 3 + c 0 * (lowerVecVal z 0 ℓ 1 - lowerVecVal z 0 ℓ 3) +
    c 1 * (lowerVecVal z 0 ℓ 2 - lowerVecVal z 0 ℓ 3)

/-- The cleared first pair of upper faces `i`, `j` with the lower tops `tauL`. -/
def relE (κ' : Fin 2 → Fin 2 → A) (μ : Fin 4 → A) (p : A) (J : Fin 2 → Fin 2 → A) (c : Fin 2 → A)
    (z : Fin 11 → A) (i j : Fin 4) : A :=
  s18bilV κ' (t48upv z (tauL p c z) i) * s18aV μ p J (t48upv z (tauL p c z) j) -
    s18bilV κ' (t48upv z (tauL p c z) j) * s18aV μ p J (t48upv z (tauL p c z) i)

private theorem map_s18bilV {B : Type*} [CommRing B] (φ : A →+* B) (κ : Fin 2 → Fin 2 → A) (v : Fin 8 → A) :
    φ (s18bilV κ v) = s18bilV (fun a b ↦ φ (κ a b)) (φ ∘ v) := by
  simp [s18bilV]

private theorem map_s18aV {B : Type*} [CommRing B] (φ : A →+* B) (μ : Fin 4 → A) (p : A)
    (J : Fin 2 → Fin 2 → A) (v : Fin 8 → A) :
    φ (s18aV μ p J v) = s18aV (φ ∘ μ) (φ p) (fun a b ↦ φ (J a b)) (φ ∘ v) := by
  simp [s18aV, s18bilV, t48linV]

private theorem map_t48upv {B : Type*} [CommRing B] (φ : A →+* B) (z : Fin 11 → A) (τ : Fin 4 → A)
    (i : Fin 4) : φ ∘ t48upv z τ i = t48upv (φ ∘ z) (φ ∘ τ) i := by
  funext k; fin_cases i <;> fin_cases k <;> simp [t48upv, t48wv]

private theorem map_tauL {B : Type*} [CommRing B] (φ : A →+* B) (p : A) (c : Fin 2 → A) (z : Fin 11 → A) :
    φ ∘ tauL p c z = tauL (φ p) (φ ∘ c) (φ ∘ z) := by
  funext ℓ; fin_cases ℓ <;> simp [tauL, lowerVecVal]

private theorem map_relE {B : Type*} [CommRing B] (φ : A →+* B) (κ' : Fin 2 → Fin 2 → A) (μ : Fin 4 → A)
    (p : A) (J : Fin 2 → Fin 2 → A) (c : Fin 2 → A) (z : Fin 11 → A) (i j : Fin 4) :
    φ (relE κ' μ p J c z i j) = relE (fun a b ↦ φ (κ' a b)) (φ ∘ μ) (φ p) (fun a b ↦ φ (J a b))
      (φ ∘ c) (φ ∘ z) i j := by
  simp only [relE, map_sub, map_mul, map_s18bilV, map_s18aV, map_t48upv, map_tauL]

end Ring

variable {K : Type*} [Field K]

private theorem hτ_of_shape {l : Fin 4 → K} {p : K} {c : Fin 2 → K} {κ : Fin 2 → Fin 2 → K}
    (hshape : bRule l ![0, p, 0] κ = lamF l * (X 7 - C p * X 3 - linD c)) (z : Fin 11 → K)
    (ℓ : Fin 4) :
    t48SV l ![0, p, 0] κ (lowerVecVal z 0 ℓ) = tauL p c z ℓ * t48linV l (lowerVecVal z 0 ℓ) := by
  have h := congrArg (evalP · (lowerVecVal z 0 ℓ)) hshape
  rw [t48evalP_bRule] at h
  have h7 : lowerVecVal z 0 ℓ 7 = 0 := by fin_cases ℓ <;> rfl
  rw [h7, zero_mul, zero_sub] at h
  simp only [evalP, map_mul, map_sub, map_add, eval_X, eval_C, lamF, linD, h7] at h
  simp only [tauL, t48linV]
  linear_combination -h

/-- **The first pair at a point with nonzero lower slopes**, for a lower rule of type (L). -/
theorem relE_eq_zero_of_lin {l μ : Fin 4 → K} {p : K} {c : Fin 2 → K} {κ κ' J : Fin 2 → Fin 2 → K}
    (hshape : bRule l ![0, p, 0] κ = lamF l * (X 7 - C p * X 3 - linD c))
    (h : PolarConsAll (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J)) (z : Fin 11 → K)
    (hlin : ∀ ℓ, t48linV l (lowerVecVal z 0 ℓ) ≠ 0) (i j : Fin 4) :
    relE κ' μ p J c z i j = 0 := by
  have hlow : ∀ i k, lowA (evalP (bRule l ![0, p, 0] κ)) z (upLow i k) ≠ 0 :=
    fun i k ↦ by rw [t48lowA_bRule]; exact hlin _
  have key := t48polarRel (multiAffine_bRule _ _ _) (s18multiAffine_bil _)
    (s18multiAffine_x7aForm _ _ _) h z i j (hlow i) (hlow j)
  have hτ := hτ_of_shape hshape z
  simp only [t48upVec_eq z (tauL p c z) hlin hτ, evalP_mul, s18evalP_bil, s18evalP_aForm] at key
  have e7 : ∀ (v : Fin 8 → K) (a : K), s18bilV κ' (update v 7 a) = s18bilV κ' v := fun v a ↦ by
    simp [s18bilV, update]
  have e8 : ∀ (v : Fin 8 → K) (a : K), s18aV μ p J (update v 7 a) = s18aV μ p J v := fun v a ↦ by
    simp [s18aV, s18bilV, t48linV, update]
  simp only [e7, e8, evalP, eval_X, update_self] at key
  simp only [relE]
  linear_combination key

private theorem linPoly_ne {l : Fin 4 → K} (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) (ℓ : Fin 4) :
    t48linV (C ∘ l) (lowerVecVal (X : Fin 11 → MvPolynomial (Fin 11) K) 0 ℓ) ≠ 0 := by
  intro h0
  rcases hl with h2 | h3
  · have := congrArg (eval (Pi.single ((![5, 5, 6, 8] : Fin 4 → Fin 11) ℓ) (1 : K))) h0
    fin_cases ℓ <;> simp [t48linV, lowerVecVal, Pi.single_apply] at this <;> exact h2 this
  · have := congrArg (eval (Pi.single ((![6, 7, 7, 9] : Fin 4 → Fin 11) ℓ) (1 : K))) h0
    fin_cases ℓ <;> simp [t48linV, lowerVecVal, Pi.single_apply] at this <;> exact h3 this

/-- **The first pair for a lower rule of type (L) holds at every point** (`K` infinite). -/
theorem relE_eq_zero [Infinite K] {l μ : Fin 4 → K} {p : K} {c : Fin 2 → K}
    {κ κ' J : Fin 2 → Fin 2 → K} (hl : l 2 ≠ 0 ∨ l 3 ≠ 0)
    (hshape : bRule l ![0, p, 0] κ = lamF l * (X 7 - C p * X 3 - linD c))
    (h : PolarConsAll (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J)) (z : Fin 11 → K)
    (i j : Fin 4) : relE κ' μ p J c z i j = 0 := by
  set G : MvPolynomial (Fin 11) K :=
    relE (fun a b ↦ C (κ' a b)) (C ∘ μ) (C p) (fun a b ↦ C (J a b)) (C ∘ c) X i j
  set g : MvPolynomial (Fin 11) K := ∏ ℓ, t48linV (C ∘ l) (lowerVecVal X 0 ℓ)
  have evG : ∀ w : Fin 11 → K, eval w G = relE κ' μ p J c w i j := fun w ↦ by
    rw [map_relE]
    congr 1 <;> funext <;> simp
  have evg : ∀ w : Fin 11 → K, eval w g = ∏ ℓ, t48linV l (lowerVecVal w 0 ℓ) := fun w ↦ by
    simp only [g, map_prod]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [t48map_linV]
    congr 1
    · funext; simp
    · funext k; fin_cases ℓ <;> fin_cases k <;> simp [lowerVecVal]
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ linPoly_ne hl ℓ
  have hG : G = 0 := eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun w hw ↦ by
    rw [evG]
    rw [evg, Finset.prod_ne_zero_iff] at hw
    exact relE_eq_zero_of_lin hshape h w (fun ℓ ↦ hw ℓ (Finset.mem_univ _)) i j
  rw [← evG, hG, map_zero]

/-! ## Slices: two cubes with `K′ = 0` -/

/-- Two rows of `K′` vanish when `K′(e_r; D)·A = 0`, `A ≠ 0`, the rows are proportional to `μ`, and
`μ(D) ≠ 0`. -/
private theorem rows_zero {a b D0 D1 μ2 μ3 A : K} (hA : A ≠ 0) (hM : μ2 * D0 + μ3 * D1 ≠ 0)
    (hE : (a * D0 + b * D1) * A = 0) (hr : a * μ3 = b * μ2) : a = 0 ∧ b = 0 := by
  have h1 : a * D0 + b * D1 = 0 := (mul_eq_zero.mp hE).resolve_right hA
  constructor
  · have : a * (μ2 * D0 + μ3 * D1) = 0 := by linear_combination μ2 * h1 + D1 * hr
    exact (mul_eq_zero.mp this).resolve_right hM
  · have : b * (μ2 * D0 + μ3 * D1) = 0 := by linear_combination μ3 * h1 - D0 * hr
    exact (mul_eq_zero.mp this).resolve_right hM

section Witness

variable (κ' : Fin 2 → Fin 2 → K) (μ : Fin 4 → K) (p : K) (J : Fin 2 → Fin 2 → K) (c : Fin 2 → K)

/-- Slice of cube `2` (`ξ = e₁`), cube `1`, `Δ¹ = e₀`. -/
theorem relE_w1a : relE κ' μ p J c ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] 1 2 =
    (κ' 0 0 * c 0 + κ' 0 1 * c 0) * (c 0 ^ 2 * (μ 2 + μ 3)) := by
  simp [relE, s18bilV, s18aV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relE_w1b : relE κ' μ p J c ![0, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0] 1 2 =
    (κ' 1 0 * c 0 + κ' 1 1 * c 0) * (c 0 ^ 2 * (μ 2 + μ 3)) := by
  simp [relE, s18bilV, s18aV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

/-- Slice of cube `1` (`ξ = e₄`), cube `0`. -/
theorem relE_w2a : relE κ' μ p J c ![0, 0, 0, 0, 1, 0, -1, -1, 0, 0, 0] 0 1 =
    (κ' 0 0 * (c 0 + c 1 - p) + κ' 0 1 * 0) * (-(μ 2) * (p - c 0 - c 1) ^ 2) := by
  simp [relE, s18bilV, s18aV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relE_w2b : relE κ' μ p J c ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] 0 1 =
    (κ' 1 0 * (c 0 + c 1 - p) + κ' 1 1 * 0) * (-(μ 2) * (p - c 0 - c 1) ^ 2) := by
  simp [relE, s18bilV, s18aV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

/-- Slice of cube `0` (`ξ = e₂`), cube `1`. -/
theorem relE_w3a : relE κ' μ p J c ![0, 0, 1, 0, 0, 0, 0, 0, -1, -1, 0] 1 0 =
    (κ' 0 0 * (c 1 - c 0) + κ' 0 1 * (c 1 - c 0)) * (c 1 ^ 2 * (μ 2 + μ 3)) := by
  simp [relE, s18bilV, s18aV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relE_w3b : relE κ' μ p J c ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0] 1 0 =
    (κ' 1 0 * (c 1 - c 0) + κ' 1 1 * (c 1 - c 0)) * (c 1 ^ 2 * (μ 2 + μ 3)) := by
  simp [relE, s18bilV, s18aV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

/-- Slice of cube `3` (`ξ = e₂ + e₄`), cube `2`. -/
theorem relE_w5a : relE κ' μ p J c ![0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 3 =
    (κ' 0 0 * (2 * c 1 - p) + κ' 0 1 * (-c 0)) * (c 0 ^ 2 * (μ 2 + μ 3) - c 1 ^ 2 * μ 2) := by
  simp [relE, s18bilV, s18aV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

theorem relE_w5b : relE κ' μ p J c ![0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0] 2 3 =
    (κ' 1 0 * (2 * c 1 - p) + κ' 1 1 * (-c 0)) * (c 0 ^ 2 * (μ 2 + μ 3) - c 1 ^ 2 * μ 2) := by
  simp [relE, s18bilV, s18aV, t48linV, t48upv, t48wv, tauL, lowerVecVal, upLow]; ring

end Witness

/-- **Case (L) on the first pair: `K′ = 0` or `c = 0`** (pair level). The rows of `K′` are
proportional to `μ` (`K′ = μ(Δ′)·(k·Δ)`), `μ` has a nonzero level-two part, and `μ₆ ≠ 0` or `p = 0`
(this excludes only the Möbius exit on the pattern `{6}`). Witnesses: slices of two cubes
(`relE_w1a` … `relE_w5b`). -/
theorem kp_or_c_zero {κ' : Fin 2 → Fin 2 → K} {μ : Fin 4 → K} {p : K} {J : Fin 2 → Fin 2 → K}
    {c : Fin 2 → K} (hrel : ∀ z i j, relE κ' μ p J c z i j = 0)
    (hrank : ∀ r, κ' r 0 * μ 3 = κ' r 1 * μ 2) (hμ : μ 2 ≠ 0 ∨ μ 3 ≠ 0)
    (hμp : μ 2 + μ 3 ≠ 0 ∨ p = 0) : κ' = 0 ∨ c = 0 := by
  have fin : (κ' 0 0 = 0 ∧ κ' 0 1 = 0) → (κ' 1 0 = 0 ∧ κ' 1 1 = 0) → κ' = 0 := by
    rintro ⟨h00, h01⟩ ⟨h10, h11⟩
    ext r s; fin_cases r <;> fin_cases s <;> simp [h00, h01, h10, h11]
  -- witness 1: `c₀ ≠ 0`, `μ₆ ≠ 0`
  have W1 : c 0 ≠ 0 → μ 2 + μ 3 ≠ 0 → κ' = 0 := fun h0 h6 ↦ by
    have hA : c 0 ^ 2 * (μ 2 + μ 3) ≠ 0 := mul_ne_zero (pow_ne_zero 2 h0) h6
    have hM : μ 2 * c 0 + μ 3 * c 0 ≠ 0 := by
      rw [show μ 2 * c 0 + μ 3 * c 0 = c 0 * (μ 2 + μ 3) by ring]; exact mul_ne_zero h0 h6
    have ea := hrel ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] 1 2
    have eb := hrel ![0, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0] 1 2
    rw [relE_w1a] at ea; rw [relE_w1b] at eb
    exact fin (rows_zero hA hM ea (hrank 0)) (rows_zero hA hM eb (hrank 1))
  -- witness 2: `c₃ ≠ 0`, `μ₂ ≠ 0`
  have W2 : p - c 0 - c 1 ≠ 0 → μ 2 ≠ 0 → κ' = 0 := fun h3 h2 ↦ by
    have hA : -(μ 2) * (p - c 0 - c 1) ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero 2 h3)
    have hM : μ 2 * (c 0 + c 1 - p) + μ 3 * 0 ≠ 0 := by
      rw [show μ 2 * (c 0 + c 1 - p) + μ 3 * 0 = -(μ 2 * (p - c 0 - c 1)) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero h2 h3)
    have ea := hrel ![0, 0, 0, 0, 1, 0, -1, -1, 0, 0, 0] 0 1
    have eb := hrel ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0] 0 1
    rw [relE_w2a] at ea; rw [relE_w2b] at eb
    exact fin (rows_zero hA hM ea (hrank 0)) (rows_zero hA hM eb (hrank 1))
  -- witness 3: `c₁ ≠ 0`, `c₁ ≠ c₀`, `μ₆ ≠ 0`
  have W3 : c 1 ≠ 0 → c 1 - c 0 ≠ 0 → μ 2 + μ 3 ≠ 0 → κ' = 0 := fun h1 h10 h6 ↦ by
    have hA : c 1 ^ 2 * (μ 2 + μ 3) ≠ 0 := mul_ne_zero (pow_ne_zero 2 h1) h6
    have hM : μ 2 * (c 1 - c 0) + μ 3 * (c 1 - c 0) ≠ 0 := by
      rw [show μ 2 * (c 1 - c 0) + μ 3 * (c 1 - c 0) = (c 1 - c 0) * (μ 2 + μ 3) by ring]
      exact mul_ne_zero h10 h6
    have ea := hrel ![0, 0, 1, 0, 0, 0, 0, 0, -1, -1, 0] 1 0
    have eb := hrel ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0] 1 0
    rw [relE_w3a] at ea; rw [relE_w3b] at eb
    exact fin (rows_zero hA hM ea (hrank 0)) (rows_zero hA hM eb (hrank 1))
  -- witness 5: `μ₆ = 0`, `μ₂ ≠ 0`, `c₁ ≠ 0`, `p = 0`, `c₃ = 0`
  have W5 : μ 2 + μ 3 = 0 → μ 2 ≠ 0 → c 1 ≠ 0 → p = 0 → p - c 0 - c 1 = 0 → κ' = 0 :=
    fun h6 h2 h1 hp h3 ↦ by
    have h3' : μ 3 = -μ 2 := by linear_combination h6
    have hc0 : c 0 = -c 1 := by linear_combination -h3 + hp
    have hA : c 0 ^ 2 * (μ 2 + μ 3) - c 1 ^ 2 * μ 2 ≠ 0 := by
      rw [h6, mul_zero, zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h1) h2)
    have hM : μ 2 * (2 * c 1 - p) + μ 3 * (-c 0) ≠ 0 := by
      rw [h3', hc0, hp, show μ 2 * (2 * c 1 - 0) + -μ 2 * -(-c 1) = μ 2 * c 1 by ring]
      exact mul_ne_zero h2 h1
    have ea := hrel ![0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] 2 3
    have eb := hrel ![0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0] 2 3
    rw [relE_w5a] at ea; rw [relE_w5b] at eb
    exact fin (rows_zero hA hM ea (hrank 0)) (rows_zero hA hM eb (hrank 1))
  have czero : c 0 = 0 → c 1 = 0 → c = 0 := fun h0 h1 ↦ by
    ext r; fin_cases r <;> simp [h0, h1]
  by_cases h6 : μ 2 + μ 3 = 0
  · -- `μ₆ = 0`: then `p = 0` and `μ₂ ≠ 0`
    have hp : p = 0 := hμp.resolve_left (not_not.mpr h6)
    have h2 : μ 2 ≠ 0 := by
      rcases hμ with h | h
      · exact h
      · intro h2; apply h; linear_combination h6 - h2
    by_cases h3 : p - c 0 - c 1 = 0
    · by_cases h1 : c 1 = 0
      · right; exact czero (by linear_combination -h3 + hp - h1) h1
      · left; exact W5 h6 h2 h1 hp h3
    · left; exact W2 h3 h2
  · by_cases h0 : c 0 = 0
    · by_cases h1 : c 1 = 0
      · right; exact czero h0 h1
      · by_cases h2 : μ 2 = 0
        · left; exact W3 h1 (by rw [h0, sub_zero]; exact h1) h6
        · by_cases h3 : p - c 0 - c 1 = 0
          · left; exact W3 h1 (by rw [h0, sub_zero]; exact h1) h6
          · left; exact W2 h3 h2
    · left; exact W1 h0 h6

end

end IntegrableSystems.CubeType.O2ConjS1
