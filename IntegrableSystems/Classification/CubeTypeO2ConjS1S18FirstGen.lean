module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S18Pat
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Thm48Rels

/-!
# S1.8, first pair: the relation at points of `L = Frac K[x, y, t]` (O2F-86a/b)

`s18FRel`: the conclusion of `s18polarRel` at every point of `A¹¹` (`A = K[x, y, t]`) whose lower tops
are quotients `N/D` of polynomials, for the pair `(0, j)` (`s18FRel_of_polarCons`).

Not claimed: `FirstPairConst`, `FirstPairMob` (see `CubeTypeO2ConjS1S18First`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open Function Finset MvPolynomial O2PairTable
open SymmetricOctic (lowerVecVal)

noncomputable section

variable {K : Type*} [Field K]

/-- The first-pair relation at every point of `A¹¹` with lower tops `N/D`. -/
def s18FRel (l μ : Fin 4 → K) (p : K) (κ κ' J : Fin 2 → Fin 2 → K) : Prop :=
  ∀ (zA : Fin 11 → MvPolynomial (Fin 3) K) (Nv Dv : Fin 4 → MvPolynomial (Fin 3) K),
    (∀ ℓ, Dv ℓ ≠ 0) →
    (∀ ℓ, t48SV (C ∘ l) (C ∘ ![0, p, 0]) (fun a b ↦ C (κ a b)) (lowerVecVal zA 0 ℓ) * Dv ℓ =
      Nv ℓ * t48linV (C ∘ l) (lowerVecVal zA 0 ℓ)) →
    (∀ ℓ, t48linV (C ∘ l) (lowerVecVal zA 0 ℓ) ≠ 0) → ∀ j,
    s18bilV (fun a b ↦ t48ι (κ' a b)) (t48upv (t48αL ∘ zA) (fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)) 0) *
        s18aV (t48ι ∘ μ) (t48ι p) (fun a b ↦ t48ι (J a b))
          (t48upv (t48αL ∘ zA) (fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)) j) =
      s18bilV (fun a b ↦ t48ι (κ' a b)) (t48upv (t48αL ∘ zA) (fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)) j) *
        s18aV (t48ι ∘ μ) (t48ι p) (fun a b ↦ t48ι (J a b))
          (t48upv (t48αL ∘ zA) (fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)) 0)

theorem s18FRel_of_polarCons {l μ : Fin 4 → K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}
    (h : PolarCons (bRule l ![0, p, 0] κ) (bil κ') (X 7 * aForm μ p J)) : s18FRel l μ p κ κ' J := by
  intro zA Nv Dv hD hS hlin j
  have hm : (t48ι (K := K)) ∘ ![0, p, 0] = t48ι ∘ ![0, p, 0] := rfl
  refine s18polarRel t48ι h (t48αL ∘ zA) (fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)) (fun ℓ ↦ ?_)
    (fun ℓ ↦ ?_) j
  · rw [t48linV_comp]
    exact fun h0 ↦ hlin ℓ (t48αL_injective (by rw [h0, map_zero]))
  · have hD' : t48αL (Dv ℓ) ≠ 0 := fun h0 ↦ hD ℓ (t48αL_injective (by rw [h0, map_zero]))
    rw [t48linV_comp, t48SV_comp, div_mul_eq_mul_div, eq_div_iff hD', ← map_mul, ← map_mul, hS]

/-- `𝒜` on an upper face whose level-two differences vanish: `(c − p·x)·μ(0; a − c, b − c) + (μ₄ + μ₅)(a − c)(b − c)`. -/
def s18Q {R : Type*} [CommRing R] (μ : Fin 4 → R) (p x a b c : R) : R :=
  (c - p * x) * (μ 2 * (a - c) + μ 3 * (b - c)) + (μ 2 + μ 3) * (a - c) * (b - c)

/-- The upper face vector with its three level-two entries equal (`Δ = 0`). -/
theorem s18aV_flat {R : Type*} [CommRing R] (μ : Fin 4 → R) (p : R) (J : Fin 2 → Fin 2 → R)
    (x w a b c : R) : s18aV μ p J ![x, w, w, w, a, b, c, 0] = s18Q μ p x a b c := by
  simp [s18aV, s18bilV, t48linV, s18Q]

theorem s18bilV_flat {R : Type*} [CommRing R] (κ : Fin 2 → Fin 2 → R) (x w a b c : R) :
    s18bilV κ ![x, w, w, w, a, b, c, 0] = 0 := by
  simp [s18bilV]

section Face

variable {l μ : Fin 4 → K} {p : K} {κ κ' J : Fin 2 → Fin 2 → K}

/-- The lower tops at a point of `A¹¹`. -/
abbrev s18tops (Nv Dv : Fin 4 → MvPolynomial (Fin 3) K) : Fin 4 → t48LF K :=
  fun ℓ ↦ t48αL (Nv ℓ) / t48αL (Dv ℓ)

/-- **Upper face `0` flat** (`z₅ = z₆ = z₇`): `𝒜(u₀)·K′(u_j) = 0`. -/
theorem s18face0 (hR : s18FRel l μ p κ κ' J) (zA : Fin 11 → MvPolynomial (Fin 3) K)
    (Nv Dv : Fin 4 → MvPolynomial (Fin 3) K) (hD : ∀ ℓ, Dv ℓ ≠ 0)
    (hS : ∀ ℓ, t48SV (C ∘ l) (C ∘ ![0, p, 0]) (fun a b ↦ C (κ a b)) (lowerVecVal zA 0 ℓ) * Dv ℓ =
      Nv ℓ * t48linV (C ∘ l) (lowerVecVal zA 0 ℓ))
    (hlin : ∀ ℓ, t48linV (C ∘ l) (lowerVecVal zA 0 ℓ) ≠ 0) (h6 : zA 6 = zA 5) (h7 : zA 7 = zA 5)
    (j : Fin 4) :
    s18Q (t48ι ∘ μ) (t48ι p) (t48αL (zA 1)) (s18tops Nv Dv 0) (s18tops Nv Dv 1) (s18tops Nv Dv 2) *
      s18bilV (fun a b ↦ t48ι (κ' a b)) (t48upv (t48αL ∘ zA) (s18tops Nv Dv) j) = 0 := by
  have h := hR zA Nv Dv hD hS hlin j
  have e0 : t48upv (t48αL ∘ zA) (s18tops Nv Dv) 0 =
      ![t48αL (zA 1), t48αL (zA 5), t48αL (zA 5), t48αL (zA 5), s18tops Nv Dv 0, s18tops Nv Dv 1,
        s18tops Nv Dv 2, 0] := by
    ext k; fin_cases k <;> simp [t48upv, t48wv, upLow, h6, h7]
  rw [e0, s18bilV_flat, s18aV_flat, zero_mul] at h
  rw [mul_comm]; exact h.symm

/-- **Upper face `j ≠ 0` flat**: `𝒜(u_j)·K′(u₀) = 0`. -/
theorem s18faceJ (hR : s18FRel l μ p κ κ' J) (zA : Fin 11 → MvPolynomial (Fin 3) K)
    (Nv Dv : Fin 4 → MvPolynomial (Fin 3) K) (hD : ∀ ℓ, Dv ℓ ≠ 0)
    (hS : ∀ ℓ, t48SV (C ∘ l) (C ∘ ![0, p, 0]) (fun a b ↦ C (κ a b)) (lowerVecVal zA 0 ℓ) * Dv ℓ =
      Nv ℓ * t48linV (C ∘ l) (lowerVecVal zA 0 ℓ))
    (hlin : ∀ ℓ, t48linV (C ∘ l) (lowerVecVal zA 0 ℓ) ≠ 0) (j : Fin 4) (x w a b c : t48LF K)
    (hj : t48upv (t48αL ∘ zA) (s18tops Nv Dv) j = ![x, w, w, w, a, b, c, 0]) :
    s18Q (t48ι ∘ μ) (t48ι p) x a b c *
      s18bilV (fun a b ↦ t48ι (κ' a b)) (t48upv (t48αL ∘ zA) (s18tops Nv Dv) 0) = 0 := by
  have h := hR zA Nv Dv hD hS hlin j
  rw [hj, s18bilV_flat, s18aV_flat, zero_mul] at h
  rw [mul_comm]; exact h

end Face

/-! ## Clearing the denominators of the lower tops -/

section Clear

variable {R : Type*} [CommRing R]

/-- `s18Q` with tops `n/d`, times `d_a d_b d_c²`. -/
def s18Qh (μ : Fin 4 → R) (p x na nb nc da db dc : R) : R :=
  (nc - p * x * dc) * (μ 2 * (na * dc - nc * da) * db + μ 3 * (nb * dc - nc * db) * da) +
    (μ 2 + μ 3) * (na * dc - nc * da) * (nb * dc - nc * db)

/-- `K′` on the face vector `[x; w₁, w₂, w₃; n_a/d_a, n_b/d_b, n_c/d_c]`, times `d_a d_b d_c`. -/
def s18Bh (κ : Fin 2 → Fin 2 → R) (w1 w2 w3 na nb nc da db dc : R) : R :=
  (na * dc - nc * da) * db * (κ 0 0 * (w1 - w3) + κ 1 0 * (w2 - w3)) +
    (nb * dc - nc * db) * da * (κ 0 1 * (w1 - w3) + κ 1 1 * (w2 - w3))

theorem s18Qh_map {S : Type*} [CommRing S] (φ : R →+* S) (μ : Fin 4 → R) (p x na nb nc da db dc : R) :
    φ (s18Qh μ p x na nb nc da db dc) =
      s18Qh (φ ∘ μ) (φ p) (φ x) (φ na) (φ nb) (φ nc) (φ da) (φ db) (φ dc) := by
  simp [s18Qh]

theorem s18Bh_map {S : Type*} [CommRing S] (φ : R →+* S) (κ : Fin 2 → Fin 2 → R)
    (w1 w2 w3 na nb nc da db dc : R) :
    φ (s18Bh κ w1 w2 w3 na nb nc da db dc) =
      s18Bh (fun a b ↦ φ (κ a b)) (φ w1) (φ w2) (φ w3) (φ na) (φ nb) (φ nc) (φ da) (φ db) (φ dc) := by
  simp [s18Bh]

end Clear

section ClearF

variable {F : Type*} [Field F]

theorem s18Q_clear (μ : Fin 4 → F) (p x na nb nc da db dc : F) (ha : da ≠ 0) (hb : db ≠ 0)
    (hc : dc ≠ 0) :
    s18Q μ p x (na / da) (nb / db) (nc / dc) * (da * db * dc ^ 2) = s18Qh μ p x na nb nc da db dc := by
  simp only [s18Q, s18Qh]
  field_simp

theorem s18bil_clear (κ : Fin 2 → Fin 2 → F) (x w1 w2 w3 na nb nc da db dc : F) (ha : da ≠ 0)
    (hb : db ≠ 0) (hc : dc ≠ 0) :
    s18bilV κ ![x, w1, w2, w3, na / da, nb / db, nc / dc, 0] * (da * db * dc) =
      s18Bh κ w1 w2 w3 na nb nc da db dc := by
  simp only [s18bilV, s18Bh, Matrix.cons_val]
  field_simp

end ClearF

/-! ## The face vectors -/

theorem s18upv0 {R : Type*} [CommRing R] (z : Fin 11 → R) (τ : Fin 4 → R) :
    t48upv z τ 0 = ![z 1, z 5, z 6, z 7, τ 0, τ 1, τ 2, 0] := by
  ext k; fin_cases k <;> rfl
theorem s18upv1 {R : Type*} [CommRing R] (z : Fin 11 → R) (τ : Fin 4 → R) :
    t48upv z τ 1 = ![z 2, z 5, z 8, z 9, τ 0, τ 1, τ 3, 0] := by
  ext k; fin_cases k <;> rfl
theorem s18upv2 {R : Type*} [CommRing R] (z : Fin 11 → R) (τ : Fin 4 → R) :
    t48upv z τ 2 = ![z 3, z 6, z 8, z 10, τ 0, τ 2, τ 3, 0] := by
  ext k; fin_cases k <;> rfl
theorem s18upv3 {R : Type*} [CommRing R] (z : Fin 11 → R) (τ : Fin 4 → R) :
    t48upv z τ 3 = ![z 4, z 7, z 9, z 10, τ 1, τ 2, τ 3, 0] := by
  ext k; fin_cases k <;> rfl

theorem t48αL_ne_zero' {P : MvPolynomial (Fin 3) K} (h : P ≠ 0) : t48αL P ≠ 0 :=
  fun h0 ↦ h (t48αL_injective (by rw [h0, map_zero]))

theorem s18prodD_ne {D : Fin 4 → MvPolynomial (Fin 3) K} (hD : ∀ ℓ, D ℓ ≠ 0) (a b c d : ℕ) :
    D 0 ^ a * D 1 ^ b * D 2 ^ c * D 3 ^ d ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hD 0)) (pow_ne_zero _ (hD 1)))
    (pow_ne_zero _ (hD 2))) (pow_ne_zero _ (hD 3))

theorem s18coeff_add (p q : MvPolynomial (Fin 3) K) (m : Fin 3 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  simp [AddMonoidAlgebra.coeff_add]

theorem s18coeff_eq_zero {P : MvPolynomial (Fin 3) K} (h : P = 0) (m : Fin 3 →₀ ℕ) : P.coeff m = 0 := by
  rw [h]; simp [AddMonoidAlgebra.coeff_zero]

theorem s18forall4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ ℓ, P ℓ := by
  intro ℓ; fin_cases ℓ <;> assumption

/-! ## Clearing `𝒜` on a general face -/

section ClearA

variable {R : Type*} [CommRing R]

/-- `aForm μ p J` on `[x; w₁, w₂, w₃; n_a/d_a, n_b/d_b, n_c/d_c]`, times `d_a d_b d_c²`. -/
def s18Ah (μ : Fin 4 → R) (p : R) (J : Fin 2 → Fin 2 → R) (x w1 w2 w3 na nb nc da db dc : R) : R :=
  (nc - p * x * dc) * ((μ 0 * (w1 - w3) + μ 1 * (w2 - w3)) * da * db * dc +
      μ 2 * (na * dc - nc * da) * db + μ 3 * (nb * dc - nc * db) * da) +
    (μ 2 + μ 3) * (na * dc - nc * da) * (nb * dc - nc * db) +
    dc * ((J 0 0 * (w1 - w3) + J 1 0 * (w2 - w3)) * (na * dc - nc * da) * db +
      (J 0 1 * (w1 - w3) + J 1 1 * (w2 - w3)) * (nb * dc - nc * db) * da)

theorem s18Ah_map {S : Type*} [CommRing S] (φ : R →+* S) (μ : Fin 4 → R) (p : R)
    (J : Fin 2 → Fin 2 → R) (x w1 w2 w3 na nb nc da db dc : R) :
    φ (s18Ah μ p J x w1 w2 w3 na nb nc da db dc) =
      s18Ah (φ ∘ μ) (φ p) (fun a b ↦ φ (J a b)) (φ x) (φ w1) (φ w2) (φ w3) (φ na) (φ nb) (φ nc)
        (φ da) (φ db) (φ dc) := by
  simp [s18Ah]

end ClearA

theorem s18aV_clear {F : Type*} [Field F] (μ : Fin 4 → F) (p : F) (J : Fin 2 → Fin 2 → F)
    (x w1 w2 w3 na nb nc da db dc : F) (ha : da ≠ 0) (hb : db ≠ 0) (hc : dc ≠ 0) :
    s18aV μ p J ![x, w1, w2, w3, na / da, nb / db, nc / dc, 0] * (da * db * dc ^ 2) =
      s18Ah μ p J x w1 w2 w3 na nb nc da db dc := by
  simp only [s18aV, s18bilV, s18Ah, t48linV, Matrix.cons_val]
  field_simp

end

end IntegrableSystems.CubeType.O2ConjS1
