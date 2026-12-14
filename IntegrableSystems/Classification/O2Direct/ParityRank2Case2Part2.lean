module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Case2Part1

/-!
# Full-support exclusion and pullback helpers

Part 2 of `ParityRank2Case2`. Helpers live in `ParityRank2Case2Proof`; the original public theorem
retains its namespace and signature.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil O2ListLevelTwist O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

namespace ParityRank2Case2Proof

/-! ## 5. Case 2B (full support `{4, 5, 6}`: `v 0, v 1, v 2 ≠ 0`) ⇒ `False` -/

/-- Helper: if `D = f₄ ∂₄ + f₅ ∂₅ + f₆ ∂₆` annihilates `d.Phi` (equivalently `d.omega0 *ᵥ ![f₄, f₅, f₆] = 0`)
where each `f_{4+k}` depends only on `evenSlot3 k`, then `D(d.omega0 r k) = -(∂_{evenSlot3 k} f_{4+k}) * d.omega0 r k`,
hence `D(d.omega0 r₁ k / d.omega0 r₂ k) = 0` whenever `d.omega0 r₂ k ≠ 0`! -/
theorem deriv_op_omega0_ratio_eq_zero [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {f : Fin 3 → RatF (Fin 8) K}
    (hf_v : ∀ (k : Fin 3) (j : Fin 8), j ≠ ParityPencilData.evenSlot3 k → pderivFrac j (f k) = 0)
    (hkill : ∀ r : Fin 3, (d.omega0 *ᵥ f) r = 0)
    (r₁ r₂ k : Fin 3) (hne : d.omega0 r₂ k ≠ 0) :
    ∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 r₁ k / d.omega0 r₂ k) = 0 := by
  -- Step 1: `∑ m, f m * pderivFrac (evenSlot3 m) d.Phi = 0`!
  have hPhi0 : pderivFrac 0 d.Phi ≠ 0 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide)
  have hDPhi : ∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) d.Phi = 0 := by
    have hneg : ∀ m : Fin 3, pderivFrac (ParityPencilData.evenSlot3 m) d.Phi =
        -pderivFrac 0 d.Phi * (d.omega0 0 m + d.omega0 1 m * toRat (X 0) + d.omega0 2 m * toRat (X 0) ^ 2) := by
      intro m
      have h := d.neg_pderivFrac_Phi_div_zero hirr hvars m
      have h1 := (div_eq_iff hPhi0).mp h
      linear_combination -h1
    simp only [hneg]
    have hr : ∀ r : Fin 3, ∑ m : Fin 3, f m * d.omega0 r m = 0 := fun r ↦ by
      have h := hkill r
      simp only [mulVec, dotProduct, Fin.sum_univ_three] at h ⊢
      linear_combination h
    calc ∑ m : Fin 3, f m * (-pderivFrac 0 d.Phi *
            (d.omega0 0 m + d.omega0 1 m * toRat (X 0) + d.omega0 2 m * toRat (X 0) ^ 2))
        = -pderivFrac 0 d.Phi * (
            (∑ m : Fin 3, f m * d.omega0 0 m) +
            (∑ m : Fin 3, f m * d.omega0 1 m) * toRat (X 0) +
            (∑ m : Fin 3, f m * d.omega0 2 m) * toRat (X 0) ^ 2) := by
          simp only [Fin.sum_univ_three]; ring
      _ = 0 := by rw [hr 0, hr 1, hr 2]; ring
  -- Step 2: Differentiating `hDPhi` wrt `0` gives `D(∂₀ Φ) = 0`; wrt `s = evenSlot3 k` gives `D(∂_s Φ) = -(∂_s f k) * ∂_s Φ`!
  have hD_d0 : ∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (pderivFrac 0 d.Phi) = 0 := by
    have h := congrArg (pderivFrac 0) hDPhi
    rw [pderivFrac_zero, Fin.sum_univ_three] at h
    have hf00 : pderivFrac 0 (f 0) = 0 := hf_v 0 0 (by decide)
    have hf10 : pderivFrac 0 (f 1) = 0 := hf_v 1 0 (by decide)
    have hf20 : pderivFrac 0 (f 2) = 0 := hf_v 2 0 (by decide)
    rw [pderivFrac_add, pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
      hf00, hf10, hf20, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add,
      pderivFrac_comm 0 (ParityPencilData.evenSlot3 0),
      pderivFrac_comm 0 (ParityPencilData.evenSlot3 1),
      pderivFrac_comm 0 (ParityPencilData.evenSlot3 2)] at h
    rw [Fin.sum_univ_three]; exact h
  have hD_ds : ∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m)
      (pderivFrac (ParityPencilData.evenSlot3 k) d.Phi) =
      -pderivFrac (ParityPencilData.evenSlot3 k) (f k) * pderivFrac (ParityPencilData.evenSlot3 k) d.Phi := by
    have h := congrArg (pderivFrac (ParityPencilData.evenSlot3 k)) hDPhi
    rw [pderivFrac_zero] at h
    have hsum : pderivFrac (ParityPencilData.evenSlot3 k)
        (∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) d.Phi) =
        ∑ m : Fin 3, (pderivFrac (ParityPencilData.evenSlot3 k) (f m) * pderivFrac (ParityPencilData.evenSlot3 m) d.Phi +
          f m * pderivFrac (ParityPencilData.evenSlot3 m) (pderivFrac (ParityPencilData.evenSlot3 k) d.Phi)) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, pderivFrac_add, pderivFrac_add,
        pderivFrac_mul, pderivFrac_mul, pderivFrac_mul,
        pderivFrac_comm (ParityPencilData.evenSlot3 k) (ParityPencilData.evenSlot3 0),
        pderivFrac_comm (ParityPencilData.evenSlot3 k) (ParityPencilData.evenSlot3 1),
        pderivFrac_comm (ParityPencilData.evenSlot3 k) (ParityPencilData.evenSlot3 2)]
    rw [hsum, Finset.sum_add_distrib] at h
    have hfirst : ∑ m : Fin 3, pderivFrac (ParityPencilData.evenSlot3 k) (f m) *
        pderivFrac (ParityPencilData.evenSlot3 m) d.Phi =
        pderivFrac (ParityPencilData.evenSlot3 k) (f k) * pderivFrac (ParityPencilData.evenSlot3 k) d.Phi := by
      rw [Finset.sum_eq_single k]
      · intro m _ hmk
        have hne_s : ParityPencilData.evenSlot3 k ≠ ParityPencilData.evenSlot3 m := by
          fin_cases k <;> fin_cases m <;> simp_all [ParityPencilData.evenSlot3]
        rw [hf_v m _ hne_s, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hfirst] at h
    linear_combination h
  -- Step 3: Apply `D` to `-∂_s Φ / ∂₀ Φ = ∑ r, omega0 r k * X₀^r`, giving `D(omega0 r k) = -(∂_s f k) * omega0 r k`!
  have hD_ratio : ∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m)
      (-pderivFrac (ParityPencilData.evenSlot3 k) d.Phi / pderivFrac 0 d.Phi) =
      -pderivFrac (ParityPencilData.evenSlot3 k) (f k) *
        (-pderivFrac (ParityPencilData.evenSlot3 k) d.Phi / pderivFrac 0 d.Phi) := by
    have hexp : ∀ m : Fin 3, pderivFrac (ParityPencilData.evenSlot3 m)
        (-pderivFrac (ParityPencilData.evenSlot3 k) d.Phi / pderivFrac 0 d.Phi) =
        (-pderivFrac (ParityPencilData.evenSlot3 m) (pderivFrac (ParityPencilData.evenSlot3 k) d.Phi) * pderivFrac 0 d.Phi -
         (-pderivFrac (ParityPencilData.evenSlot3 k) d.Phi) * pderivFrac (ParityPencilData.evenSlot3 m) (pderivFrac 0 d.Phi)) /
        pderivFrac 0 d.Phi ^ 2 := fun m ↦ by
      rw [pderivFrac_div, pderivFrac_neg]
    simp only [hexp]
    calc ∑ m : Fin 3, f m * ((-pderivFrac (ParityPencilData.evenSlot3 m) (pderivFrac (ParityPencilData.evenSlot3 k) d.Phi) *
            pderivFrac 0 d.Phi -
            (-pderivFrac (ParityPencilData.evenSlot3 k) d.Phi) *
            pderivFrac (ParityPencilData.evenSlot3 m) (pderivFrac 0 d.Phi)) / pderivFrac 0 d.Phi ^ 2)
        = (-(∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m)
              (pderivFrac (ParityPencilData.evenSlot3 k) d.Phi)) * pderivFrac 0 d.Phi +
            pderivFrac (ParityPencilData.evenSlot3 k) d.Phi *
            (∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (pderivFrac 0 d.Phi))) /
          pderivFrac 0 d.Phi ^ 2 := by
          simp only [Fin.sum_univ_three]; field_simp [hPhi0]; ring
      _ = -pderivFrac (ParityPencilData.evenSlot3 k) (f k) *
            (-pderivFrac (ParityPencilData.evenSlot3 k) d.Phi / pderivFrac 0 d.Phi) := by
          rw [hD_ds, hD_d0]; field_simp [hPhi0]; ring
  rw [d.neg_pderivFrac_Phi_div_zero hirr hvars k] at hD_ratio
  have hx0_d : ∀ m : Fin 3, pderivFrac (ParityPencilData.evenSlot3 m) (toRat (X (0 : Fin 8) : MvPolynomial (Fin 8) K)) = 0 :=
    fun m ↦ by
      rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by fin_cases m <;> decide), toRat_zero]
  have hD_quad :
      (∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 0 k) +
        pderivFrac (ParityPencilData.evenSlot3 k) (f k) * d.omega0 0 k) +
      (∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 1 k) +
        pderivFrac (ParityPencilData.evenSlot3 k) (f k) * d.omega0 1 k) * toRat (X 0) +
      (∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 2 k) +
        pderivFrac (ParityPencilData.evenSlot3 k) (f k) * d.omega0 2 k) * toRat (X 0) ^ 2 = 0 := by
    simp only [pderivFrac_add, pderivFrac_mul, sq, hx0_d, mul_zero, add_zero] at hD_ratio
    simp only [Fin.sum_univ_three] at hD_ratio ⊢
    linear_combination hD_ratio
  -- Extract coefficients of `X₀^r` (since every coefficient has `pderivFrac 0 = 0`, differentiate wrt `0` twice!).
  have hfree0 : ∀ r : Fin 3,
      pderivFrac 0 (∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 r k) +
        pderivFrac (ParityPencilData.evenSlot3 k) (f k) * d.omega0 r k) = 0 := fun r ↦ by
    have h0m : pderivFrac 0 (d.omega0 r k) = 0 := omega0_pderivFrac_eq_zero d hirr hvars r k (by decide)
    have hf00 : pderivFrac 0 (f 0) = 0 := hf_v 0 0 (by decide)
    have hf10 : pderivFrac 0 (f 1) = 0 := hf_v 1 0 (by decide)
    have hf20 : pderivFrac 0 (f 2) = 0 := hf_v 2 0 (by decide)
    have hfk0 : pderivFrac 0 (f k) = 0 := hf_v k 0 (by fin_cases k <;> decide)
    simp only [Fin.sum_univ_three, pderivFrac_add, pderivFrac_mul, hf00, hf10, hf20,
      pderivFrac_comm 0 (ParityPencilData.evenSlot3 _), hfk0, h0m, pderivFrac_zero,
      zero_mul, mul_zero, add_zero]
  have hD_om : ∀ r : Fin 3,
      ∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 r k) =
      -pderivFrac (ParityPencilData.evenSlot3 k) (f k) * d.omega0 r k := by
    obtain ⟨h0, h1, h2⟩ := poly_deg2_eq_zero_of_pderivFrac 0 (hfree0 0) (hfree0 1) (hfree0 2) hD_quad
    intro r; fin_cases r
    · change ∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 0 k) =
        -pderivFrac (ParityPencilData.evenSlot3 k) (f k) * d.omega0 0 k; linear_combination h0
    · change ∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 1 k) =
        -pderivFrac (ParityPencilData.evenSlot3 k) (f k) * d.omega0 1 k; linear_combination h1
    · change ∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 2 k) =
        -pderivFrac (ParityPencilData.evenSlot3 k) (f k) * d.omega0 2 k; linear_combination h2
  -- Step 4: Quotient rule on `d.omega0 r₁ k / d.omega0 r₂ k`!
  have hquot : ∀ m : Fin 3, pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 r₁ k / d.omega0 r₂ k) =
      (pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 r₁ k) * d.omega0 r₂ k -
       d.omega0 r₁ k * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 r₂ k)) / d.omega0 r₂ k ^ 2 := fun m ↦
    pderivFrac_div _ _ _
  simp only [hquot]
  calc ∑ m : Fin 3, f m * ((pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 r₁ k) * d.omega0 r₂ k -
          d.omega0 r₁ k * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 r₂ k)) / d.omega0 r₂ k ^ 2)
      = ((∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 r₁ k)) * d.omega0 r₂ k -
         d.omega0 r₁ k * (∑ m : Fin 3, f m * pderivFrac (ParityPencilData.evenSlot3 m) (d.omega0 r₂ k))) /
        d.omega0 r₂ k ^ 2 := by
        simp only [Fin.sum_univ_three]; field_simp [hne]; ring
    _ = 0 := by rw [hD_om r₁, hD_om r₂]; ring

set_option maxHeartbeats 800000 in
theorem false_of_support_456 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {r₁ r₂ k₁ k₂ : Fin 3} {v : Fin 3 → RatF (Fin 8) K}
    (hmin : d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁ ≠ 0)
    (hmv : ∀ r : Fin 3, (d.omega0 *ᵥ v) r = 0)
    (hv_pd : ∀ k : Fin 3, ∀ j ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac j (v k) = 0)
    (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0) (hv2 : v 2 ≠ 0)
    {w V0 V1 : Fin 6 → RatF (Fin 8) K}
    (hw_ne : ∃ m : Fin 6, w m ≠ 0)
    (hw_om : ∀ ℓ : Fin 4, ∀ r : Fin 3, (omega0At d ℓ *ᵥ (fun k ↦ w (edgeSlot ℓ k))) r = 0)
    (hV0_om : ∀ ℓ : Fin 4, (omega0At d ℓ *ᵥ (fun k ↦ V0 (edgeSlot ℓ k))) r₁ = 1 ∧
                           (omega0At d ℓ *ᵥ (fun k ↦ V0 (edgeSlot ℓ k))) r₂ = 0)
    (hV1_om : ∀ ℓ : Fin 4, (omega0At d ℓ *ᵥ (fun k ↦ V1 (edgeSlot ℓ k))) r₁ = 0 ∧
                           (omega0At d ℓ *ᵥ (fun k ↦ V1 (edgeSlot ℓ k))) r₂ = 1) :
    False := by
  -- Step 1: Proportionality on every face `ℓ` gives `w m ≠ 0` for all `m` and `v = c * (f(X4), f(X5), f(X6))`!
  have hprop : ∀ (ℓ : Fin 4) (i j : Fin 3),
      ratPerm2 (loPerm2 ℓ) (v i) * w (edgeSlot ℓ j) =
      ratPerm2 (loPerm2 ℓ) (v j) * w (edgeSlot ℓ i) := by
    intro ℓ i j
    set σ := ratPerm2 (K := K) (loPerm2 ℓ)
    have hM_eq : ∀ r k, omega0At d ℓ r k = σ (d.omega0 r k) := fun r k ↦ by
      rw [omega0At_eq_map_loPerm2 d ℓ]; rfl
    have hmin_l : σ (d.omega0 r₁ k₁) * σ (d.omega0 r₂ k₂) - σ (d.omega0 r₁ k₂) * σ (d.omega0 r₂ k₁) ≠ 0 := by
      rw [← map_mul, ← map_mul, ← map_sub]; exact (map_ne_zero σ).mpr hmin
    have hk12 : k₁ ≠ k₂ := fun h ↦ hmin (by subst h; ring)
    set k₃ := thirdFin3 k₁ k₂
    obtain ⟨hk31, hk32, hk_all⟩ := thirdFin3_spec hk12
    have hsum3 : ∀ (f : Fin 3 → RatF (Fin 8) K), ∑ k : Fin 3, f k = f k₁ + f k₂ + f k₃ := fun f ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp_all [k₃, thirdFin3, Fin.sum_univ_three] <;> ring
    have hmv_l : ∀ r : Fin 3, σ (d.omega0 r k₁) * σ (v k₁) + σ (d.omega0 r k₂) * σ (v k₂) +
        σ (d.omega0 r k₃) * σ (v k₃) = 0 := fun r ↦ by
      have h0 := congrArg σ (hmv r)
      simp only [mulVec, dotProduct, hsum3, map_add, map_mul, map_zero] at h0; exact h0
    have hz_l : ∀ r : Fin 3, σ (d.omega0 r k₁) * w (edgeSlot ℓ k₁) + σ (d.omega0 r k₂) * w (edgeSlot ℓ k₂) +
        σ (d.omega0 r k₃) * w (edgeSlot ℓ k₃) = 0 := fun r ↦ by
      have h0 := hw_om ℓ r
      simp only [mulVec, dotProduct, hsum3, hM_eq] at h0; exact h0
    have hrel_k : ∀ k : Fin 3, σ (v k₃) * w (edgeSlot ℓ k) = σ (v k) * w (edgeSlot ℓ k₃) := by
      intro k
      have heq1 : σ (d.omega0 r₁ k₁) * (σ (v k₃) * w (edgeSlot ℓ k₁) - σ (v k₁) * w (edgeSlot ℓ k₃)) +
          σ (d.omega0 r₁ k₂) * (σ (v k₃) * w (edgeSlot ℓ k₂) - σ (v k₂) * w (edgeSlot ℓ k₃)) = 0 := by
        linear_combination σ (v k₃) * hz_l r₁ - w (edgeSlot ℓ k₃) * hmv_l r₁
      have heq2 : σ (d.omega0 r₂ k₁) * (σ (v k₃) * w (edgeSlot ℓ k₁) - σ (v k₁) * w (edgeSlot ℓ k₃)) +
          σ (d.omega0 r₂ k₂) * (σ (v k₃) * w (edgeSlot ℓ k₂) - σ (v k₂) * w (edgeSlot ℓ k₃)) = 0 := by
        linear_combination σ (v k₃) * hz_l r₂ - w (edgeSlot ℓ k₃) * hmv_l r₂
      rcases hk_all k with hk | hk | hk
      · rw [hk]
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (σ (d.omega0 r₁ k₁) * σ (d.omega0 r₂ k₂) -
            σ (d.omega0 r₁ k₂) * σ (d.omega0 r₂ k₁)) * _ = 0 by
          linear_combination σ (d.omega0 r₂ k₂) * heq1 - σ (d.omega0 r₁ k₂) * heq2)).resolve_left hmin_l)
      · rw [hk]
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (σ (d.omega0 r₁ k₁) * σ (d.omega0 r₂ k₂) -
            σ (d.omega0 r₁ k₂) * σ (d.omega0 r₂ k₁)) * _ = 0 by
          linear_combination -σ (d.omega0 r₂ k₁) * heq1 + σ (d.omega0 r₁ k₁) * heq2)).resolve_left hmin_l)
      · rw [hk]
    have hv3_ne : σ (v k₃) ≠ 0 := (map_ne_zero σ).mpr (by
      have hk3 : k₃ = 0 ∨ k₃ = 1 ∨ k₃ = 2 := by omega
      rcases hk3 with h | h | h <;> rw [h] <;> assumption)
    apply mul_left_cancel₀ hv3_ne
    calc σ (v k₃) * (σ (v i) * w (edgeSlot ℓ j)) = σ (v i) * (σ (v k₃) * w (edgeSlot ℓ j)) := by ring
      _ = σ (v i) * (σ (v j) * w (edgeSlot ℓ k₃)) := by rw [hrel_k j]
      _ = σ (v j) * (σ (v i) * w (edgeSlot ℓ k₃)) := by ring
      _ = σ (v j) * (σ (v k₃) * w (edgeSlot ℓ i)) := by rw [← hrel_k i]
      _ = σ (v k₃) * (σ (v j) * w (edgeSlot ℓ i)) := by ring
  have hw_all_ne : ∀ m : Fin 6, w m ≠ 0 := by
    have hstep : ∀ (ℓ : Fin 4) (i j : Fin 3), w (edgeSlot ℓ i) = 0 → w (edgeSlot ℓ j) = 0 := by
      intro ℓ i j hwi
      have hp := hprop ℓ i j
      rw [hwi, mul_zero] at hp
      exact (mul_eq_zero.mp hp).resolve_left ((map_ne_zero (ratPerm2 (K := K) (loPerm2 ℓ))).mpr (by fin_cases i <;> assumption))
    have h0_imp : w 0 = 0 → ∀ m : Fin 6, w m = 0 := fun h0 ↦ by
      have h1 : w 1 = 0 := hstep 0 0 1 h0
      have h3 : w 3 = 0 := hstep 0 0 2 h0
      have h2 : w 2 = 0 := hstep 1 0 1 h0
      have h4 : w 4 = 0 := hstep 1 0 2 h0
      have h5 : w 5 = 0 := hstep 2 0 2 h1
      intro m; fin_cases m <;> assumption
    intro m hm
    have h0 : w 0 = 0 := by
      fin_cases m
      · exact hm
      · exact hstep 0 1 0 hm
      · exact hstep 1 1 0 hm
      · exact hstep 0 2 0 hm
      · exact hstep 1 2 0 hm
      · exact hstep 0 1 0 (hstep 2 2 0 hm)
    obtain ⟨m', hm'⟩ := hw_ne
    exact hm' (h0_imp h0 m')
  -- Ratios `R1 := v 1 / v 0` and `R2 := v 2 / v 0`:
  set R1 : RatF (Fin 8) K := v 1 / v 0
  set R2 : RatF (Fin 8) K := v 2 / v 0
  have hR1_ne : R1 ≠ 0 := div_ne_zero hv1 hv0
  have hR2_ne : R2 ≠ 0 := div_ne_zero hv2 hv0
  have hR1_pd : ∀ j ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac j R1 = 0 := fun j hj ↦ by
    simp only [R1, pderivFrac_div, hv_pd 1 j hj, hv_pd 0 j hj, zero_mul, mul_zero, sub_self, zero_div]
  have hR2_pd : ∀ j ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac j R2 = 0 := fun j hj ↦ by
    simp only [R2, pderivFrac_div, hv_pd 2 j hj, hv_pd 0 j hj, zero_mul, mul_zero, sub_self, zero_div]
  have hw_rat1 : ∀ ℓ : Fin 4, w (edgeSlot ℓ 1) / w (edgeSlot ℓ 0) = ratPerm2 (loPerm2 ℓ) R1 := fun ℓ ↦ by
    have hp := hprop ℓ 0 1
    simp only [R1, map_div₀]
    rw [div_eq_div_iff (hw_all_ne _) ((map_ne_zero (ratPerm2 (K := K) (loPerm2 ℓ))).mpr hv0)]
    linear_combination hp
  have hw_rat2 : ∀ ℓ : Fin 4, w (edgeSlot ℓ 2) / w (edgeSlot ℓ 0) = ratPerm2 (loPerm2 ℓ) R2 := fun ℓ ↦ by
    have hp := hprop ℓ 0 2
    simp only [R2, map_div₀]
    rw [div_eq_div_iff (hw_all_ne _) ((map_ne_zero (ratPerm2 (K := K) (loPerm2 ℓ))).mpr hv0)]
    linear_combination hp
  -- Cocycle `lo2(R1) * lo0(R1) = lo1(R1)` ⇒ `R1` is free of `6`!
  have hcoc1 : ratPerm2 (loPerm2 2) R1 * ratPerm2 (loPerm2 0) R1 = ratPerm2 (loPerm2 1) R1 := by
    rw [← hw_rat1 2, ← hw_rat1 0, ← hw_rat1 1]
    change (w 2 / w 1) * (w 1 / w 0) = w 2 / w 0
    field_simp [hw_all_ne 0, hw_all_ne 1]
  have hR1_d6 : pderivFrac 6 R1 = 0 := by
    have h := congrArg (pderivFrac 4) hcoc1
    rw [pderivFrac_mul, pderivFrac_ratPerm2, pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
    have h2 : (loPerm2 2).symm 4 = 2 := by decide
    have h0 : (loPerm2 0).symm 4 = 6 := by decide
    have h1 : (loPerm2 1).symm 4 = 1 := by decide
    rw [h2, h0, h1, hR1_pd 2 (by decide), hR1_pd 1 (by decide), map_zero, map_zero, zero_mul, zero_add] at h
    have hne : ratPerm2 (loPerm2 2) R1 ≠ 0 := (map_ne_zero _).mpr hR1_ne
    exact (ratPerm2 (loPerm2 0)).injective (by rw [map_zero]; exact (mul_eq_zero.mp h).resolve_left hne)
  -- Wait: from `lo2(R1) = lo1(R1) / lo0(R1)`, `lo2(R1)` is free of `1` ⇒ `R1(X4, X5) = f(X5) / f(X4)`!
  -- Actually let `f := ratPerm2 (Equiv.swap 4 5) (ratPerm2 (loPerm2 0) R1)`? Simpler:
  -- Define `f4 : RatF (Fin 8) K := ratPerm2 (Equiv.swap 4 5) R1`? No, `R1` has vars in `{4, 5}`, wait:
  -- We can just use `w 0 / w 1`... NO! `lo0(R1) = w 1 / w 0` depends on `(1, 2)` (NOT `4, 5, 6`)!
  -- Even simpler: `pderivFrac 5 (R1)` vs `pderivFrac 4 (R1)` via `hcoc1` gives:
  -- `lo0` maps `4 ↦ 1, 5 ↦ 2`; `lo1` maps `4 ↦ 1, 5 ↦ 3`; `lo2` maps `4 ↦ 2, 5 ↦ 3`!
  -- So `lo2(R1) = lo1(R1) / lo0(R1)` ⇒ `d/d(X1) (lo1(R1) / lo0(R1)) = 0` ⇒
  -- `lo1(d4 R1 / R1) = lo0(d4 R1 / R1)` ⇒ `d4 R1 / R1` depends ONLY on `X4`!
  -- WAIT: EVEN BETTER! Set `F(X4) := ratPerm2 (Equiv.swap 5 1) ...`? NO!
  -- `pderivFrac 4 (lo0 R1 / lo1 R1) = ...` — even simpler: pick a constant point `t0 ∈ K` where `R1` is defined,
  -- OR just prove directly from `hcoc1` that `∃ f : RatF (Fin 8) K, f ≠ 0 ∧ (∀ j ≠ 4, pderivFrac j f = 0) ∧ R1 = s5 f / f ∧ R2 = s6 f / f`!
  -- Wait: HOW do we construct `f` in `{4}` from `R1` in `{4, 5}` with `lo2(R1) * lo0(R1) = lo1(R1)`?
  -- Write `R1 = P(X4, X5) / Q(X4, X5)` with `P, Q ∈ K[X4, X5]` (`Q ≠ 0`).
  -- Pick `a ∈ K` where `P(a, X5) ≠ 0` and `Q(a, X5) ≠ 0` (exists since `K` is infinite, `CharZero K`!)
  -- and set `f(X4) := P(a, X4) / Q(a, X4)`!!
  -- Then evaluating `X1 := a` in `lo2(R1) * lo0(R1) = lo1(R1)` (with `X2 ↦ X4, X3 ↦ X5`) gives `R1(X4, X5) = f(X5) / f(X4)` IN 10 LINES!!
  have hf_ex : ∃ f : RatF (Fin 8) K, f ≠ 0 ∧ (∀ j : Fin 8, j ≠ 4 → pderivFrac j f = 0) ∧
      R1 = ratPerm2 (Equiv.swap 4 5) f / f ∧ R2 = ratPerm2 (Equiv.swap 4 6) f / f := by
    obtain ⟨P, Q, hQ0, _hrel, hPv, hQv, hR1_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero (S := {4, 5}) (f := R1) fun j hj ↦ by
      by_cases hj6 : j = 6
      · subst hj6; exact hR1_d6
      · exact hR1_pd j (fun hm ↦ by
          have : j = 4 ∨ j = 5 ∨ j = 6 := by simp at hm; exact hm
          rcases this with rfl | rfl | rfl
          · exact hj (by decide)
          · exact hj (by decide)
          · exact hj6 rfl)
    have hP0 : P ≠ 0 := fun h ↦ hR1_ne (by rw [hR1_eq, h, toRat_zero, zero_div])
    -- Pick `a : K` such that `P(a, X5) ≠ 0` and `Q(a, X5) ≠ 0` (i.e. `aeval (update X 4 (C a)) (P * Q) ≠ 0`)!
    have hPQ0 : P * Q ≠ 0 := mul_ne_zero hP0 hQ0
    have ha_ex : ∃ a : K, aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (C a)) (P * Q) ≠ 0 := by
      by_contra hall; push Not at hall
      have hze : ∀ z : Fin 8 → K, MvPolynomial.eval z (P * Q) = 0 := fun z ↦ by
        have hcomp : (MvPolynomial.aeval z).comp
            (aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (C (z 4)))) =
            MvPolynomial.aeval z := by
          apply MvPolynomial.algHom_ext; intro i
          by_cases hi : i = 4
          · subst hi; simp
          · simp [hi]
        have h := congrArg (MvPolynomial.aeval z) (hall (z 4))
        rw [map_zero, ← AlgHom.comp_apply, hcomp] at h
        exact h
      exact hPQ0 (MvPolynomial.funext fun z ↦ by rw [hze z, map_zero])
    obtain ⟨a, ha⟩ := ha_ex
    let ev4a : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
      aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (C a))
    have hPa : ev4a P ≠ 0 := fun h ↦ ha (by rw [map_mul, h, zero_mul])
    have hQa : ev4a Q ≠ 0 := fun h ↦ ha (by rw [map_mul, h, mul_zero])
    have hev_vars : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4, 5} → (ev4a R).vars ⊆ {5} := by
      intro R hR
      have hmem : R ∈ supported K ({4, 5} : Set (Fin 8)) := mem_supported.mpr fun v hv ↦ by
        have := hR (Finset.mem_coe.mp hv); simp at this ⊢; exact this
      rw [supported_eq_adjoin_X] at hmem
      have hmem' : ev4a R ∈ supported K ({5} : Set (Fin 8)) := by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨s, hs, rfl⟩
          rcases hs with rfl | rfl
          · simp only [ev4a, aeval_X, Function.update_self]
            exact Subalgebra.algebraMap_mem _ a
          · simp only [ev4a, aeval_X, Function.update_of_ne (by decide : (5 : Fin 8) ≠ 4)]
            exact X_mem_supported.mpr (Set.mem_singleton 5)
        · intro c; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
        · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
        · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy
      intro v hv
      have := mem_supported.mp hmem' (Finset.mem_coe.mpr hv)
      exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp this)
    let f : RatF (Fin 8) K := toRat (rename (Equiv.swap 4 5) (ev4a P)) / toRat (rename (Equiv.swap 4 5) (ev4a Q))
    have hfa_ne : rename (Equiv.swap (4 : Fin 8) 5) (ev4a P) ≠ 0 :=
      fun h0 ↦ hPa (rename_injective _ (Equiv.swap (4 : Fin 8) 5).injective (h0.trans (map_zero _).symm))
    have hfq_ne : rename (Equiv.swap (4 : Fin 8) 5) (ev4a Q) ≠ 0 :=
      fun h0 ↦ hQa (rename_injective _ (Equiv.swap (4 : Fin 8) 5).injective (h0.trans (map_zero _).symm))
    have hf_ne : f ≠ 0 := div_ne_zero (toRat_ne_zero_iff.mpr hfa_ne) (toRat_ne_zero_iff.mpr hfq_ne)
    have hf_v : ∀ j : Fin 8, j ≠ 4 → pderivFrac j f = 0 := fun j hj ↦ by
      refine pderivFrac_eq_zero_of_notMem_vars hfq_ne ?_ ?_
      · intro hm; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have h5 := mem_singleton.mp (hev_vars P hPv hs); subst h5; exact hj (by decide)
      · intro hm; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have h5 := mem_singleton.mp (hev_vars Q hQv hs); subst h5; exact hj (by decide)
    -- Clear denominators of `hcoc1` and evaluate `X 1 := a, X 2 := X 4, X 3 := X 5`!
    have hcoc_poly :
        rename (loPerm2 2) P * rename (loPerm2 0) P * rename (loPerm2 1) Q =
        rename (loPerm2 1) P * rename (loPerm2 2) Q * rename (loPerm2 0) Q := by
      rw [hR1_eq] at hcoc1
      simp only [map_div₀, ratPerm2_toRat] at hcoc1
      have hQ0_0 : toRat (rename (loPerm2 0) Q) ≠ 0 := toRat_ne_zero_iff.mpr (fun h0 ↦ hQ0 (rename_injective _ (loPerm2 0).injective (h0.trans (map_zero _).symm)))
      have hQ0_1 : toRat (rename (loPerm2 1) Q) ≠ 0 := toRat_ne_zero_iff.mpr (fun h0 ↦ hQ0 (rename_injective _ (loPerm2 1).injective (h0.trans (map_zero _).symm)))
      have hQ0_2 : toRat (rename (loPerm2 2) Q) ≠ 0 := toRat_ne_zero_iff.mpr (fun h0 ↦ hQ0 (rename_injective _ (loPerm2 2).injective (h0.trans (map_zero _).symm)))
      apply toRat_injective
      simp only [toRat_mul]
      field_simp [hQ0_0, hQ0_1, hQ0_2] at hcoc1
      linear_combination hcoc1
    let ψ : Fin 8 → MvPolynomial (Fin 8) K := ![X 0, C a, X 4, X 5, X 4, X 5, X 6, X 7]
    have hψ_lo2 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4, 5} → aeval ψ (rename (loPerm2 2) R) = R := by
      intro R hR; rw [aeval_rename]
      conv_rhs => rw [← aeval_X_left_apply R]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 := by have := hR hs; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    have hψ_lo0 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4, 5} →
        aeval ψ (rename (loPerm2 0) R) = rename (Equiv.swap 4 5) (ev4a R) := by
      intro R hR
      rw [aeval_rename]
      have hcomp : (rename (Equiv.swap (4 : Fin 8) 5)).comp ev4a =
          aeval (fun s ↦ rename (Equiv.swap (4 : Fin 8) 5) (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (C a) s)) := by
        apply MvPolynomial.algHom_ext; intro i; simp [ev4a]
      rw [← AlgHom.comp_apply, hcomp]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 := by have := hR hs; simp at this; exact this
      rcases this with rfl | rfl <;> simp [ψ, loPerm2, loPerm2Fun]
    have hψ_lo1 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4, 5} →
        aeval ψ (rename (loPerm2 1) R) = ev4a R := by
      intro R hR; rw [aeval_rename]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 := by have := hR hs; simp at this; exact this
      rcases this with rfl | rfl <;> simp [ψ, loPerm2, loPerm2Fun]
    have hev := congrArg (aeval ψ) hcoc_poly
    simp only [map_mul, hψ_lo2 P hPv, hψ_lo2 Q hQv, hψ_lo0 P hPv, hψ_lo0 Q hQv, hψ_lo1 P hPv, hψ_lo1 Q hQv] at hev
    have hs5_f : ratPerm2 (Equiv.swap 4 5) f = toRat (ev4a P) / toRat (ev4a Q) := by
      simp only [f, map_div₀, ratPerm2_toRat, rename_rename]
      rw [show (Equiv.swap (4 : Fin 8) 5 ∘ Equiv.swap 4 5 : Fin 8 → Fin 8) = id from funext fun x ↦ Equiv.swap_apply_self _ _ _,
        rename_id_apply, rename_id_apply]
    have hR1_f : R1 = ratPerm2 (Equiv.swap 4 5) f / f := by
      rw [hR1_eq, hs5_f]
      simp only [f]
      have h1 := toRat_ne_zero_iff.mpr hQ0; have h2 := toRat_ne_zero_iff.mpr hQa
      have h3 := toRat_ne_zero_iff.mpr hfa_ne; have h4 := toRat_ne_zero_iff.mpr hfq_ne
      field_simp [h1, h2, h3, h4]
      have hto := congrArg (toRat (K := K)) hev
      simp only [toRat_mul] at hto; linear_combination hto
    -- Now prove `R2 = ratPerm2 (swap 4 6) f / f` from `w 4 / w 3 = (w 4 / w 0) / (w 3 / w 0)` and `w 5 / w 3`!
    have hcoc2 : ratPerm2 (loPerm2 3) R1 * ratPerm2 (loPerm2 0) R2 = ratPerm2 (loPerm2 1) R2 := by
      rw [← hw_rat1 3, ← hw_rat2 0, ← hw_rat2 1]
      change (w 4 / w 3) * (w 3 / w 0) = w 4 / w 0
      field_simp [hw_all_ne 0, hw_all_ne 3]
    have hcoc3 : ratPerm2 (loPerm2 3) R2 * ratPerm2 (loPerm2 0) R2 =
        ratPerm2 (loPerm2 2) R2 * ratPerm2 (loPerm2 0) R1 := by
      rw [← hw_rat2 3, ← hw_rat2 0, ← hw_rat2 2, ← hw_rat1 0]
      change (w 5 / w 3) * (w 3 / w 0) = (w 5 / w 1) * (w 1 / w 0)
      field_simp [hw_all_ne 0, hw_all_ne 1, hw_all_ne 3]
    have hlo3_id : ∀ x : RatF (Fin 8) K, ratPerm2 (loPerm2 3) x = x := fun x ↦ by
      have hid : loPerm2 3 = Equiv.refl (Fin 8) := by ext y; rfl
      rw [hid]; exact ratPerm2_refl x
    rw [hlo3_id] at hcoc2 hcoc3
    -- From `hcoc3`: `R2` is free of `5` (since `lo0`, `lo2` map `{4,5,6}` into `{1,2,4}` and `{2,3,6}`, neither hits `5`!)
    have hR2_d5 : pderivFrac 5 R2 = 0 := by
      have h := congrArg (pderivFrac 5) hcoc3
      rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_ratPerm2, pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
      have hs0 : (loPerm2 0).symm 5 = 1 := by decide
      have hs2 : (loPerm2 2).symm 5 = 3 := by decide
      rw [hs0, hs2, hR2_pd 1 (by decide), hR2_pd 3 (by decide), hR1_pd 1 (by decide),
        map_zero, map_zero, mul_zero, mul_zero, zero_mul, add_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero _).mpr hR2_ne)
    -- From `hcoc2`: `R1 * lo0(R2) = lo1(R2)`. Substitute `R1 = s5 f / f`, so `(f(5)/f(4)) * lo0(R2) = lo1(R2)`!
    -- Wait: differentiate `lo1(R2) = (s5 f / f) * lo0(R2)` wrt `4` and `5`? Even simpler:
    -- `lo0` maps `4 ↦ 1, 6 ↦ 4`; `lo1` maps `4 ↦ 1, 6 ↦ 5`; `lo2` maps `4 ↦ 2, 6 ↦ 6`!
    -- Set `T := R2 * f / ratPerm2 (Equiv.swap 4 6) f`!
    -- Check `T` has `pderivFrac s T = 0` for all `s`, AND `T = 1` from `hcoc3`!
    set s5 := ratPerm2 (K := K) (Equiv.swap 4 5)
    set s6 := ratPerm2 (K := K) (Equiv.swap 4 6)
    set T : RatF (Fin 8) K := R2 * f / s6 f
    have hT_ne : T ≠ 0 := div_ne_zero (mul_ne_zero hR2_ne hf_ne) ((map_ne_zero s6).mpr hf_ne)
    have hf_lo : ∀ (ℓ : Fin 4) (s : Fin 8),
        ratPerm2 (loPerm2 ℓ) (ratPerm2 (Equiv.swap 4 s) f) = ratPerm2 (Equiv.swap 4 (loPerm2 ℓ s)) f := fun ℓ s ↦ by
      rw [ratPerm2_comp]
      refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hf_v j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
      intro j hj; have h4 := mem_singleton.mp hj; subst h4; simp
    have hf_lo4 : ∀ ℓ : Fin 4, ratPerm2 (loPerm2 ℓ) f = ratPerm2 (Equiv.swap 4 (loPerm2 ℓ 4)) f := fun ℓ ↦ by
      refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hf_v j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
      intro j hj; have h4 := mem_singleton.mp hj; subst h4; simp
    have hT_01 : ratPerm2 (loPerm2 0) T = ratPerm2 (loPerm2 1) T := by
      simp only [T, s6, map_div₀, map_mul, hf_lo4, hf_lo]
      have h04 : loPerm2 0 4 = 1 := rfl; have h06 : loPerm2 0 6 = 4 := rfl
      have h14 : loPerm2 1 4 = 1 := rfl; have h16 : loPerm2 1 6 = 5 := rfl
      rw [h04, h06, h14, h16, Equiv.swap_self, ratPerm2_refl, ← hcoc2, hR1_f]
      have hf5 : ratPerm2 (Equiv.swap (4 : Fin 8) 5) f ≠ 0 := (map_ne_zero _).mpr hf_ne
      field_simp [hf_ne, hf5]; ring
    -- From `hT_01`: `T` is free of `6` (since `lo0` maps `6 ↦ 4`, `lo1` maps `{4,6} ↦ {1,5}` missing `4`)!
    have hT_pd : ∀ j ∉ ({4, 6} : Finset (Fin 8)), pderivFrac j T = 0 := fun j hj ↦ by
      have hj4 : j ≠ 4 := fun h ↦ by subst h; exact hj (by decide)
      have hj6 : j ≠ 6 := fun h ↦ by subst h; exact hj (by decide)
      have hR2j : pderivFrac j R2 = 0 := by
        by_cases hj5 : j = 5
        · subst hj5; exact hR2_d5
        · exact hR2_pd j (fun hm ↦ by
            have : j = 4 ∨ j = 5 ∨ j = 6 := by simp at hm; exact hm
            rcases this with rfl | rfl | rfl <;> first | exact hj4 rfl | exact hj5 rfl | exact hj6 rfl)
      have hs6f : pderivFrac j (s6 f) = 0 := by
        rw [pderivFrac_ratPerm2]
        have hne4 : (Equiv.swap (4 : Fin 8) 6).symm j ≠ 4 := fun h ↦ hj6 (by
          have := congrArg (Equiv.swap (4 : Fin 8) 6) h; simpa using this)
        rw [hf_v _ hne4, map_zero]
      simp only [T, pderivFrac_div, pderivFrac_mul, hR2j, hf_v j hj4, hs6f,
        zero_mul, mul_zero, add_zero, sub_self, zero_div]
    have hT_d6 : pderivFrac 6 T = 0 := by
      have h := congrArg (pderivFrac 4) hT_01
      rw [pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
      have hs0 : (loPerm2 0).symm 4 = 6 := by decide
      have hs1 : (loPerm2 1).symm 4 = 1 := by decide
      rw [hs0, hs1, hT_pd 1 (by decide), map_zero] at h
      exact (ratPerm2 (loPerm2 0)).injective (h.trans (map_zero _).symm)
    -- From `hcoc3`: `T * lo0(T) = lo2(T)`!
    have hT_02 : T * ratPerm2 (loPerm2 0) T = ratPerm2 (loPerm2 2) T := by
      simp only [T, s6, map_div₀, map_mul, hf_lo4, hf_lo]
      have h04 : loPerm2 0 4 = 1 := rfl; have h05 : loPerm2 0 5 = 2 := rfl; have h06 : loPerm2 0 6 = 4 := rfl
      have h24 : loPerm2 2 4 = 2 := rfl; have h26 : loPerm2 2 6 = 6 := rfl
      rw [h04, h06, h24, h26, Equiv.swap_self, ratPerm2_refl]
      simp only [hR1_f, s5, map_div₀, hf_lo4, hf_lo, h04, h05] at hcoc3
      change R2 * ratPerm2 (loPerm2 0) R2 = _ at hcoc3
      have hf1 : ratPerm2 (Equiv.swap (4 : Fin 8) 1) f ≠ 0 := (map_ne_zero _).mpr hf_ne
      have hf6 : ratPerm2 (Equiv.swap (4 : Fin 8) 6) f ≠ 0 := (map_ne_zero _).mpr hf_ne
      have hmul : R2 * f / ratPerm2 (Equiv.swap 4 6) f * (ratPerm2 (loPerm2 0) R2 * ratPerm2 (Equiv.swap 4 1) f / f) =
          (R2 * ratPerm2 (loPerm2 0) R2) * ratPerm2 (Equiv.swap 4 1) f / ratPerm2 (Equiv.swap 4 6) f := by
        field_simp [hf_ne, hf6]
      rw [hmul, hcoc3]; field_simp [hf1, hf6]
    -- Differentiating `hT_02` wrt `4`: `T' * lo0(T) = 0` (since `lo0` maps `4 ↦ 1`, `lo2` maps `4 ↦ 2`, both miss `4`!)
    have hT_d4 : pderivFrac 4 T = 0 := by
      have h := congrArg (pderivFrac 4) hT_02
      rw [pderivFrac_mul, pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
      have hs0 : (loPerm2 0).symm 4 = 6 := by decide
      have hs2 : (loPerm2 2).symm 4 = 2 := by decide
      rw [hs0, hs2, hT_d6, hT_pd 2 (by decide), map_zero, map_zero, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero _).mpr hT_ne)
    obtain ⟨cT, hcT⟩ := exists_const_all2 (f := T) fun j ↦ by
      by_cases hj4 : j = 4
      · subst hj4; exact hT_d4
      · by_cases hj6 : j = 6
        · subst hj6; exact hT_d6
        · exact hT_pd j (fun hm ↦ by
            have : j = 4 ∨ j = 6 := by simp at hm; exact hm
            rcases this with rfl | rfl <;> first | exact hj4 rfl | exact hj6 rfl)
    rw [hcT, ratPerm2_algebraMap, ratPerm2_algebraMap] at hT_02
    have hT1 : T = 1 := by
      rw [hcT]; have hc_ne : algebraMap K (RatF (Fin 8) K) cT ≠ 0 := hcT ▸ hT_ne
      have hfac : algebraMap K (RatF (Fin 8) K) cT * (algebraMap K (RatF (Fin 8) K) cT - 1) = 0 := by
        linear_combination hT_02
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc_ne)
    refine ⟨f, hf_ne, hf_v, hR1_f, ?_⟩
    have hf6 : s6 f ≠ 0 := (map_ne_zero _).mpr hf_ne
    have : R2 * f / s6 f = 1 := hT1
    field_simp [hf_ne, hf6] at this ⊢; linear_combination this
  obtain ⟨f, hf_ne, hf_v, hR1_f, hR2_f⟩ := hf_ex
  set s5 := ratPerm2 (K := K) (Equiv.swap 4 5)
  set s6 := ratPerm2 (K := K) (Equiv.swap 4 6)
  let fvec : Fin 3 → RatF (Fin 8) K := ![f, s5 f, s6 f]
  have hfvec_ne : ∀ k : Fin 3, fvec k ≠ 0 := fun k ↦ by
    fin_cases k <;> simp only [fvec]
    · exact hf_ne
    · exact (map_ne_zero s5).mpr hf_ne
    · exact (map_ne_zero s6).mpr hf_ne
  have hfvec_v : ∀ (k : Fin 3) (j : Fin 8), j ≠ ParityPencilData.evenSlot3 k → pderivFrac j (fvec k) = 0 := by
    intro k j hj
    fin_cases k
    · exact hf_v j hj
    · change pderivFrac j (ratPerm2 (Equiv.swap (4 : Fin 8) 5) f) = 0
      rw [pderivFrac_ratPerm2, hf_v _ (fun h ↦ hj (by have := congrArg (Equiv.swap (4 : Fin 8) 5) h; simpa [ParityPencilData.evenSlot3] using this)), map_zero]
    · change pderivFrac j (ratPerm2 (Equiv.swap (4 : Fin 8) 6) f) = 0
      rw [pderivFrac_ratPerm2, hf_v _ (fun h ↦ hj (by have := congrArg (Equiv.swap (4 : Fin 8) 6) h; simpa [ParityPencilData.evenSlot3] using this)), map_zero]
  have hkill_f : ∀ r : Fin 3, (d.omega0 *ᵥ fvec) r = 0 := fun r ↦ by
    have h := hmv r
    simp only [mulVec, dotProduct, Fin.sum_univ_three] at h ⊢
    have hv1' : v 1 = v 0 * (s5 f / f) := by rw [← hR1_f]; simp only [R1]; field_simp [hv0]
    have hv2' : v 2 = v 0 * (s6 f / f) := by rw [← hR2_f]; simp only [R2]; field_simp [hv0]
    rw [hv1', hv2'] at h
    change d.omega0 r 0 * f + d.omega0 r 1 * s5 f + d.omega0 r 2 * s6 f = 0
    have hfac : (v 0 / f) * (d.omega0 r 0 * f + d.omega0 r 1 * s5 f + d.omega0 r 2 * s6 f) = 0 := by
      field_simp [hf_ne] at h ⊢; linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left (div_ne_zero hv0 hf_ne)
  -- Step 2: Define `N(i, k) = d.omega0 r_{i+1} k * fvec k` (`N(i, 0) + N(i, 1) + N(i, 2) = 0`)!
  -- Show the `2 × 2` submatrix `N_sub := [[N(0,1), N(0,2)], [N(1,1), N(1,2)]]` is invertible!
  let N : Fin 2 → Fin 3 → RatF (Fin 8) K := fun i k ↦
    (if i = 0 then d.omega0 r₁ k else d.omega0 r₂ k) * fvec k
  have hN_sum : ∀ i : Fin 2, N i 0 + N i 1 + N i 2 = 0 := fun i ↦ by
    fin_cases i
    · change d.omega0 r₁ 0 * fvec 0 + d.omega0 r₁ 1 * fvec 1 + d.omega0 r₁ 2 * fvec 2 = 0
      simpa only [mulVec, dotProduct, Fin.sum_univ_three] using hkill_f r₁
    · change d.omega0 r₂ 0 * fvec 0 + d.omega0 r₂ 1 * fvec 1 + d.omega0 r₂ 2 * fvec 2 = 0
      simpa only [mulVec, dotProduct, Fin.sum_univ_three] using hkill_f r₂
  have hN_det_ne : N 0 1 * N 1 2 - N 0 2 * N 1 1 ≠ 0 := by
    -- Since `N i 0 = -N i 1 - N i 2`, ALL THREE `2 × 2` minors of `N` are equal up to sign!
    intro h0
    have h01 : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by
      have s0 := hN_sum 0; have s1 := hN_sum 1; linear_combination N 1 1 * s0 - N 0 1 * s1 + h0
    have h02 : N 0 0 * N 1 2 - N 0 2 * N 1 0 = 0 := by
      have s0 := hN_sum 0; have s1 := hN_sum 1; linear_combination N 1 2 * s0 - N 0 2 * s1 - h0
    have hfac : (d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁) *
        (fvec k₁ * fvec k₂) = 0 := by
      have hN0 : ∀ k, N 0 k = d.omega0 r₁ k * fvec k := fun _ ↦ rfl
      have hN1 : ∀ k, N 1 k = d.omega0 r₂ k * fvec k := fun _ ↦ rfl
      simp only [hN0, hN1] at h0 h01 h02
      fin_cases k₁ <;> fin_cases k₂
      · ring
      · change (d.omega0 r₁ 0 * d.omega0 r₂ 1 - d.omega0 r₁ 1 * d.omega0 r₂ 0) * (fvec 0 * fvec 1) = 0; linear_combination h01
      · change (d.omega0 r₁ 0 * d.omega0 r₂ 2 - d.omega0 r₁ 2 * d.omega0 r₂ 0) * (fvec 0 * fvec 2) = 0; linear_combination h02
      · change (d.omega0 r₁ 1 * d.omega0 r₂ 0 - d.omega0 r₁ 0 * d.omega0 r₂ 1) * (fvec 1 * fvec 0) = 0; linear_combination -h01
      · ring
      · change (d.omega0 r₁ 1 * d.omega0 r₂ 2 - d.omega0 r₁ 2 * d.omega0 r₂ 1) * (fvec 1 * fvec 2) = 0; linear_combination h0
      · change (d.omega0 r₁ 2 * d.omega0 r₂ 0 - d.omega0 r₁ 0 * d.omega0 r₂ 2) * (fvec 2 * fvec 0) = 0; linear_combination -h02
      · change (d.omega0 r₁ 2 * d.omega0 r₂ 1 - d.omega0 r₁ 1 * d.omega0 r₂ 2) * (fvec 2 * fvec 1) = 0; linear_combination -h0
      · ring
    exact hmin ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero (hfvec_ne k₁) (hfvec_ne k₂)))
  -- Step 3: Shift `V0, V1` by `w` so `Z0 0 = Z1 0 = 0` where `Z_i m = V_i' m / f(X (1+m))`!
  let fe : Fin 6 → RatF (Fin 8) K := fun m ↦ ratPerm2 (Equiv.swap 4 ⟨1 + m.val, by omega⟩) f
  have hfe_ne : ∀ m : Fin 6, fe m ≠ 0 := fun m ↦ (map_ne_zero _).mpr hf_ne
  have hfe_lo : ∀ (ℓ : Fin 4) (k : Fin 3), ratPerm2 (loPerm2 ℓ) (fvec k) = fe (edgeSlot ℓ k) := by
    intro ℓ k
    have h1 : ∀ s : Fin 8, ratPerm2 (loPerm2 ℓ) (ratPerm2 (Equiv.swap 4 s) f) =
        ratPerm2 (Equiv.swap 4 (loPerm2 ℓ s)) f := fun s ↦ by
      rw [ratPerm2_comp]
      refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hf_v j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
      intro j hj; have h4 := mem_singleton.mp hj; subst h4; simp
    have h2 : ratPerm2 (loPerm2 ℓ) f = ratPerm2 (Equiv.swap 4 (loPerm2 ℓ 4)) f := by
      refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hf_v j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
      intro j hj; have h4 := mem_singleton.mp hj; subst h4; simp
    fin_cases ℓ <;> fin_cases k
    all_goals first | exact h2 | exact h1 5 | exact h1 6
  let Z : Fin 2 → Fin 6 → RatF (Fin 8) K := fun i m ↦
    let V := if i = 0 then V0 else V1
    (V m - (V 0 / w 0) * w m) / fe m
  have hZ0 : ∀ i : Fin 2, Z i 0 = 0 := fun i ↦ by
    simp only [Z]; rw [div_mul_cancel₀ _ (hw_all_ne 0), sub_self, zero_div]
  -- On every face `ℓ = (e_a, e_b, e_c)`: `N_ℓ(j, 1) * (Z i b - Z i a) + N_ℓ(j, 2) * (Z i c - Z i a) = δ_{j, i}`!
  have hZ_eq : ∀ (ℓ : Fin 4) (i j : Fin 2),
      ratPerm2 (loPerm2 ℓ) (N j 1) * (Z i (edgeSlot ℓ 1) - Z i (edgeSlot ℓ 0)) +
      ratPerm2 (loPerm2 ℓ) (N j 2) * (Z i (edgeSlot ℓ 2) - Z i (edgeSlot ℓ 0)) =
      if j = i then 1 else 0 := by
    intro ℓ i j
    set σ := ratPerm2 (K := K) (loPerm2 ℓ)
    have hsum_l : σ (N j 0) + σ (N j 1) + σ (N j 2) = 0 := by
      have := congrArg σ (hN_sum j); simpa only [map_add, map_zero] using this
    have hV : ∀ (V : Fin 6 → RatF (Fin 8) K),
        σ (N j 0) * ((V (edgeSlot ℓ 0) - (V 0 / w 0) * w (edgeSlot ℓ 0)) / fe (edgeSlot ℓ 0)) +
        σ (N j 1) * ((V (edgeSlot ℓ 1) - (V 0 / w 0) * w (edgeSlot ℓ 1)) / fe (edgeSlot ℓ 1)) +
        σ (N j 2) * ((V (edgeSlot ℓ 2) - (V 0 / w 0) * w (edgeSlot ℓ 2)) / fe (edgeSlot ℓ 2)) =
        (omega0At d ℓ *ᵥ (fun k ↦ V (edgeSlot ℓ k))) (if j = 0 then r₁ else r₂) := by
      intro V
      have hterm : ∀ k : Fin 3, σ (N j k) * ((V (edgeSlot ℓ k) - (V 0 / w 0) * w (edgeSlot ℓ k)) / fe (edgeSlot ℓ k)) =
          omega0At d ℓ (if j = 0 then r₁ else r₂) k * (V (edgeSlot ℓ k) - (V 0 / w 0) * w (edgeSlot ℓ k)) := fun k ↦ by
        simp only [N, map_mul]
        rw [mul_div_assoc', mul_right_comm, show σ (fvec k) = fe (edgeSlot ℓ k) from hfe_lo ℓ k,
          mul_div_cancel_right₀ _ (hfe_ne (edgeSlot ℓ k))]
        rw [omega0At_eq_map_loPerm2 d ℓ]; split_ifs <;> rfl
      rw [hterm 0, hterm 1, hterm 2]
      have hw0 := hw_om ℓ (if j = 0 then r₁ else r₂)
      simp only [mulVec, dotProduct, Fin.sum_univ_three] at hw0 ⊢
      linear_combination -(V 0 / w 0) * hw0
    have hlhs : σ (N j 1) * (Z i (edgeSlot ℓ 1) - Z i (edgeSlot ℓ 0)) +
        σ (N j 2) * (Z i (edgeSlot ℓ 2) - Z i (edgeSlot ℓ 0)) =
        σ (N j 0) * Z i (edgeSlot ℓ 0) + σ (N j 1) * Z i (edgeSlot ℓ 1) + σ (N j 2) * Z i (edgeSlot ℓ 2) := by
      linear_combination -Z i (edgeSlot ℓ 0) * hsum_l
    rw [hlhs]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      simp only [Z, ↓reduceIte, fin2_one_eq_zero_iff]
    · rw [hV V0]; exact (hV0_om ℓ).1
    · rw [hV V0]; exact (hV0_om ℓ).2
    · rw [hV V1]; exact (hV1_om ℓ).1
    · rw [hV V1]; exact (hV1_om ℓ).2
  -- Step 4: Invert `N_sub` (`invN0 i = (N_sub^{-1})_{0, i}`, `invN1 i = (N_sub^{-1})_{1, i}`)!
  set ΔN := N 0 1 * N 1 2 - N 0 2 * N 1 1
  let invN0 : Fin 2 → RatF (Fin 8) K := fun i ↦ if i = 0 then N 1 2 / ΔN else -N 0 2 / ΔN
  let invN1 : Fin 2 → RatF (Fin 8) K := fun i ↦ if i = 0 then -N 1 1 / ΔN else N 0 1 / ΔN
  have hinv_eq : ∀ (ℓ : Fin 4) (i : Fin 2),
      Z i (edgeSlot ℓ 1) - Z i (edgeSlot ℓ 0) = ratPerm2 (loPerm2 ℓ) (invN0 i) ∧
      Z i (edgeSlot ℓ 2) - Z i (edgeSlot ℓ 0) = ratPerm2 (loPerm2 ℓ) (invN1 i) := by
    intro ℓ i
    set σ := ratPerm2 (K := K) (loPerm2 ℓ)
    have h0 := hZ_eq ℓ i 0; have h1 := hZ_eq ℓ i 1
    have hΔ_l : σ ΔN ≠ 0 := (map_ne_zero σ).mpr hN_det_ne
    have hΔ_exp : σ ΔN = σ (N 0 1) * σ (N 1 2) - σ (N 0 2) * σ (N 1 1) := by
      simp only [ΔN, map_sub, map_mul]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    rcases hfin2 i with rfl | rfl <;>
      simp only [invN0, invN1, ↓reduceIte, fin2_one_eq_zero_iff, h01_ne, map_div₀, map_neg] at h0 h1 ⊢
    · constructor
      · field_simp [hΔ_l]; rw [hΔ_exp]; linear_combination σ (N 1 2) * h0 - σ (N 0 2) * h1
      · field_simp [hΔ_l]; rw [hΔ_exp]; linear_combination -σ (N 1 1) * h0 + σ (N 0 1) * h1
    · constructor
      · field_simp [hΔ_l]; rw [hΔ_exp]; linear_combination σ (N 1 2) * h0 - σ (N 0 2) * h1
      · field_simp [hΔ_l]; rw [hΔ_exp]; linear_combination -σ (N 1 1) * h0 + σ (N 0 1) * h1
  -- Deduce `invN0 i` is free of `6` and `invN1 i` is free of `5`, and `invN0 i (x, y) = g_i(y) - g_i(x)`!
  have hinv_pd : ∀ (i : Fin 2) (j : Fin 8), j ∉ ({4, 5, 6} : Finset (Fin 8)) →
      pderivFrac j (invN0 i) = 0 ∧ pderivFrac j (invN1 i) = 0 := by
    intro i j hj
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hN_pd : ∀ a k, pderivFrac j (N a k) = 0 := fun a k ↦ by
      have hfk : pderivFrac j (fvec k) = 0 := hfvec_v k j (fun h ↦ hj (by fin_cases k <;> simp_all [ParityPencilData.evenSlot3]))
      have hom : ∀ r, pderivFrac j (d.omega0 r k) = 0 := fun r ↦ omega0_pderivFrac_eq_zero d hirr hvars r k hj
      rcases hfin2 a with rfl | rfl <;>
        simp only [N, ↓reduceIte, fin2_one_eq_zero_iff, pderivFrac_mul, hom, hfk, zero_mul, mul_zero, add_zero]
    have hΔ0 : pderivFrac j ΔN = 0 := by
      simp only [ΔN, pderivFrac_sub, pderivFrac_mul, hN_pd, zero_mul, mul_zero, add_zero, sub_self]
    rcases hfin2 i with rfl | rfl <;> constructor <;>
      simp only [invN0, invN1, ↓reduceIte, fin2_one_eq_zero_iff, pderivFrac_div, pderivFrac_neg, hN_pd, hΔ0, zero_mul, mul_zero, sub_self, neg_zero, zero_div]
  have hadd0 : ∀ i : Fin 2,
      ratPerm2 (loPerm2 2) (invN0 i) = ratPerm2 (loPerm2 1) (invN0 i) - ratPerm2 (loPerm2 0) (invN0 i) := fun i ↦ by
    have a0 := (hinv_eq 0 i).1; have a1 := (hinv_eq 1 i).1; have a2 := (hinv_eq 2 i).1
    change Z i 1 - Z i 0 = _ at a0; change Z i 2 - Z i 0 = _ at a1; change Z i 2 - Z i 1 = _ at a2
    linear_combination -a2 + a1 - a0
  have hadd1 : ∀ i : Fin 2,
      ratPerm2 (loPerm2 3) (invN0 i) = ratPerm2 (loPerm2 1) (invN1 i) - ratPerm2 (loPerm2 0) (invN1 i) := fun i ↦ by
    have a0 := (hinv_eq 0 i).2; have a1 := (hinv_eq 1 i).2; have a3 := (hinv_eq 3 i).1
    change Z i 3 - Z i 0 = _ at a0; change Z i 4 - Z i 0 = _ at a1; change Z i 4 - Z i 3 = _ at a3
    linear_combination -a3 + a1 - a0
  have hinv0_d6 : ∀ i : Fin 2, pderivFrac 6 (invN0 i) = 0 := fun i ↦ by
    have h := congrArg (pderivFrac 4) (hadd0 i)
    rw [pderivFrac_sub, pderivFrac_ratPerm2, pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
    have hs2 : (loPerm2 2).symm 4 = 2 := by decide
    have hs1 : (loPerm2 1).symm 4 = 1 := by decide
    have hs0 : (loPerm2 0).symm 4 = 6 := by decide
    rw [hs2, hs1, hs0, (hinv_pd i 2 (by decide)).1, (hinv_pd i 1 (by decide)).1, map_zero, map_zero, zero_sub] at h
    exact (ratPerm2 (loPerm2 0)).injective (by rw [map_zero]; exact neg_eq_zero.mp h.symm)
  -- From `hadd0`: `d/d1` gives `lo1(d4 invN0) = lo0(d4 invN0)` ⇒ `d4 invN0` is free of `5`, hence depends ONLY on `4`!
  -- And `d/d5` of `lo3(invN0) = lo1(invN1) - lo0(invN1)` gives `d5 invN0 = lo1(d6 invN1)`!
  -- Wait: EVEN SIMPLER! Since `invN0` is free of `6` and `lo2(invN0) = lo1(invN0) - lo0(invN0)`:
  -- Evaluate `X 1 := a` in `lo2(invN0) = lo1(invN0) - lo0(invN0)` just like `R1` to get `invN0 i = s5 (g i) - g i`!
  -- AND THEN `hadd1` gives `invN1 i = s6 (g i) - g i` in 5 lines!!
  have hg_ex : ∀ i : Fin 2, ∃ g : RatF (Fin 8) K,
      (∀ j : Fin 8, j ≠ 4 → pderivFrac j g = 0) ∧
      invN0 i = s5 g - g ∧ invN1 i = s6 g - g := by
    intro i
    obtain ⟨P, Q, hQ0, _hrel, hPv, hQv, hinv0_eq⟩ := exists_vars_subset_of_pderivFrac_eq_zero (S := {4, 5}) (f := invN0 i) fun j hj ↦ by
      by_cases hj6 : j = 6
      · subst hj6; exact hinv0_d6 i
      · exact (hinv_pd i j (fun hm ↦ by
          have : j = 4 ∨ j = 5 ∨ j = 6 := by simp at hm; exact hm
          rcases this with rfl | rfl | rfl
          · exact hj (by decide)
          · exact hj (by decide)
          · exact hj6 rfl)).1
    have ha_ex : ∃ a : K, aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (C a)) Q ≠ 0 := by
      by_contra hall; push Not at hall
      have hze : ∀ z : Fin 8 → K, MvPolynomial.eval z Q = 0 := fun z ↦ by
        have hcomp : (MvPolynomial.aeval z).comp
            (aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (C (z 4)))) =
            MvPolynomial.aeval z := by
          apply MvPolynomial.algHom_ext; intro k
          by_cases hk : k = 4
          · subst hk; simp
          · simp [hk]
        have h := congrArg (MvPolynomial.aeval z) (hall (z 4))
        rw [map_zero, ← AlgHom.comp_apply, hcomp] at h
        exact h
      exact hQ0 (MvPolynomial.funext fun z ↦ by rw [hze z, map_zero])
    obtain ⟨a, ha⟩ := ha_ex
    let ev4a : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 8) K :=
      aeval (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (C a))
    have hev_vars : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4, 5} → (ev4a R).vars ⊆ {5} := by
      intro R hR v hv
      obtain ⟨s, hs, hvs⟩ := mem_vars_aeval hv
      have hs45 : s = 4 ∨ s = 5 := by have := hR hs; simp at this; exact this
      rcases hs45 with rfl | rfl
      · simp [] at hvs
      · simp [] at hvs; exact mem_singleton.mpr hvs
    let g : RatF (Fin 8) K := toRat (rename (Equiv.swap 4 5) (ev4a P)) / toRat (rename (Equiv.swap 4 5) (ev4a Q))
    have hgq_ne : rename (Equiv.swap (4 : Fin 8) 5) (ev4a Q) ≠ 0 :=
      fun h0 ↦ ha (rename_injective _ (Equiv.swap (4 : Fin 8) 5).injective (h0.trans (map_zero _).symm))
    have hg_v : ∀ j : Fin 8, j ≠ 4 → pderivFrac j g = 0 := fun j hj ↦ by
      refine pderivFrac_eq_zero_of_notMem_vars hgq_ne ?_ ?_
      · intro hm; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have h5 := mem_singleton.mp (hev_vars P hPv hs); subst h5; exact hj (by decide)
      · intro hm; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        have h5 := mem_singleton.mp (hev_vars Q hQv hs); subst h5; exact hj (by decide)
    have hadd_poly :
        rename (loPerm2 2) P * rename (loPerm2 1) Q * rename (loPerm2 0) Q =
        (rename (loPerm2 1) P * rename (loPerm2 0) Q - rename (loPerm2 0) P * rename (loPerm2 1) Q) *
          rename (loPerm2 2) Q := by
      have h := hadd0 i
      rw [hinv0_eq] at h
      simp only [map_div₀, ratPerm2_toRat] at h
      have hQ0_0 : toRat (rename (loPerm2 0) Q) ≠ 0 := toRat_ne_zero_iff.mpr (fun h0 ↦ hQ0 (rename_injective _ (loPerm2 0).injective (h0.trans (map_zero _).symm)))
      have hQ0_1 : toRat (rename (loPerm2 1) Q) ≠ 0 := toRat_ne_zero_iff.mpr (fun h0 ↦ hQ0 (rename_injective _ (loPerm2 1).injective (h0.trans (map_zero _).symm)))
      have hQ0_2 : toRat (rename (loPerm2 2) Q) ≠ 0 := toRat_ne_zero_iff.mpr (fun h0 ↦ hQ0 (rename_injective _ (loPerm2 2).injective (h0.trans (map_zero _).symm)))
      apply toRat_injective
      simp only [toRat_mul, toRat_sub]
      field_simp [hQ0_0, hQ0_1, hQ0_2] at h
      linear_combination h
    let ψ : Fin 8 → MvPolynomial (Fin 8) K := ![X 0, C a, X 4, X 5, X 4, X 5, X 6, X 7]
    have hψ_lo2 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4, 5} → aeval ψ (rename (loPerm2 2) R) = R := by
      intro R hR; rw [aeval_rename]
      conv_rhs => rw [← aeval_X_left_apply R]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 := by have := hR hs; simp at this; exact this
      rcases this with rfl | rfl <;> rfl
    have hψ_lo0 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4, 5} →
        aeval ψ (rename (loPerm2 0) R) = rename (Equiv.swap 4 5) (ev4a R) := by
      intro R hR
      rw [aeval_rename]
      have hcomp : (rename (Equiv.swap (4 : Fin 8) 5)).comp ev4a =
          aeval (fun s ↦ rename (Equiv.swap (4 : Fin 8) 5) (Function.update (X : Fin 8 → MvPolynomial (Fin 8) K) 4 (C a) s)) := by
        apply MvPolynomial.algHom_ext; intro i; simp [ev4a]
      rw [← AlgHom.comp_apply, hcomp]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 := by have := hR hs; simp at this; exact this
      rcases this with rfl | rfl <;> simp [ψ, loPerm2, loPerm2Fun]
    have hψ_lo1 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4, 5} →
        aeval ψ (rename (loPerm2 1) R) = ev4a R := by
      intro R hR; rw [aeval_rename]
      refine aeval_congr_vars fun s hs ↦ ?_
      have : s = 4 ∨ s = 5 := by have := hR hs; simp at this; exact this
      rcases this with rfl | rfl <;> simp [ψ, loPerm2, loPerm2Fun]
    have hev := congrArg (aeval ψ) hadd_poly
    simp only [map_mul, map_sub, hψ_lo2 P hPv, hψ_lo2 Q hQv, hψ_lo0 P hPv, hψ_lo0 Q hQv, hψ_lo1 P hPv, hψ_lo1 Q hQv] at hev
    have hs5_g : s5 g = toRat (ev4a P) / toRat (ev4a Q) := by
      simp only [g, s5, map_div₀, ratPerm2_toRat, rename_rename]
      rw [show (Equiv.swap (4 : Fin 8) 5 ∘ Equiv.swap 4 5 : Fin 8 → Fin 8) = id from funext fun x ↦ Equiv.swap_apply_self _ _ _,
        rename_id_apply, rename_id_apply]
    have hinv0_g : invN0 i = s5 g - g := by
      rw [hinv0_eq, hs5_g]; simp only [g]
      have h1 := toRat_ne_zero_iff.mpr hQ0; have h2 := toRat_ne_zero_iff.mpr ha
      have h3 := toRat_ne_zero_iff.mpr hgq_ne
      rw [div_sub_div _ _ h2 h3, div_eq_div_iff h1 (mul_ne_zero h2 h3)]
      have hto := congrArg (toRat (K := K)) hev
      simp only [toRat_mul, toRat_sub] at hto; linear_combination hto
    -- Now prove `invN1 i = s6 g - g` using `D := invN1 i - (s6 g - g)`!
    set E : RatF (Fin 8) K := invN1 i - (s6 g - g)
    have hg_lo : ∀ (ℓ : Fin 4) (s : Fin 8),
        ratPerm2 (loPerm2 ℓ) (ratPerm2 (Equiv.swap 4 s) g) = ratPerm2 (Equiv.swap 4 (loPerm2 ℓ s)) g := fun ℓ s ↦ by
      rw [ratPerm2_comp]
      refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hg_v j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
      intro j hj; have h4 := mem_singleton.mp hj; subst h4; simp
    have hg_lo4 : ∀ ℓ : Fin 4, ratPerm2 (loPerm2 ℓ) g = ratPerm2 (Equiv.swap 4 (loPerm2 ℓ 4)) g := fun ℓ ↦ by
      refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hg_v j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
      intro j hj; have h4 := mem_singleton.mp hj; subst h4; simp
    have hE_01 : ratPerm2 (loPerm2 1) E = ratPerm2 (loPerm2 0) E := by
      have h1 := hadd1 i
      have hlo3_id : ratPerm2 (loPerm2 3) (invN0 i) = invN0 i := by
        have hid : loPerm2 3 = Equiv.refl (Fin 8) := by ext y; rfl
        rw [hid]; exact ratPerm2_refl _
      rw [hlo3_id, hinv0_g] at h1
      simp only [E, s5, s6, map_sub, hg_lo4, hg_lo] at h1 ⊢
      have h04 : loPerm2 0 4 = 1 := rfl; have h06 : loPerm2 0 6 = 4 := rfl
      have h14 : loPerm2 1 4 = 1 := rfl; have h16 : loPerm2 1 6 = 5 := rfl
      rw [h04, h06, h14, h16, Equiv.swap_self, ratPerm2_refl g]
      linear_combination -h1
    -- Also `lo3(invN1) = (Z i 5 - Z i 3) = (Z i 5 - Z i 1) + (Z i 1 - Z i 0) - (Z i 3 - Z i 0) = lo2(invN1) + lo0(invN0) - lo0(invN1)`!
    have hE_02 : E + ratPerm2 (loPerm2 0) E = ratPerm2 (loPerm2 2) E := by
      have a0 := (hinv_eq 0 i).1; have b0 := (hinv_eq 0 i).2
      have b2 := (hinv_eq 2 i).2; have b3 := (hinv_eq 3 i).2
      change Z i 1 - Z i 0 = _ at a0; change Z i 3 - Z i 0 = _ at b0
      change Z i 5 - Z i 1 = _ at b2; change Z i 5 - Z i 3 = _ at b3
      have hlo3_id : ratPerm2 (loPerm2 3) (invN1 i) = invN1 i := by
        have hid : loPerm2 3 = Equiv.refl (Fin 8) := by ext y; rfl
        rw [hid]; exact ratPerm2_refl _
      rw [hlo3_id] at b3
      have hsum_inv : invN1 i + ratPerm2 (loPerm2 0) (invN1 i) =
          ratPerm2 (loPerm2 2) (invN1 i) + ratPerm2 (loPerm2 0) (invN0 i) := by
        linear_combination -b3 - b0 + b2 + a0
      rw [hinv0_g] at hsum_inv
      simp only [E, s5, s6, map_sub, hg_lo4, hg_lo] at hsum_inv ⊢
      have h04 : loPerm2 0 4 = 1 := rfl; have h05 : loPerm2 0 5 = 2 := rfl; have h06 : loPerm2 0 6 = 4 := rfl
      have h24 : loPerm2 2 4 = 2 := rfl; have h26 : loPerm2 2 6 = 6 := rfl
      rw [h04, h05] at hsum_inv
      rw [h04, h06, h24, h26, Equiv.swap_self, ratPerm2_refl g]
      linear_combination hsum_inv
    have hE_pd : ∀ j ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac j E = 0 := fun j hj ↦ by
      have hj4 : j ≠ 4 := fun h ↦ hj (by subst h; decide)
      have hj6 : j ≠ 6 := fun h ↦ hj (by subst h; decide)
      have hs6g : pderivFrac j (s6 g) = 0 := by
        rw [pderivFrac_ratPerm2, hg_v _ (fun h ↦ hj6 (by have := congrArg (Equiv.swap (4 : Fin 8) 6) h; simpa using this)), map_zero]
      simp only [E, pderivFrac_sub, (hinv_pd i j hj).2, hs6g, hg_v j hj4, sub_self]
    have hE_d5 : pderivFrac 5 E = 0 := by
      have h := congrArg (pderivFrac 5) hE_02
      rw [pderivFrac_add, pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
      have hs0 : (loPerm2 0).symm 5 = 1 := by decide
      have hs2 : (loPerm2 2).symm 5 = 3 := by decide
      rw [hs0, hs2, hE_pd 1 (by decide), hE_pd 3 (by decide), map_zero, map_zero, add_zero] at h; exact h
    have hE_d6 : pderivFrac 6 E = 0 := by
      have h := congrArg (pderivFrac 4) hE_01
      rw [pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
      have hs1 : (loPerm2 1).symm 4 = 1 := by decide
      have hs0 : (loPerm2 0).symm 4 = 6 := by decide
      rw [hs1, hs0, hE_pd 1 (by decide), map_zero] at h
      exact (ratPerm2 (loPerm2 0)).injective (h.symm.trans (map_zero _).symm)
    have hE_d4 : pderivFrac 4 E = 0 := by
      have h := congrArg (pderivFrac 4) hE_02
      rw [pderivFrac_add, pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
      have hs0 : (loPerm2 0).symm 4 = 6 := by decide
      have hs2 : (loPerm2 2).symm 4 = 2 := by decide
      rw [hs0, hs2, hE_d6, hE_pd 2 (by decide), map_zero, map_zero, add_zero] at h; exact h
    obtain ⟨cE, hcE⟩ := exists_const_all2 (f := E) fun j ↦ by
      by_cases hj4 : j = 4; · subst hj4; exact hE_d4
      by_cases hj5 : j = 5; · subst hj5; exact hE_d5
      by_cases hj6 : j = 6; · subst hj6; exact hE_d6
      exact hE_pd j (fun hm ↦ by
        have : j = 4 ∨ j = 5 ∨ j = 6 := by simp at hm; exact hm
        rcases this with rfl | rfl | rfl <;> first | exact hj4 rfl | exact hj5 rfl | exact hj6 rfl)
    rw [hcE, ratPerm2_algebraMap, ratPerm2_algebraMap] at hE_02
    have hE0 : E = 0 := by rw [hcE]; linear_combination hE_02
    exact ⟨g, hg_v, hinv0_g, by linear_combination hE0⟩
  obtain ⟨g0, hg0_v, hinv0_0, hinv1_0⟩ := hg_ex 0
  obtain ⟨g1, hg1_v, hinv0_1, hinv1_1⟩ := hg_ex 1
  -- Step 5: Compute `d.omega0 r₁ 0 / d.omega0 r₂ 0 = -(s5 g1 - s6 g1) / (s5 g0 - s6 g0)` and apply `deriv_op_omega0_ratio_eq_zero`!
  have hΔg_ne : (s5 g0 - g0) * (s6 g1 - g1) - (s5 g1 - g1) * (s6 g0 - g0) ≠ 0 := by
    rw [← hinv0_0, ← hinv1_1, ← hinv0_1, ← hinv1_0]
    simp only [invN0, invN1, ↓reduceIte, fin2_one_eq_zero_iff]
    have hfac : (N 1 2 / ΔN) * (N 0 1 / ΔN) - (-N 0 2 / ΔN) * (-N 1 1 / ΔN) = 1 / ΔN := by
      field_simp [hN_det_ne]; simp only [ΔN]; ring
    rw [hfac]; exact div_ne_zero one_ne_zero hN_det_ne
  have hg0'_ne : pderivFrac 4 g0 ≠ 0 := by
    intro h0
    obtain ⟨c0, hc0⟩ := exists_const_all2 (f := g0) fun j ↦ by
      by_cases hj : j = 4
      · subst hj; exact h0
      · exact hg0_v j hj
    rw [hc0, ratPerm2_algebraMap, ratPerm2_algebraMap] at hΔg_ne
    exact hΔg_ne (by ring)
  have hN0_eq : N 0 0 = (s5 g1 - s6 g1) / ((s5 g0 - g0) * (s6 g1 - g1) - (s5 g1 - g1) * (s6 g0 - g0)) ∧
      N 1 0 = -(s5 g0 - s6 g0) / ((s5 g0 - g0) * (s6 g1 - g1) - (s5 g1 - g1) * (s6 g0 - g0)) := by
    -- Express `N 0 1, N 1 1, N 0 2, N 1 2` from `invN0, invN1`, then sum `N i 0 = -N i 1 - N i 2`!
    have hinv_id : (s5 g0 - g0) * (s6 g1 - g1) - (s5 g1 - g1) * (s6 g0 - g0) = 1 / ΔN := by
      rw [← hinv0_0, ← hinv1_1, ← hinv0_1, ← hinv1_0]
      simp only [invN0, invN1, ↓reduceIte, fin2_one_eq_zero_iff]
      field_simp [hN_det_ne]; simp only [ΔN]; ring
    have hN02 : N 0 2 = -(s5 g1 - g1) * ΔN := by
      have h := hinv0_1; simp only [invN0, fin2_one_eq_zero_iff, ↓reduceIte] at h
      field_simp [hN_det_ne] at h; linear_combination -h
    have hN01 : N 0 1 = (s6 g1 - g1) * ΔN := by
      have h := hinv1_1; simp only [invN1, fin2_one_eq_zero_iff, ↓reduceIte] at h
      field_simp [hN_det_ne] at h; linear_combination h
    have hN12 : N 1 2 = (s5 g0 - g0) * ΔN := by
      have h := hinv0_0; simp only [invN0, ↓reduceIte] at h
      field_simp [hN_det_ne] at h; linear_combination h
    have hN11 : N 1 1 = -(s6 g0 - g0) * ΔN := by
      have h := hinv1_0; simp only [invN1, ↓reduceIte] at h
      field_simp [hN_det_ne] at h; linear_combination -h
    constructor
    · rw [hinv_id, div_div_eq_mul_div, div_one]
      have hs := hN_sum 0; rw [hN01, hN02] at hs; linear_combination hs
    · rw [hinv_id, div_div_eq_mul_div, div_one]
      have hs := hN_sum 1; rw [hN11, hN12] at hs; linear_combination hs
  have hs56_g0_ne : s5 g0 - s6 g0 ≠ 0 := by
    intro h0
    have h := congrArg (pderivFrac 5) h0
    rw [pderivFrac_sub, pderivFrac_zero, pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
    have hs5 : (Equiv.swap (4 : Fin 8) 5).symm 5 = 4 := by decide
    have hs6 : (Equiv.swap (4 : Fin 8) 6).symm 5 = 5 := by decide
    rw [hs5, hs6, hg0_v 5 (by decide), map_zero, sub_zero] at h
    exact hg0'_ne (s5.injective (h.trans (map_zero s5).symm))
  have hom_r2_ne : d.omega0 r₂ 0 ≠ 0 := fun h0 ↦ by
    have hN10 : N 1 0 = 0 := by simp [N, h0]
    rw [hN0_eq.2, div_eq_zero_iff, neg_eq_zero] at hN10
    exact hs56_g0_ne (hN10.resolve_right hΔg_ne)
  have hrat_eq : d.omega0 r₁ 0 / d.omega0 r₂ 0 = -(s5 g1 - s6 g1) / (s5 g0 - s6 g0) := by
    have h1 : d.omega0 r₁ 0 / d.omega0 r₂ 0 = N 0 0 / N 1 0 := by
      simp only [N, ↓reduceIte, fin2_one_eq_zero_iff]
      field_simp [hfvec_ne 0, hom_r2_ne]
    rw [h1, hN0_eq.1, hN0_eq.2]; field_simp [hΔg_ne, hs56_g0_ne]
  have hDrat := deriv_op_omega0_ratio_eq_zero d hirr hvars hfvec_v hkill_f r₁ r₂ 0 hom_r2_ne
  rw [hrat_eq, Fin.sum_univ_three] at hDrat
  simp only [fvec, ParityPencilData.evenSlot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hDrat
  have hd4_zero : pderivFrac 4 (-(s5 g1 - s6 g1) / (s5 g0 - s6 g0)) = 0 := by
    have hs5_4 : ∀ g : RatF (Fin 8) K, (∀ j ≠ 4, pderivFrac j g = 0) → pderivFrac 4 (s5 g) = 0 := fun g hg ↦ by
      rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 5).symm 4 = 5 := by decide
      rw [this, hg 5 (by decide), map_zero]
    have hs6_4 : ∀ g : RatF (Fin 8) K, (∀ j ≠ 4, pderivFrac j g = 0) → pderivFrac 4 (s6 g) = 0 := fun g hg ↦ by
      rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 6).symm 4 = 6 := by decide
      rw [this, hg 6 (by decide), map_zero]
    simp only [pderivFrac_div, pderivFrac_neg, pderivFrac_sub, hs5_4 _ hg0_v, hs5_4 _ hg1_v,
      hs6_4 _ hg0_v, hs6_4 _ hg1_v, sub_self, neg_zero, zero_mul, mul_zero, zero_div]
  rw [hd4_zero, mul_zero, zero_add] at hDrat
  have hann :
      (s5 (f * pderivFrac 4 g1) - s6 (f * pderivFrac 4 g1)) * (s5 g0 - s6 g0) -
      (s5 (f * pderivFrac 4 g0) - s6 (f * pderivFrac 4 g0)) * (s5 g1 - s6 g1) = 0 := by
    have hs5_5 : ∀ g : RatF (Fin 8) K, pderivFrac 5 (s5 g) = s5 (pderivFrac 4 g) := fun g ↦ by
      rw [pderivFrac_ratPerm2]; rfl
    have hs6_5 : ∀ g : RatF (Fin 8) K, (∀ j ≠ 4, pderivFrac j g = 0) → pderivFrac 5 (s6 g) = 0 := fun g hg ↦ by
      rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 6).symm 5 = 5 := by decide
      rw [this, hg 5 (by decide), map_zero]
    have hs6_6 : ∀ g : RatF (Fin 8) K, pderivFrac 6 (s6 g) = s6 (pderivFrac 4 g) := fun g ↦ by
      rw [pderivFrac_ratPerm2]; rfl
    have hs5_6 : ∀ g : RatF (Fin 8) K, (∀ j ≠ 4, pderivFrac j g = 0) → pderivFrac 6 (s5 g) = 0 := fun g hg ↦ by
      rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 5).symm 6 = 6 := by decide
      rw [this, hg 6 (by decide), map_zero]
    simp only [pderivFrac_div, pderivFrac_neg, pderivFrac_sub, hs5_5, hs6_5 _ hg0_v, hs6_5 _ hg1_v,
      hs6_6, hs5_6 _ hg0_v, hs5_6 _ hg1_v, sub_zero, zero_sub, neg_neg] at hDrat
    simp only [map_mul]
    field_simp [hs56_g0_ne] at hDrat
    linear_combination -hDrat
  obtain ⟨c, d0, hg1_aff⟩ := exists_affine_of_deriv_ratio_annihilated hf_v hg0_v hg1_v hf_ne hg0'_ne hann
  -- Substituting `g1 = c * g0 + d0` makes `Δg = 0`, contradicting `hΔg_ne`!
  rw [hg1_aff] at hΔg_ne
  simp only [s5, s6, map_add, map_mul, ratPerm2_algebraMap] at hΔg_ne
  exact hΔg_ne (by ring)

/-! ## 6. Universal `(P6, P1)` exclusion and Case 2C (support `{4, 5}` & `{5, 6}`) ⇒ `False` -/

/-- Helper: evaluate a Möbius map `g = (a, b, c, d)` on `RatF (Fin n) K`. -/
def mobRat {n : ℕ} (g : K × K × K × K) (t : RatF (Fin n) K) : RatF (Fin n) K :=
  (algebraMap K (RatF (Fin n) K) g.1 * t + algebraMap K (RatF (Fin n) K) g.2.1) /
    (algebraMap K (RatF (Fin n) K) g.2.2.1 * t + algebraMap K (RatF (Fin n) K) g.2.2.2)

theorem mobRat_den_ne_zero {n : ℕ} {g : K × K × K × K} (hg : gdet g ≠ 0)
    {t : RatF (Fin n) K} (ht_nc : ∀ c : K, t ≠ algebraMap K (RatF (Fin n) K) c) :
    algebraMap K (RatF (Fin n) K) g.2.2.1 * t + algebraMap K (RatF (Fin n) K) g.2.2.2 ≠ 0 := by
  intro h0
  by_cases hc : g.2.2.1 = 0
  · simp only [hc, map_zero, zero_mul, zero_add] at h0
    have hd : g.2.2.2 = 0 := (algebraMap K (RatF (Fin n) K)).injective (h0.trans (map_zero _).symm)
    exact hg (by simp [gdet, hc, hd])
  · refine ht_nc (-g.2.2.2 / g.2.2.1) ?_
    have hc' : algebraMap K (RatF (Fin n) K) g.2.2.1 ≠ 0 := (map_ne_zero _).mpr hc
    rw [map_div₀, map_neg]; field_simp [hc']; linear_combination h0

theorem mobRat_inv_cancel {n : ℕ} {g : K × K × K × K} (hg : gdet g ≠ 0)
    {t : RatF (Fin n) K}
    (hd1 : algebraMap K (RatF (Fin n) K) g.2.2.1 * t + algebraMap K (RatF (Fin n) K) g.2.2.2 ≠ 0) :
    mobRat (ginv g) (mobRat g t) = t := by
  simp only [mobRat, ginv, gadj, map_neg]
  have hdet : algebraMap K (RatF (Fin n) K) g.1 * algebraMap K (RatF (Fin n) K) g.2.2.2 -
      algebraMap K (RatF (Fin n) K) g.2.1 * algebraMap K (RatF (Fin n) K) g.2.2.1 ≠ 0 := by
    have h0 : algebraMap K (RatF (Fin n) K) (gdet g) ≠ 0 := (map_ne_zero _).mpr hg
    simpa only [gdet, map_sub, map_mul] using h0
  have hd2 : -algebraMap K (RatF (Fin n) K) g.2.2.1 *
      ((algebraMap K (RatF (Fin n) K) g.1 * t + algebraMap K (RatF (Fin n) K) g.2.1) /
        (algebraMap K (RatF (Fin n) K) g.2.2.1 * t + algebraMap K (RatF (Fin n) K) g.2.2.2)) +
      algebraMap K (RatF (Fin n) K) g.1 ≠ 0 := by
    intro h0
    have h1 : (algebraMap K (RatF (Fin n) K) g.1 * algebraMap K (RatF (Fin n) K) g.2.2.2 -
        algebraMap K (RatF (Fin n) K) g.2.1 * algebraMap K (RatF (Fin n) K) g.2.2.1) /
        (algebraMap K (RatF (Fin n) K) g.2.2.1 * t + algebraMap K (RatF (Fin n) K) g.2.2.2) = 0 := by
      rw [← h0]; field_simp [hd1]; ring
    exact hdet ((div_eq_zero_iff.mp h1).resolve_right hd1)
  rw [div_eq_iff hd2]
  have hd1' : algebraMap K (RatF (Fin n) K) g.2.2.1 * t + algebraMap K (RatF (Fin n) K) g.2.2.2 ≠ 0 := hd1
  apply mul_right_cancel₀ hd1'
  have hmul : ((algebraMap K (RatF (Fin n) K) g.1 * t + algebraMap K (RatF (Fin n) K) g.2.1) /
      (algebraMap K (RatF (Fin n) K) g.2.2.1 * t + algebraMap K (RatF (Fin n) K) g.2.2.2)) *
      (algebraMap K (RatF (Fin n) K) g.2.2.1 * t + algebraMap K (RatF (Fin n) K) g.2.2.2) =
      algebraMap K (RatF (Fin n) K) g.1 * t + algebraMap K (RatF (Fin n) K) g.2.1 := div_mul_cancel₀ _ hd1'
  linear_combination (algebraMap K (RatF (Fin n) K) g.2.2.2 + t * algebraMap K (RatF (Fin n) K) g.2.2.1) * hmul

/-- Helper: `IsRelPrime d.A d.B` and `IsRelPrime d.C_p d.D` from `Irreducible P` and `P.vars = univ`. -/
theorem isRelPrime_AB_and_CD {P : MvPolynomial (Fin 8) K} (d : ParityPencilData P)
    (hirr : Irreducible P) (hvars : P.vars = Finset.univ) :
    IsRelPrime d.A d.B ∧ IsRelPrime d.C_p d.D := by
  have h1 : ∀ (g : MvPolynomial (Fin 8) K), g ∣ d.A → g ∣ d.B → IsUnit g := fun g ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    have hP : P = g * (a * d.C_p - b * d.D) := by
      have hp := d.hP_eq; rw [ha, hb] at hp; exact hp.trans (by ring)
    rcases hirr.isUnit_or_isUnit hP with hg | hq
    · exact hg
    · exfalso
      -- If `a * C - b * D` is a unit `C c` (`c ≠ 0`), then `P = g * C c` has `P.vars ⊆ g.vars ⊆ d.A.vars ⊆ evenSlots`, contradicting `P.vars = univ`!
      have hg_vars : g.vars ⊆ evenSlots := fun v hv ↦ d.hA_vars (by
        have ha0 : a ≠ 0 := fun h0 ↦ d.A_ne_zero hirr hvars (by rw [ha, h0, mul_zero])
        have hg0 : g ≠ 0 := fun h0 ↦ d.A_ne_zero hirr hvars (by rw [ha, h0, zero_mul])
        rw [mem_vars_iff_degreeOf_ne_zero, ha, degreeOf_mul_eq_add hg0 ha0 v]
        have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega)
      have hq_vars : (a * d.C_p - b * d.D).vars ⊆ ∅ := by
        obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hq
        intro v hv
        have h0 : ((a * d.C_p - b * d.D) * u).degreeOf v = 0 := by rw [hu]; simp
        have h1 : a * d.C_p - b * d.D ≠ 0 := hq.ne_zero
        have h2 : u ≠ 0 := fun h ↦ one_ne_zero (by rw [← hu, h, mul_zero])
        rw [degreeOf_mul_eq_add h1 h2 v] at h0
        have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
      have h1in : (1 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 1
      rw [hP] at h1in
      rcases mem_union.mp (vars_mul _ _ h1in) with h | h
      · exact absurd (hg_vars h) (by decide)
      · exact Finset.notMem_empty 1 (hq_vars h)
  have h2 : ∀ (g : MvPolynomial (Fin 8) K), g ∣ d.C_p → g ∣ d.D → IsUnit g := fun g ⟨c, hc⟩ ⟨dd, hdd⟩ ↦ by
    have hP : P = g * (d.A * c - d.B * dd) := by
      have hp := d.hP_eq; rw [hc, hdd] at hp; exact hp.trans (by ring)
    rcases hirr.isUnit_or_isUnit hP with hg | hq
    · exact hg
    · exfalso
      have hg_vars : g.vars ⊆ oddSlots := fun v hv ↦ d.hC_vars (by
        have hc0 : c ≠ 0 := fun h0 ↦ d.C_ne_zero hirr hvars (by rw [hc, h0, mul_zero])
        have hg0 : g ≠ 0 := fun h0 ↦ d.C_ne_zero hirr hvars (by rw [hc, h0, zero_mul])
        rw [mem_vars_iff_degreeOf_ne_zero, hc, degreeOf_mul_eq_add hg0 hc0 v]
        have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega)
      have hq_vars : (d.A * c - d.B * dd).vars ⊆ ∅ := by
        obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hq
        intro v hv
        have h0 : ((d.A * c - d.B * dd) * u).degreeOf v = 0 := by rw [hu]; simp
        have h1 : d.A * c - d.B * dd ≠ 0 := hq.ne_zero
        have h2 : u ≠ 0 := fun h ↦ one_ne_zero (by rw [← hu, h, mul_zero])
        rw [degreeOf_mul_eq_add h1 h2 v] at h0
        have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
      have h0in : (0 : Fin 8) ∈ P.vars := by rw [hvars]; exact mem_univ 0
      rw [hP] at h0in
      rcases mem_union.mp (vars_mul _ _ h0in) with h | h
      · exact absurd (hg_vars h) (by decide)
      · exact Finset.notMem_empty 0 (hq_vars h)
  exact ⟨h1, h2⟩

/-- Helper: transport `pderivFrac` through `facePull` for a common Möbius pullback `g`:
`(d.cubePullConst g).Phi = emb_g (d.Phi)` and `∂_s ((d.cubePullConst g).Phi) = (gdet g / (c X_s + d)²) * emb_g (∂_s d.Phi)`! -/
theorem cubePullConst_Phi_Psi_pderiv [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hvars : P.vars = Finset.univ)
    {g : K × K × K × K} (hg : gdet g ≠ 0) :
    let d' := d.cubePullConst g
    let emb : MvPolynomial (Fin 8) K →ₐ[K] RatF (Fin 8) K :=
      aeval (fun s : Fin 8 ↦ mobRat g (toRat (X s)))
    let den : Fin 8 → RatF (Fin 8) K :=
      fun s ↦ algebraMap K (RatF (Fin 8) K) g.2.2.1 * toRat (X s) + algebraMap K (RatF (Fin 8) K) g.2.2.2
    (∀ s : Fin 8, den s ≠ 0) ∧
    (∀ F : MvPolynomial (Fin 8) K, F ≠ 0 → emb F ≠ 0) ∧
    d'.Phi = emb d.A / emb d.B ∧
    d'.Psi = emb d.D / emb d.C_p ∧
    (∀ s : Fin 8, pderivFrac s d'.Phi =
      (algebraMap K (RatF (Fin 8) K) (gdet g) / den s ^ 2) *
        (emb (d.B * pderiv s d.A - d.A * pderiv s d.B) / emb d.B ^ 2)) ∧
    (∀ s : Fin 8, pderivFrac s d'.Psi =
      (algebraMap K (RatF (Fin 8) K) (gdet g) / den s ^ 2) *
        (emb (d.C_p * pderiv s d.D - d.D * pderiv s d.C_p) / emb d.C_p ^ 2)) := by
  have _ := hirr
  have _ := hvars
  intro d' emb den
  have hX_nc : ∀ (s : Fin 8) (c : K), toRat (X s : MvPolynomial (Fin 8) K) ≠ algebraMap K (RatF (Fin 8) K) c := fun s c h0 ↦ by
    have hp : (X s : MvPolynomial (Fin 8) K) = C c := toRat_injective h0
    have e1 := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) s 1)) hp
    have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
    simp at e1 e0; exact one_ne_zero (e1.trans e0.symm)
  have hden : ∀ s : Fin 8, den s ≠ 0 := fun s ↦ mobRat_den_ne_zero hg (hX_nc s)
  -- `emb` is injective (its Jacobian is diagonal with nonzero entries `gdet g / den s ^ 2`!)
  have hemb_inj : ∀ F : MvPolynomial (Fin 8) K, F ≠ 0 → emb F ≠ 0 := by
    have hinj : Function.Injective emb := by
      refine aeval_injective_of_jac_det_ne_zero (fun s : Fin 8 ↦ mobRat g (toRat (X s))) id ?_
      have hdiag : ∀ i j : Fin 8, pderivFrac j (mobRat g (toRat (X i))) =
          if i = j then algebraMap K (RatF (Fin 8) K) (gdet g) / den i ^ 2 else 0 := fun i j ↦ by
        simp only [mobRat, den, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X]
        by_cases hij : i = j
        · subst hij; simp only [Pi.single_eq_same, toRat_one, ↓reduceIte, zero_mul, zero_add, add_zero, mul_one]
          simp only [gdet, map_sub, map_mul]; ring
        · simp only [Pi.single_eq_of_ne hij, toRat_zero, hij, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_self, zero_div]
      have hmat : Matrix.of (fun i j : Fin 8 ↦ pderivFrac (id j) (mobRat g (toRat (X i)))) =
          Matrix.diagonal (fun i : Fin 8 ↦ algebraMap K (RatF (Fin 8) K) (gdet g) / den i ^ 2) := by
        ext i j; simp only [Matrix.of_apply, Matrix.diagonal_apply, id_eq, hdiag]
      rw [hmat, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero ((map_ne_zero _).mpr hg) (pow_ne_zero 2 (hden i))
    exact fun F hF h0 ↦ hF (hinj (h0.trans (map_zero emb).symm))
  have hPhi : d'.Phi = emb d.A / emb d.B := by
    simp only [ParityPencilData.Phi, d', ParityPencilData.cubePullConst]
    rw [facePull_toRat_eq d.hA_MA d.hA_vars hg, facePull_toRat_eq d.hB_MA d.hB_vars hg]
    have hprod : (∏ k ∈ evenSlots, den k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden k
    exact mul_div_mul_left _ _ hprod
  have hPsi : d'.Psi = emb d.D / emb d.C_p := by
    simp only [ParityPencilData.Psi, d', ParityPencilData.cubePullConst]
    rw [facePull_toRat_eq d.hD_MA d.hD_vars hg, facePull_toRat_eq d.hC_MA d.hC_vars hg]
    have hprod : (∏ k ∈ oddSlots, den k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden k
    exact mul_div_mul_left _ _ hprod
  have hpd_emb : ∀ (s : Fin 8) (F : MvPolynomial (Fin 8) K),
      pderivFrac s (emb F) = (algebraMap K (RatF (Fin 8) K) (gdet g) / den s ^ 2) * emb (pderiv s F) := by
    intro s F
    rw [pderivFrac_aeval_mv, Finset.sum_eq_single s]
    · have hd : pderivFrac s (mobRat g (toRat (X s))) = algebraMap K (RatF (Fin 8) K) (gdet g) / den s ^ 2 := by
        simp only [mobRat, den, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, zero_mul, zero_add, add_zero, mul_one,
          gdet, map_sub, map_mul]; ring
      rw [hd, mul_comm]
    · intro i _ his
      have hd : pderivFrac s (mobRat g (toRat (X i))) = 0 := by
        simp only [mobRat, pderivFrac_div, pderivFrac_add, pderivFrac_mul, pderivFrac_C,
          pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne his, toRat_zero,
          zero_mul, mul_zero, add_zero, sub_self, zero_div]
      rw [hd, mul_zero]
    · intro h; exact absurd (Finset.mem_univ s) h
  refine ⟨hden, hemb_inj, hPhi, hPsi, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [hPhi, pderivFrac_div, hpd_emb s d.A, hpd_emb s d.B]
    simp only [map_sub, map_mul]; ring
  · rw [hPsi, pderivFrac_div, hpd_emb s d.D, hpd_emb s d.C_p]
    simp only [map_sub, map_mul]; ring

/-- Helper: every nonzero polynomial `f : Polynomial K` of degree `≤ 2` over `[IsAlgClosed K]`
with no simple root is either constant `C c₀` or a square `C c₀ * (X - C r)²` (`c₀ ≠ 0`). -/
theorem poly_deg2_no_simple_root [IsAlgClosed K] {f : Polynomial K} (hf0 : f ≠ 0)
    (hdeg : f.natDegree ≤ 2)
    (hns : ∀ r : K, (Polynomial.X - Polynomial.C r) ∣ f → (Polynomial.X - Polynomial.C r) ^ 2 ∣ f) :
    (∃ c0 : K, c0 ≠ 0 ∧ f = Polynomial.C c0) ∨
    (∃ c0 r : K, c0 ≠ 0 ∧ f = Polynomial.C c0 * (Polynomial.X - Polynomial.C r) ^ 2) := by
  by_cases hd0 : f.natDegree = 0
  · exact Or.inl ⟨f.coeff 0, fun h0 ↦ hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero]),
      Polynomial.eq_C_of_natDegree_eq_zero hd0⟩
  · have hpos : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f (ne_of_gt hpos)
    have hdvd1 : (Polynomial.X - Polynomial.C r) ∣ f := Polynomial.dvd_iff_isRoot.mpr hr
    obtain ⟨q, hq⟩ := hns r hdvd1
    have hq0 : q ≠ 0 := fun h ↦ hf0 (by rw [hq, h, mul_zero])
    have hqd : q.natDegree = 0 := by
      have h1 : f.natDegree = ((Polynomial.X - Polynomial.C r) ^ 2).natDegree + q.natDegree := by
        rw [hq]; exact Polynomial.natDegree_mul (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)) hq0
      have h2 : ((Polynomial.X - Polynomial.C r) ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      omega
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqd
    refine Or.inr ⟨q.coeff 0, r, fun h0 ↦ hq0 (by rw [hqC, h0, map_zero]), ?_⟩
    conv_lhs => rw [hq, hqC, mul_comm]


end ParityRank2Case2Proof

end

end IntegrableSystems.CubeType.O2Direct
