module

public import IntegrableSystems.Classification.O2Direct.ParityRank2Case2Part3

/-!
# Support {4, 5} PDE data

Part 4 of `ParityRank2Case2`. Helpers live in `ParityRank2Case2Proof`; the original public theorem
retains its namespace and signature.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Direct

open Function Finset MvPolynomial Matrix
open ParityPencil O2ListLevelTwist O2Thm5Statement

noncomputable section

variable {K : Type*} [Field K]

namespace ParityRank2Case2Proof

set_option maxHeartbeats 2400000 in
/-- Helper part 1 of `false_of_support_45`: extracts `(f, p0, μ, κ, a1, c1, a2, c2)` and the 3 odd PDEs. -/
theorem support45_pde_data [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Fin 8) K}
    (d : ParityPencilData P) (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = Finset.univ)
    (hGA : GenericAgree (evalP P))
    {r₁ r₂ r₃ k₁ k₂ : Fin 3} {v : Fin 3 → RatF (Fin 8) K} {α0 β0 : K}
    (hr31 : r₃ ≠ r₁) (hr32 : r₃ ≠ r₂)
    (hmin : d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁ ≠ 0)
    (hmv : ∀ r : Fin 3, (d.omega0 *ᵥ v) r = 0)
    (hv_pd : ∀ k : Fin 3, ∀ j ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac j (v k) = 0)
    (hlk : ∀ k : Fin 3, d.omega0 r₃ k =
      algebraMap K (RatF (Fin 8) K) α0 * d.omega0 r₁ k + algebraMap K (RatF (Fin 8) K) β0 * d.omega0 r₂ k)
    (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0) (hv2 : v 2 = 0)
    {w V0 V1 : Fin 6 → RatF (Fin 8) K}
    (hw_ne : ∃ m : Fin 6, w m ≠ 0)
    (hw_om : ∀ ℓ : Fin 4, ∀ r : Fin 3, (omega0At d ℓ *ᵥ (fun k ↦ w (edgeSlot ℓ k))) r = 0)
    (hV0_om : ∀ ℓ : Fin 4, (omega0At d ℓ *ᵥ (fun k ↦ V0 (edgeSlot ℓ k))) r₁ = 1 ∧
                           (omega0At d ℓ *ᵥ (fun k ↦ V0 (edgeSlot ℓ k))) r₂ = 0)
    (hV1_om : ∀ ℓ : Fin 4, (omega0At d ℓ *ᵥ (fun k ↦ V1 (edgeSlot ℓ k))) r₁ = 0 ∧
                           (omega0At d ℓ *ᵥ (fun k ↦ V1 (edgeSlot ℓ k))) r₂ = 1)
    (hw_up : ∀ u : Fin 4,
      ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
        evenJac d ⟨4 + u.val, by omega⟩ 7) * w (starSlot u k) =
      ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
        evenJac d 4 7) * w (starSlot 0 k))
    (hV0_up : ∀ u : Fin 4,
      ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
        evenJac d ⟨4 + u.val, by omega⟩ 7) * V0 (starSlot u k) =
      ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
        evenJac d 4 7) * V0 (starSlot 0 k))
    (hV1_up : ∀ u : Fin 4,
      ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
        evenJac d ⟨4 + u.val, by omega⟩ 7) * V1 (starSlot u k) =
      ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
        evenJac d 4 7) * V1 (starSlot 0 k)) :
    ∃ (f p0 : RatF (Fin 8) K) (μ : K × K × K × K) (κ a1 c1 a2 c2 : K),
      f ≠ 0 ∧ (∀ j : Fin 8, j ≠ 4 → pderivFrac j f = 0) ∧
      (∀ r : Fin 3, d.omega0 r 0 * f + d.omega0 r 1 * ratPerm2 (Equiv.swap 4 5) f = 0) ∧
      gdet μ ≠ 0 ∧ p0 = mobRat μ (toRat (X 4)) ∧ κ ≠ 0 ∧ f * pderivFrac 4 p0 = algebraMap K _ κ ∧
      d.omega0 r₁ 2 = algebraMap K _ c1 / ratPerm2 (Equiv.swap 4 6) f ∧
      d.omega0 r₂ 2 = algebraMap K _ c2 / ratPerm2 (Equiv.swap 4 6) f ∧
      d.omega0 r₁ 0 * f * (p0 - ratPerm2 (Equiv.swap 4 5) p0) +
        d.omega0 r₁ 2 * ratPerm2 (Equiv.swap 4 6) f * ratPerm2 (Equiv.swap 4 6) p0 = algebraMap K _ a1 ∧
      d.omega0 r₂ 0 * f * (p0 - ratPerm2 (Equiv.swap 4 5) p0) +
        d.omega0 r₂ 2 * ratPerm2 (Equiv.swap 4 6) f * ratPerm2 (Equiv.swap 4 6) p0 = algebraMap K _ a2 ∧
      (∀ j ∈ ({1, 2, 3} : Finset (Fin 8)),
        pderivFrac j ((pderivFrac 1 d.Psi / pderivFrac 7 d.Psi) * ratPerm2 (Equiv.swap 4 1) f) = 0) ∧
      (pderivFrac 2 d.Psi / pderivFrac 7 d.Psi) * ratPerm2 (Equiv.swap 4 2) f +
        (pderivFrac 3 d.Psi / pderivFrac 7 d.Psi) * ratPerm2 (Equiv.swap 4 3) f = 0 ∧
      (∀ j ∈ ({1, 2, 3} : Finset (Fin 8)),
        pderivFrac j ((ratPerm2 (Equiv.swap 4 2) p0 - ratPerm2 (Equiv.swap 4 3) p0) *
          ratPerm2 (Equiv.swap 4 2) f * (pderivFrac 2 d.Psi / pderivFrac 7 d.Psi) +
          ratPerm2 (Equiv.swap 4 1) p0 * ratPerm2 (Equiv.swap 4 1) f *
          (pderivFrac 1 d.Psi / pderivFrac 7 d.Psi)) = 0) := by
  have _ := hMA
  have _ := hGA
  have _ := hr31
  have _ := hr32
  have _ := hlk
  -- Step 1: Proportionality on every face `ℓ` gives `w 3 = w 4 = w 5 = 0`, `w 0, w 1, w 2 ≠ 0`, and `v 1 / v 0 = s5 f / f`!
  have hprop : ∀ (ℓ : Fin 4) (i j : Fin 3),
      ratPerm2 (loPerm2 ℓ) (v i) * w (edgeSlot ℓ j) =
      ratPerm2 (loPerm2 ℓ) (v j) * w (edgeSlot ℓ i) := by
    intro ℓ i j
    set σ := ratPerm2 (K := K) (loPerm2 ℓ)
    have hM_eq : ∀ r k, omega0At d ℓ r k = σ (d.omega0 r k) := fun r k ↦ by rw [omega0At_eq_map_loPerm2 d ℓ]; rfl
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
    have hv3_ne : σ (v k₃) ≠ 0 := by
      intro h0; have hv30 : v k₃ = 0 := σ.injective (h0.trans (map_zero σ).symm)
      have he1 : d.omega0 r₁ k₁ * v k₁ + d.omega0 r₁ k₂ * v k₂ = 0 := by
        have := hmv r₁; simp only [mulVec, dotProduct, hsum3, hv30, mul_zero, add_zero] at this; exact this
      have he2 : d.omega0 r₂ k₁ * v k₁ + d.omega0 r₂ k₂ * v k₂ = 0 := by
        have := hmv r₂; simp only [mulVec, dotProduct, hsum3, hv30, mul_zero, add_zero] at this; exact this
      have hv10 : v k₁ = 0 := (mul_eq_zero.mp (show (d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁) * v k₁ = 0 by
        linear_combination d.omega0 r₂ k₂ * he1 - d.omega0 r₁ k₂ * he2)).resolve_left hmin
      have hv20 : v k₂ = 0 := (mul_eq_zero.mp (show (d.omega0 r₁ k₁ * d.omega0 r₂ k₂ - d.omega0 r₁ k₂ * d.omega0 r₂ k₁) * v k₂ = 0 by
        linear_combination -d.omega0 r₂ k₁ * he1 + d.omega0 r₁ k₁ * he2)).resolve_left hmin
      have hall0 : ∀ k, v k = 0 := fun k ↦ by rcases hk_all k with rfl | rfl | rfl <;> assumption
      exact hv0 (hall0 0)
    apply mul_left_cancel₀ hv3_ne
    calc σ (v k₃) * (σ (v i) * w (edgeSlot ℓ j)) = σ (v i) * (σ (v k₃) * w (edgeSlot ℓ j)) := by ring
      _ = σ (v i) * (σ (v j) * w (edgeSlot ℓ k₃)) := by rw [hrel_k j]
      _ = σ (v j) * (σ (v i) * w (edgeSlot ℓ k₃)) := by ring
      _ = σ (v j) * (σ (v k₃) * w (edgeSlot ℓ i)) := by rw [← hrel_k i]
      _ = σ (v k₃) * (σ (v j) * w (edgeSlot ℓ i)) := by ring
  have hw345 : w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 := by
    have hlast : ∀ ℓ : Fin 4, w (edgeSlot ℓ 2) = 0 := fun ℓ ↦ by
      have h := hprop ℓ 0 2
      rw [hv2, map_zero, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero (ratPerm2 (K := K) (loPerm2 ℓ))).mpr hv0)
    exact ⟨hlast 0, hlast 1, hlast 2⟩
  have hw012_ne : w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 2 ≠ 0 := by
    have h0_imp : w 0 = 0 → ∀ m : Fin 6, w m = 0 := fun h0 ↦ by
      have h1 : w 1 = 0 := by
        have h := hprop 0 0 1; change ratPerm2 (loPerm2 0) (v 0) * w 1 = ratPerm2 (loPerm2 0) (v 1) * w 0 at h
        rw [h0, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero _).mpr hv0)
      have h2 : w 2 = 0 := by
        have h := hprop 1 0 1; change ratPerm2 (loPerm2 1) (v 0) * w 2 = ratPerm2 (loPerm2 1) (v 1) * w 0 at h
        rw [h0, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero _).mpr hv0)
      intro m; fin_cases m
      · exact h0
      · exact h1
      · exact h2
      · exact hw345.1
      · exact hw345.2.1
      · exact hw345.2.2
    have hw0 : w 0 ≠ 0 := fun h0 ↦ by obtain ⟨m, hm⟩ := hw_ne; exact hm (h0_imp h0 m)
    have hw1 : w 1 ≠ 0 := fun h1 ↦ hw0 (by
      have h := hprop 0 1 0; change ratPerm2 (loPerm2 0) (v 1) * w 0 = ratPerm2 (loPerm2 0) (v 0) * w 1 at h
      rw [h1, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero _).mpr hv1))
    have hw2 : w 2 ≠ 0 := fun h2 ↦ hw0 (by
      have h := hprop 1 1 0; change ratPerm2 (loPerm2 1) (v 1) * w 0 = ratPerm2 (loPerm2 1) (v 0) * w 2 at h
      rw [h2, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero _).mpr hv1))
    exact ⟨hw0, hw1, hw2⟩
  -- Extract `f ≠ 0` depending only on `X 4` with `v 1 / v 0 = s5 f / f` (same 20-line cocycle as Case 2B):
  set R1 : RatF (Fin 8) K := v 1 / v 0
  have hR1_ne : R1 ≠ 0 := div_ne_zero hv1 hv0
  have hR1_pd : ∀ j ∉ ({4, 5, 6} : Finset (Fin 8)), pderivFrac j R1 = 0 := fun j hj ↦ by
    simp only [R1, pderivFrac_div, hv_pd 1 j hj, hv_pd 0 j hj, zero_mul, mul_zero, sub_self, zero_div]
  have hw_rat1 : ∀ ℓ : Fin 3, w (edgeSlot ⟨ℓ.val, by omega⟩ 1) / w (edgeSlot ⟨ℓ.val, by omega⟩ 0) =
      ratPerm2 (loPerm2 ⟨ℓ.val, by omega⟩) R1 := fun ℓ ↦ by
    have hp := hprop ⟨ℓ.val, by omega⟩ 0 1
    simp only [R1, map_div₀]
    have hw_ne' : w (edgeSlot ⟨ℓ.val, by omega⟩ 0) ≠ 0 := by fin_cases ℓ <;> simp [edgeSlot, hw012_ne]
    rw [div_eq_div_iff hw_ne' ((map_ne_zero (ratPerm2 (K := K) (loPerm2 ⟨ℓ.val, by omega⟩))).mpr hv0)]
    linear_combination hp
  have hcoc1 : ratPerm2 (loPerm2 2) R1 * ratPerm2 (loPerm2 0) R1 = ratPerm2 (loPerm2 1) R1 := by
    have r0 := hw_rat1 0; have r1 := hw_rat1 1; have r2 := hw_rat1 2
    change w 1 / w 0 = ratPerm2 (loPerm2 0) R1 at r0
    change w 2 / w 0 = ratPerm2 (loPerm2 1) R1 at r1
    change w 2 / w 1 = ratPerm2 (loPerm2 2) R1 at r2
    rw [← r0, ← r1, ← r2]; field_simp [hw012_ne.1, hw012_ne.2.1]
  have hR1_d6 : pderivFrac 6 R1 = 0 := by
    have h := congrArg (pderivFrac 4) hcoc1
    rw [pderivFrac_mul, pderivFrac_ratPerm2, pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
    have h2 : (loPerm2 2).symm 4 = 2 := by decide
    have h0 : (loPerm2 0).symm 4 = 6 := by decide
    have h1 : (loPerm2 1).symm 4 = 1 := by decide
    rw [h2, h0, h1, hR1_pd 2 (by decide), hR1_pd 1 (by decide), map_zero, map_zero, zero_mul, zero_add] at h
    exact (ratPerm2 (loPerm2 0)).injective (by rw [map_zero]; exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero _).mpr hR1_ne))
  have hf_ex : ∃ f : RatF (Fin 8) K, f ≠ 0 ∧ (∀ j : Fin 8, j ≠ 4 → pderivFrac j f = 0) ∧
      R1 = ratPerm2 (Equiv.swap 4 5) f / f := by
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
      exact mul_ne_zero hP0 hQ0 (MvPolynomial.funext fun z ↦ by rw [hze z, map_zero])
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
          · simp only [ev4a, aeval_X, Function.update_self]; exact Subalgebra.algebraMap_mem _ a
          · simp only [ev4a, aeval_X, Function.update_of_ne (by decide : (5 : Fin 8) ≠ 4)]
            exact X_mem_supported.mpr (Set.mem_singleton 5)
        · intro c; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
        · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
        · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy
      intro v hv
      exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (mem_supported.mp hmem' (Finset.mem_coe.mpr hv)))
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
    have hcoc_poly :
        rename (loPerm2 2) P * rename (loPerm2 0) P * rename (loPerm2 1) Q =
        rename (loPerm2 1) P * rename (loPerm2 2) Q * rename (loPerm2 0) Q := by
      rw [hR1_eq] at hcoc1; simp only [map_div₀, ratPerm2_toRat] at hcoc1
      have hQ0_0 : toRat (rename (loPerm2 0) Q) ≠ 0 := toRat_ne_zero_iff.mpr (fun h0 ↦ hQ0 (rename_injective _ (loPerm2 0).injective (h0.trans (map_zero _).symm)))
      have hQ0_1 : toRat (rename (loPerm2 1) Q) ≠ 0 := toRat_ne_zero_iff.mpr (fun h0 ↦ hQ0 (rename_injective _ (loPerm2 1).injective (h0.trans (map_zero _).symm)))
      have hQ0_2 : toRat (rename (loPerm2 2) Q) ≠ 0 := toRat_ne_zero_iff.mpr (fun h0 ↦ hQ0 (rename_injective _ (loPerm2 2).injective (h0.trans (map_zero _).symm)))
      apply toRat_injective; simp only [toRat_mul]
      field_simp [hQ0_0, hQ0_1, hQ0_2] at hcoc1; linear_combination hcoc1
    let ψ : Fin 8 → MvPolynomial (Fin 8) K := ![X 0, C a, X 4, X 5, X 4, X 5, X 6, X 7]
    have hψ_lo2 : ∀ R : MvPolynomial (Fin 8) K, R.vars ⊆ {4, 5} → aeval ψ (rename (loPerm2 2) R) = R := by
      intro R hR; rw [aeval_rename]; conv_rhs => rw [← aeval_X_left_apply R]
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
    refine ⟨f, hf_ne, hf_v, ?_⟩
    rw [hR1_eq, hs5_f]; simp only [f]
    have h1 := toRat_ne_zero_iff.mpr hQ0; have h2 := toRat_ne_zero_iff.mpr hQa
    have h3 := toRat_ne_zero_iff.mpr hfa_ne; have h4 := toRat_ne_zero_iff.mpr hfq_ne
    field_simp [h1, h2, h3, h4]
    have hto := congrArg (toRat (K := K)) hev; simp only [toRat_mul] at hto; linear_combination hto
  obtain ⟨f, hf_ne, hf_v, hR1_f⟩ := hf_ex
  set s5 := ratPerm2 (K := K) (Equiv.swap 4 5)
  set s6 := ratPerm2 (K := K) (Equiv.swap 4 6)
  let fvec : Fin 3 → RatF (Fin 8) K := ![f, s5 f, 0]
  have hfvec_v : ∀ (k : Fin 3) (j : Fin 8), j ≠ ParityPencilData.evenSlot3 k → pderivFrac j (fvec k) = 0 := by
    intro k j hj
    fin_cases k
    · exact hf_v j hj
    · change pderivFrac j (ratPerm2 (Equiv.swap (4 : Fin 8) 5) f) = 0
      rw [pderivFrac_ratPerm2, hf_v _ (fun h ↦ hj (by have := congrArg (Equiv.swap (4 : Fin 8) 5) h; simpa [ParityPencilData.evenSlot3] using this)), map_zero]
    · exact pderivFrac_zero j
  have hkill_f : ∀ r : Fin 3, (d.omega0 *ᵥ fvec) r = 0 := fun r ↦ by
    have h := hmv r
    simp only [mulVec, dotProduct, Fin.sum_univ_three, hv2, mul_zero, add_zero] at h ⊢
    have hv1' : v 1 = v 0 * (s5 f / f) := by rw [← hR1_f]; simp only [R1]; field_simp [hv0]
    rw [hv1'] at h
    simp only [fvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
    have hfac : (v 0 / f) * (d.omega0 r 0 * f + d.omega0 r 1 * s5 f) = 0 := by
      field_simp [hf_ne] at h ⊢; linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left (div_ne_zero hv0 hf_ne)
  -- Step 2: `(pderivFrac 4)^3 f = 0` ⇒ `f = Polynomial.aeval (X 4) fp` (`fp ≠ 0, natDegree ≤ 2`)!
  have hf_poly : ∃ fp : Polynomial K, fp ≠ 0 ∧ fp.natDegree ≤ 2 ∧
      f = toRat (Polynomial.aeval (X (4 : Fin 8)) fp) := by
    have hW4_eq : f * toRat (d.B * pderiv 4 d.A - d.A * pderiv 4 d.B) +
        s5 f * toRat (d.B * pderiv 5 d.A - d.A * pderiv 5 d.B) = 0 := by
      have hPhi0 : pderivFrac 0 d.Phi ≠ 0 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide)
      have hB_r : toRat d.B ≠ 0 := toRat_ne_zero_iff.mpr (d.B_ne_zero hirr hvars)
      have h0 : f * pderivFrac 4 d.Phi + s5 f * pderivFrac 5 d.Phi = 0 := by
        have h4 : -pderivFrac 4 d.Phi / pderivFrac 0 d.Phi =
            d.omega0 0 0 + d.omega0 1 0 * toRat (X 0) + d.omega0 2 0 * toRat (X 0) ^ 2 :=
          d.neg_pderivFrac_Phi_div_zero hirr hvars 0
        have h5 : -pderivFrac 5 d.Phi / pderivFrac 0 d.Phi =
            d.omega0 0 1 + d.omega0 1 1 * toRat (X 0) + d.omega0 2 1 * toRat (X 0) ^ 2 :=
          d.neg_pderivFrac_Phi_div_zero hirr hvars 1
        have h4' : pderivFrac 4 d.Phi = -pderivFrac 0 d.Phi * (d.omega0 0 0 + d.omega0 1 0 * toRat (X 0) + d.omega0 2 0 * toRat (X 0) ^ 2) := by
          have := (div_eq_iff hPhi0).mp h4; linear_combination -this
        have h5' : pderivFrac 5 d.Phi = -pderivFrac 0 d.Phi * (d.omega0 0 1 + d.omega0 1 1 * toRat (X 0) + d.omega0 2 1 * toRat (X 0) ^ 2) := by
          have := (div_eq_iff hPhi0).mp h5; linear_combination -this
        rw [h4', h5']
        have k0 := hkill_f 0; have k1 := hkill_f 1; have k2 := hkill_f 2
        simp only [mulVec, dotProduct, Fin.sum_univ_three, fvec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, add_zero] at k0 k1 k2
        linear_combination -pderivFrac 0 d.Phi * (k0 + k1 * toRat (X 0) + k2 * toRat (X 0) ^ 2)
      rw [d.pderivFrac_Phi_eq 4, d.pderivFrac_Phi_eq 5] at h0
      field_simp [hB_r] at h0; simpa only [mul_zero] using h0
    have hW4_no4 : pderivFrac 4 (toRat (d.B * pderiv 4 d.A - d.A * pderiv 4 d.B)) = 0 := by
      rw [pderivFrac_toRat]
      have h44 : pderiv 4 (d.B * pderiv 4 d.A - d.A * pderiv 4 d.B) = 0 := by
        simp only [map_sub, pderiv_mul,
          pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (d.hA_MA 4)),
          pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one (d.hB_MA 4))]
        ring
      rw [h44, toRat_zero]
    have hW5_deg4 : (d.B * pderiv 5 d.A - d.A * pderiv 5 d.B).degreeOf 4 ≤ 2 := by
      refine (degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)
      · exact (degreeOf_mul_le 4 _ _).trans (Nat.add_le_add (d.hB_MA 4) ((degreeOf_pderiv_le_self 5 4 d.A).trans (d.hA_MA 4)))
      · exact (degreeOf_mul_le 4 _ _).trans (Nat.add_le_add (d.hA_MA 4) ((degreeOf_pderiv_le_self 5 4 d.B).trans (d.hB_MA 4)))
    have hW5_d3 : pderivFrac 4 (pderivFrac 4 (pderivFrac 4 (toRat (d.B * pderiv 5 d.A - d.A * pderiv 5 d.B)))) = 0 := by
      rw [pderivFrac_toRat, pderivFrac_toRat, pderivFrac_toRat]
      have h3 : pderiv 4 (pderiv 4 (pderiv 4 (d.B * pderiv 5 d.A - d.A * pderiv 5 d.B))) = 0 := by
        ext m; simp only [coeff_pderiv, AddMonoidAlgebra.coeff_zero]
        have hc0 : (d.B * pderiv 5 d.A - d.A * pderiv 5 d.B).coeff
            (m + Finsupp.single 4 1 + Finsupp.single 4 1 + Finsupp.single 4 1) = 0 := by
          by_contra hne
          have hle := degreeOf_eq_sup 4 (d.B * pderiv 5 d.A - d.A * pderiv 5 d.B) ▸
            Finset.le_sup (f := fun n : Fin 8 →₀ ℕ ↦ n 4) (mem_support_iff.mpr hne)
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
        rw [hc0]; simp
      rw [h3, toRat_zero]
    have hs5_d4 : pderivFrac 4 (s5 f) = 0 := by
      rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 5).symm 4 = 5 := by decide
      rw [this, hf_v 5 (by decide), map_zero]
    have h3 := congrArg (fun x ↦ pderivFrac 4 (pderivFrac 4 (pderivFrac 4 x))) hW4_eq
    simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_zero, hW4_no4, hs5_d4,
      mul_zero, zero_mul, add_zero, zero_add, hW5_d3] at h3
    have hf3 : pderivFrac 4 (pderivFrac 4 (pderivFrac 4 f)) = 0 :=
      (mul_eq_zero.mp h3).resolve_right (toRat_ne_zero_iff.mpr (d.wronskian_even_ne_zero hirr hvars (by decide)))
    obtain ⟨c, hc⟩ := exists_quad_cube2 4 hf_v hf3
    let fp : Polynomial K := Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 2) * Polynomial.X ^ 2
    have hfeq : f = toRat (Polynomial.aeval (X (4 : Fin 8)) fp) := by
      rw [hc]; simp only [fp, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
    refine ⟨fp, fun h0 ↦ hf_ne (by rw [hfeq, h0, map_zero, toRat_zero]), ?_, hfeq⟩
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  obtain ⟨fp, hfp_ne, hfp_deg, hf_fp⟩ := hf_poly
  -- Step 3: Form the invertible `2 × 2` matrix `Q` (`col 0 = omega0 r 0 * f`, `col 1 = omega0 r 2`) and invert on all 4 faces!
  let Q : Fin 2 → Fin 2 → RatF (Fin 8) K := fun i j ↦
    if j = 0 then (if i = 0 then d.omega0 r₁ 0 else d.omega0 r₂ 0) * f
    else (if i = 0 then d.omega0 r₁ 2 else d.omega0 r₂ 2)
  have hQ_det_ne : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 ≠ 0 := by
    intro h0
    have hom1 : ∀ r, d.omega0 r 1 = -d.omega0 r 0 * f / s5 f := fun r ↦ by
      have hk := hkill_f r
      simp only [mulVec, dotProduct, Fin.sum_univ_three, fvec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero] at hk
      field_simp [(map_ne_zero s5).mpr hf_ne]; linear_combination hk
    have h02 : d.omega0 r₁ 0 * d.omega0 r₂ 2 - d.omega0 r₁ 2 * d.omega0 r₂ 0 = 0 := by
      have hfac : f * (d.omega0 r₁ 0 * d.omega0 r₂ 2 - d.omega0 r₁ 2 * d.omega0 r₂ 0) = 0 := by
        simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h0; linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left hf_ne
    have h12 : d.omega0 r₁ 1 * d.omega0 r₂ 2 - d.omega0 r₁ 2 * d.omega0 r₂ 1 = 0 := by
      rw [hom1 r₁, hom1 r₂]; field_simp [(map_ne_zero s5).mpr hf_ne]; linear_combination -f * h02
    have h01 : d.omega0 r₁ 0 * d.omega0 r₂ 1 - d.omega0 r₁ 1 * d.omega0 r₂ 0 = 0 := by
      rw [hom1 r₁, hom1 r₂]; field_simp [(map_ne_zero s5).mpr hf_ne]; ring
    fin_cases k₁ <;> fin_cases k₂
    · exact hmin (by ring)
    · exact hmin h01
    · exact hmin h02
    · exact hmin (by change d.omega0 r₁ 1 * d.omega0 r₂ 0 - d.omega0 r₁ 0 * d.omega0 r₂ 1 = 0; linear_combination -h01)
    · exact hmin (by ring)
    · exact hmin h12
    · exact hmin (by change d.omega0 r₁ 2 * d.omega0 r₂ 0 - d.omega0 r₁ 0 * d.omega0 r₂ 2 = 0; linear_combination -h02)
    · exact hmin (by change d.omega0 r₁ 2 * d.omega0 r₂ 1 - d.omega0 r₁ 1 * d.omega0 r₂ 2 = 0; linear_combination -h12)
    · exact hmin (by ring)
  let fe : Fin 6 → RatF (Fin 8) K := fun m ↦ ratPerm2 (Equiv.swap 4 ⟨1 + m.val, by omega⟩) f
  have hfe_ne : ∀ m : Fin 6, fe m ≠ 0 := fun m ↦ (map_ne_zero _).mpr hf_ne
  have hfe_lo : ∀ (ℓ : Fin 4) (k : Fin 3),
      ratPerm2 (loPerm2 ℓ) (ratPerm2 (Equiv.swap 4 (ParityPencilData.evenSlot3 k)) f) = fe (edgeSlot ℓ k) := by
    intro ℓ k
    rw [ratPerm2_comp]
    refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hf_v j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
    intro j hj; have h4 := mem_singleton.mp hj; subst h4
    fin_cases ℓ <;> fin_cases k <;> rfl
  have hfe_lo0 : ∀ ℓ : Fin 4, ratPerm2 (loPerm2 ℓ) f = fe (edgeSlot ℓ 0) := fun ℓ ↦ by
    have h := hfe_lo ℓ 0; simp only [ParityPencilData.evenSlot3, Matrix.cons_val_zero, Equiv.swap_self] at h
    rwa [ratPerm2_refl f] at h
  have hfe_lo1 : ∀ ℓ : Fin 4, ratPerm2 (loPerm2 ℓ) (s5 f) = fe (edgeSlot ℓ 1) := fun ℓ ↦ hfe_lo ℓ 1
  -- On every face `ℓ`, `Q_ℓ(j, 0) * (V_i a / fe a - V_i b / fe b) + Q_ℓ(j, 1) * V_i c = δ_{j, i}`!
  set ΔQ := Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0
  let invQ0 : Fin 2 → RatF (Fin 8) K := fun i ↦ if i = 0 then Q 1 1 / ΔQ else -Q 0 1 / ΔQ
  let invQ1 : Fin 2 → RatF (Fin 8) K := fun i ↦ if i = 0 then -Q 1 0 / ΔQ else Q 0 0 / ΔQ
  have hQ_inv_eq : ∀ (ℓ : Fin 4) (i : Fin 2),
      let V := if i = 0 then V0 else V1
      V (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1) = ratPerm2 (loPerm2 ℓ) (invQ0 i) ∧
      V (edgeSlot ℓ 2) = ratPerm2 (loPerm2 ℓ) (invQ1 i) := by
    intro ℓ i
    set σ := ratPerm2 (K := K) (loPerm2 ℓ)
    have hsys : ∀ j : Fin 2,
        let V := if i = 0 then V0 else V1
        σ (Q j 0) * (V (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1)) +
        σ (Q j 1) * V (edgeSlot ℓ 2) = if j = i then 1 else 0 := by
      intro j
      have hM_l : ∀ r k, omega0At d ℓ r k = σ (d.omega0 r k) := fun r k ↦ by rw [omega0At_eq_map_loPerm2 d ℓ]; rfl
      have hkill_l : ∀ r : Fin 3, σ (d.omega0 r 0) * fe (edgeSlot ℓ 0) + σ (d.omega0 r 1) * fe (edgeSlot ℓ 1) = 0 := fun r ↦ by
        have h := congrArg σ (hkill_f r)
        simp only [mulVec, dotProduct, Fin.sum_univ_three, fvec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, add_zero, map_add, map_mul, map_zero] at h
        have hf0' : σ f = fe (edgeSlot ℓ 0) := hfe_lo0 ℓ
        have hf1' : σ (s5 f) = fe (edgeSlot ℓ 1) := hfe_lo1 ℓ
        rwa [hf0', hf1'] at h
      have hlin : ∀ (V : Fin 6 → RatF (Fin 8) K) (r : Fin 3),
          σ (d.omega0 r 0) * fe (edgeSlot ℓ 0) * (V (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1)) +
          σ (d.omega0 r 2) * V (edgeSlot ℓ 2) = (omega0At d ℓ *ᵥ (fun k ↦ V (edgeSlot ℓ k))) r := fun V r ↦ by
        simp only [mulVec, dotProduct, Fin.sum_univ_three, hM_l]
        have h1 := hkill_l r
        have hne0 := hfe_ne (edgeSlot ℓ 0); have hne1 := hfe_ne (edgeSlot ℓ 1)
        field_simp [hne0, hne1]; linear_combination -V (edgeSlot ℓ 1) * h1
      have hQ00 : Q 0 0 = d.omega0 r₁ 0 * f := rfl
      have hQ01 : Q 0 1 = d.omega0 r₁ 2 := rfl
      have hQ10 : Q 1 0 = d.omega0 r₂ 0 * f := rfl
      have hQ11 : Q 1 1 = d.omega0 r₂ 2 := rfl
      fin_cases i <;> fin_cases j
      · change σ (Q 0 0) * (V0 (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V0 (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1)) +
            σ (Q 0 1) * V0 (edgeSlot ℓ 2) = 1
        rw [hQ00, hQ01, map_mul, hfe_lo0 ℓ, hlin V0 r₁]; exact (hV0_om ℓ).1
      · change σ (Q 1 0) * (V0 (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V0 (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1)) +
            σ (Q 1 1) * V0 (edgeSlot ℓ 2) = 0
        rw [hQ10, hQ11, map_mul, hfe_lo0 ℓ, hlin V0 r₂]; exact (hV0_om ℓ).2
      · change σ (Q 0 0) * (V1 (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V1 (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1)) +
            σ (Q 0 1) * V1 (edgeSlot ℓ 2) = 0
        rw [hQ00, hQ01, map_mul, hfe_lo0 ℓ, hlin V1 r₁]; exact (hV1_om ℓ).1
      · change σ (Q 1 0) * (V1 (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V1 (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1)) +
            σ (Q 1 1) * V1 (edgeSlot ℓ 2) = 1
        rw [hQ10, hQ11, map_mul, hfe_lo0 ℓ, hlin V1 r₂]; exact (hV1_om ℓ).2
    have h0 := hsys 0; have h1 := hsys 1
    have hΔ_l : σ ΔQ ≠ 0 := (map_ne_zero σ).mpr hQ_det_ne
    have hΔ_exp : σ ΔQ = σ (Q 0 0) * σ (Q 1 1) - σ (Q 0 1) * σ (Q 1 0) := by simp only [ΔQ, map_sub, map_mul]
    fin_cases i
    · change (V0 (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V0 (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1) = σ (Q 1 1 / ΔQ)) ∧
          (V0 (edgeSlot ℓ 2) = σ (-Q 1 0 / ΔQ))
      change σ (Q 0 0) * (V0 (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V0 (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1)) +
        σ (Q 0 1) * V0 (edgeSlot ℓ 2) = 1 at h0
      change σ (Q 1 0) * (V0 (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V0 (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1)) +
        σ (Q 1 1) * V0 (edgeSlot ℓ 2) = 0 at h1
      simp only [map_div₀, map_neg]
      constructor
      · rw [eq_div_iff hΔ_l, hΔ_exp]; linear_combination σ (Q 1 1) * h0 - σ (Q 0 1) * h1
      · rw [eq_div_iff hΔ_l, hΔ_exp]; linear_combination -σ (Q 1 0) * h0 + σ (Q 0 0) * h1
    · change (V1 (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V1 (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1) = σ (-Q 0 1 / ΔQ)) ∧
          (V1 (edgeSlot ℓ 2) = σ (Q 0 0 / ΔQ))
      change σ (Q 0 0) * (V1 (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V1 (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1)) +
        σ (Q 0 1) * V1 (edgeSlot ℓ 2) = 0 at h0
      change σ (Q 1 0) * (V1 (edgeSlot ℓ 0) / fe (edgeSlot ℓ 0) - V1 (edgeSlot ℓ 1) / fe (edgeSlot ℓ 1)) +
        σ (Q 1 1) * V1 (edgeSlot ℓ 2) = 1 at h1
      simp only [map_div₀, map_neg]
      constructor
      · rw [eq_div_iff hΔ_l, hΔ_exp]; linear_combination σ (Q 1 1) * h0 - σ (Q 0 1) * h1
      · rw [eq_div_iff hΔ_l, hΔ_exp]; linear_combination -σ (Q 1 0) * h0 + σ (Q 0 0) * h1
  -- Deduce `invQ1 i` depends ONLY on `X 6` (`lo2(invQ1 i) = V_i 5 = lo3(invQ1 i)`!)
  have hinvQ1_pd : ∀ (i : Fin 2) (j : Fin 8), j ≠ 6 → pderivFrac j (invQ1 i) = 0 := by
    have hQ_pd : ∀ a b j, j ∉ ({4, 5, 6} : Finset (Fin 8)) → pderivFrac j (Q a b) = 0 := fun a b j hj ↦ by
      have hj4 : j ≠ 4 := fun h ↦ by subst h; exact hj (by decide)
      fin_cases a <;> fin_cases b
      · change pderivFrac j (d.omega0 r₁ 0 * f) = 0
        rw [pderivFrac_mul, omega0_pderivFrac_eq_zero d hirr hvars r₁ 0 hj, hf_v j hj4, zero_mul, mul_zero, add_zero]
      · exact omega0_pderivFrac_eq_zero d hirr hvars r₁ 2 hj
      · change pderivFrac j (d.omega0 r₂ 0 * f) = 0
        rw [pderivFrac_mul, omega0_pderivFrac_eq_zero d hirr hvars r₂ 0 hj, hf_v j hj4, zero_mul, mul_zero, add_zero]
      · exact omega0_pderivFrac_eq_zero d hirr hvars r₂ 2 hj
    have hinv1_out : ∀ (i : Fin 2) (j : Fin 8), j ∉ ({4, 5, 6} : Finset (Fin 8)) → pderivFrac j (invQ1 i) = 0 := fun i j hj ↦ by
      have hΔ0 : pderivFrac j ΔQ = 0 := by
        simp only [ΔQ, pderivFrac_sub, pderivFrac_mul, hQ_pd _ _ j hj, zero_mul, mul_zero, add_zero, sub_self]
      fin_cases i
      · change pderivFrac j (-Q 1 0 / ΔQ) = 0
        rw [pderivFrac_div, pderivFrac_neg, hQ_pd 1 0 j hj, hΔ0, neg_zero, zero_mul, mul_zero, sub_self, zero_div]
      · change pderivFrac j (Q 0 0 / ΔQ) = 0
        rw [pderivFrac_div, hQ_pd 0 0 j hj, hΔ0, zero_mul, mul_zero, sub_self, zero_div]
    intro i j hj6
    have heq23 : invQ1 i = ratPerm2 (loPerm2 2) (invQ1 i) := by
      have h2 := (hQ_inv_eq 2 i).2; have h3 := (hQ_inv_eq 3 i).2
      have hlo3 : ratPerm2 (loPerm2 3) (invQ1 i) = invQ1 i := by
        have hid : loPerm2 3 = Equiv.refl (Fin 8) := by ext y; rfl
        rw [hid]; exact ratPerm2_refl _
      rw [hlo3] at h3; exact h3.symm.trans h2
    by_cases hj4 : j = 4
    · subst hj4; have h := congrArg (pderivFrac 4) heq23
      rw [pderivFrac_ratPerm2] at h; have hs : (loPerm2 2).symm 4 = 2 := by decide
      rw [hs, hinv1_out i 2 (by decide), map_zero] at h; exact h
    · by_cases hj5 : j = 5
      · subst hj5; have h := congrArg (pderivFrac 5) heq23
        rw [pderivFrac_ratPerm2] at h; have hs : (loPerm2 2).symm 5 = 3 := by decide
        rw [hs, hinv1_out i 3 (by decide), map_zero] at h; exact h
      · exact hinv1_out i j (fun hm ↦ by
          have : j = 4 ∨ j = 5 ∨ j = 6 := by simp at hm; exact hm
          rcases this with rfl | rfl | rfl <;> first | exact hj4 rfl | exact hj5 rfl | exact hj6 rfl)
  -- Set `q_i := s6 (invQ1 i)` and `p_i := q_i / f` (both in `{4}`!), so `invQ1 i = s6 f * s6 p_i` and `invQ0 i = p_i - s5 p_i`!
  let p : Fin 2 → RatF (Fin 8) K := fun i ↦ s6 (invQ1 i) / f
  have hp_v : ∀ (i : Fin 2) (j : Fin 8), j ≠ 4 → pderivFrac j (p i) = 0 := fun i j hj ↦ by
    have hs6j : pderivFrac j (s6 (invQ1 i)) = 0 := by
      rw [pderivFrac_ratPerm2]
      have hne6 : (Equiv.swap (4 : Fin 8) 6).symm j ≠ 6 := fun h ↦ hj (by
        have := congrArg (Equiv.swap (4 : Fin 8) 6) h; simpa using this)
      rw [hinvQ1_pd i _ hne6, map_zero]
    simp only [p, pderivFrac_div, hs6j, hf_v j hj, zero_mul, mul_zero, sub_self, zero_div]
  have hinvQ1_p : ∀ i : Fin 2, invQ1 i = s6 f * s6 (p i) := fun i ↦ by
    simp only [p, map_div₀]
    rw [show s6 (s6 (invQ1 i)) = invQ1 i by
      rw [ratPerm2_comp, show (Equiv.swap (4 : Fin 8) 6).trans (Equiv.swap 4 6) = Equiv.refl (Fin 8) from by
        ext x; simp]; exact ratPerm2_refl _]
    field_simp [(map_ne_zero s6).mpr hf_ne]
  have hinvQ0_p : ∀ i : Fin 2, invQ0 i = p i - s5 (p i) := fun i ↦ by
    have h0 := (hQ_inv_eq 0 i).2; have h1 := (hQ_inv_eq 1 i).2; have h3 := (hQ_inv_eq 3 i).1
    have hlo3 : ratPerm2 (loPerm2 3) (invQ0 i) = invQ0 i := by
      have hid : loPerm2 3 = Equiv.refl (Fin 8) := by ext y; rfl
      rw [hid]; exact ratPerm2_refl _
    rw [hlo3] at h3
    have hlo0_inv1 : ratPerm2 (loPerm2 0) (invQ1 i) = f * p i := by
      rw [hinvQ1_p i, map_mul, ratPerm2_comp, ratPerm2_comp]
      have h1' : ratPerm2 ((Equiv.swap (4 : Fin 8) 6).trans (loPerm2 0)) f = f := by
        refine (ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hf_v j (fun h4 ↦ hj (mem_singleton.mpr h4)))
          (τ := Equiv.refl (Fin 8)) (fun j hj ↦ by have h4 := mem_singleton.mp hj; subst h4; rfl)).trans (ratPerm2_refl f)
      have h2' : ratPerm2 ((Equiv.swap (4 : Fin 8) 6).trans (loPerm2 0)) (p i) = p i := by
        refine (ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hp_v i j (fun h4 ↦ hj (mem_singleton.mpr h4)))
          (τ := Equiv.refl (Fin 8)) (fun j hj ↦ by have h4 := mem_singleton.mp hj; subst h4; rfl)).trans (ratPerm2_refl (p i))
      rw [h1', h2']
    have hlo1_inv1 : ratPerm2 (loPerm2 1) (invQ1 i) = s5 f * s5 (p i) := by
      rw [hinvQ1_p i, map_mul, ratPerm2_comp, ratPerm2_comp]
      have h1' : ratPerm2 ((Equiv.swap (4 : Fin 8) 6).trans (loPerm2 1)) f = s5 f :=
        ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hf_v j (fun h4 ↦ hj (mem_singleton.mpr h4)))
          (fun j hj ↦ by have h4 := mem_singleton.mp hj; subst h4; rfl)
      have h2' : ratPerm2 ((Equiv.swap (4 : Fin 8) 6).trans (loPerm2 1)) (p i) = s5 (p i) :=
        ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hp_v i j (fun h4 ↦ hj (mem_singleton.mpr h4)))
          (fun j hj ↦ by have h4 := mem_singleton.mp hj; subst h4; rfl)
      rw [h1', h2']
    have hfe3 : fe 3 = f := by simp only [fe, show (⟨1 + (3 : Fin 6).val, by omega⟩ : Fin 8) = 4 by rfl, Equiv.swap_self]; exact ratPerm2_refl f
    have hfe4 : fe 4 = s5 f := rfl
    change (if i = 0 then V0 else V1) 3 = ratPerm2 (loPerm2 0) (invQ1 i) at h0
    change (if i = 0 then V0 else V1) 4 = ratPerm2 (loPerm2 1) (invQ1 i) at h1
    rw [← h3]; change (if i = 0 then V0 else V1) 3 / fe 3 - (if i = 0 then V0 else V1) 4 / fe 4 = _
    rw [h0, h1, hlo0_inv1, hlo1_inv1, hfe3, hfe4]
    field_simp [hf_ne, (map_ne_zero s5).mpr hf_ne]
  -- Step 4: Apply `deriv_op_omega0_ratio_eq_zero` to `k = 2` ⇒ `p 1 = c * p 0 + d0` (`d0 ≠ 0`)!
  have hΔp_ne : (p 0 - s5 (p 0)) * (s6 f * s6 (p 1)) - (p 1 - s5 (p 1)) * (s6 f * s6 (p 0)) ≠ 0 := by
    rw [← hinvQ0_p 0, ← hinvQ1_p 1, ← hinvQ0_p 1, ← hinvQ1_p 0]
    simp only [invQ0, invQ1, ↓reduceIte, fin2_one_eq_zero_iff]
    have hfac : (Q 1 1 / ΔQ) * (Q 0 0 / ΔQ) - (-Q 0 1 / ΔQ) * (-Q 1 0 / ΔQ) = 1 / ΔQ := by
      field_simp [hQ_det_ne]; simp only [ΔQ]; ring
    rw [hfac]; exact div_ne_zero one_ne_zero hQ_det_ne
  -- Note `p 0` or `p 1` has nonzero derivative! Without loss of generality work with whichever has nonzero derivative,
  -- actually prove `p 0' ≠ 0 ∨ p 1' ≠ 0` directly (if both constant, `p 0 - s5 (p 0) = 0` and `p 1 - s5 (p 1) = 0`, contradicting `hΔp_ne`!).
  have hp_aff : ∃ (c d0 : K) (p_main : RatF (Fin 8) K), d0 ≠ 0 ∧
      (∀ j ≠ 4, pderivFrac j p_main = 0) ∧ pderivFrac 4 p_main ≠ 0 ∧
      ((p 0 = p_main ∧ p 1 = algebraMap K _ c * p_main + algebraMap K _ d0) ∨
       (p 1 = p_main ∧ p 0 = algebraMap K _ c * p_main + algebraMap K _ d0)) := by
    have hQ2_eq : d.omega0 r₁ 2 = -(p 1 - s5 (p 1)) * ΔQ ∧ d.omega0 r₂ 2 = (p 0 - s5 (p 0)) * ΔQ := by
      have h0 := hinvQ0_p 0; have h1 := hinvQ0_p 1
      simp only [invQ0, ↓reduceIte, fin2_one_eq_zero_iff, Q] at h0 h1
      constructor
      · field_simp [hQ_det_ne] at h1; linear_combination -h1
      · field_simp [hQ_det_ne] at h0; linear_combination h0
    by_cases hp0' : pderivFrac 4 (p 0) ≠ 0
    · have hp05_ne : p 0 - s5 (p 0) ≠ 0 := fun h0 ↦ by
        have h := congrArg (pderivFrac 4) h0
        rw [pderivFrac_sub, pderivFrac_zero, pderivFrac_ratPerm2] at h
        have hs : (Equiv.swap (4 : Fin 8) 5).symm 4 = 5 := by decide
        rw [hs, hp_v 0 5 (by decide), map_zero, sub_zero] at h; exact hp0' h
      have hom_r2_ne : d.omega0 r₂ 2 ≠ 0 := by rw [hQ2_eq.2]; exact mul_ne_zero hp05_ne hQ_det_ne
      have hDrat := deriv_op_omega0_ratio_eq_zero d hirr hvars hfvec_v hkill_f r₁ r₂ 2 hom_r2_ne
      rw [hQ2_eq.1, hQ2_eq.2, show -(p 1 - s5 (p 1)) * ΔQ / ((p 0 - s5 (p 0)) * ΔQ) = -(p 1 - s5 (p 1)) / (p 0 - s5 (p 0)) by
        field_simp [hQ_det_ne, hp05_ne]] at hDrat
      rw [Fin.sum_univ_three] at hDrat
      simp only [fvec, ParityPencilData.evenSlot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, add_zero] at hDrat
      -- Apply `s6` (`swap 4 6`) to transport `(4, 5)` to `(6, 5)` so we can call `exists_affine_of_deriv_ratio_annihilated`!
      have hann :
          (s5 (f * pderivFrac 4 (p 1)) - s6 (f * pderivFrac 4 (p 1))) * (s5 (p 0) - s6 (p 0)) -
          (s5 (f * pderivFrac 4 (p 0)) - s6 (f * pderivFrac 4 (p 0))) * (s5 (p 1) - s6 (p 1)) = 0 := by
        have hs5_4 : ∀ g : RatF (Fin 8) K, (∀ j ≠ 4, pderivFrac j g = 0) → pderivFrac 4 (s5 g) = 0 := fun g hg ↦ by
          rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 5).symm 4 = 5 := by decide
          rw [this, hg 5 (by decide), map_zero]
        have hs5_5 : ∀ g : RatF (Fin 8) K, pderivFrac 5 (s5 g) = s5 (pderivFrac 4 g) := fun g ↦ by
          rw [pderivFrac_ratPerm2]; rfl
        simp only [pderivFrac_div, pderivFrac_neg, pderivFrac_sub, hs5_4 _ (hp_v 0), hs5_4 _ (hp_v 1),
          hs5_5, hp_v 0 5 (by decide), hp_v 1 5 (by decide), sub_zero, zero_sub, neg_neg] at hDrat
        field_simp [hp05_ne] at hDrat
        have h45_eq :
            (f * pderivFrac 4 (p 1) - s5 (f * pderivFrac 4 (p 1))) * (p 0 - s5 (p 0)) -
            (f * pderivFrac 4 (p 0) - s5 (f * pderivFrac 4 (p 0))) * (p 1 - s5 (p 1)) = 0 := by
          simp only [map_mul]; linear_combination -hDrat
        have hsw := congrArg s6 h45_eq
        simp only [map_sub, map_mul, map_zero] at hsw
        have hfix : ∀ g : RatF (Fin 8) K, (∀ j ≠ 4, pderivFrac j g = 0) → s6 (s5 g) = s5 g := fun g hg ↦ by
          rw [ratPerm2_comp]
          exact ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hg j (fun h4 ↦ hj (mem_singleton.mpr h4)))
            (fun j hj ↦ by have h4 := mem_singleton.mp hj; subst h4; rfl)
        have hp0_d4 : ∀ j ≠ 4, pderivFrac j (pderivFrac 4 (p 0)) = 0 := fun j hj ↦ by
          rw [pderivFrac_comm j 4, hp_v 0 j hj, pderivFrac_zero]
        have hp1_d4 : ∀ j ≠ 4, pderivFrac j (pderivFrac 4 (p 1)) = 0 := fun j hj ↦ by
          rw [pderivFrac_comm j 4, hp_v 1 j hj, pderivFrac_zero]
        rw [hfix _ hf_v, hfix _ hp1_d4, hfix _ hp0_d4, hfix _ (hp_v 0), hfix _ (hp_v 1)] at hsw
        simp only [map_mul] at hsw ⊢
        linear_combination hsw
      obtain ⟨c, d0, hp1_eq⟩ := exists_affine_of_deriv_ratio_annihilated hf_v (hp_v 0) (hp_v 1) hf_ne hp0' hann
      have hd0_ne : d0 ≠ 0 := fun h0 ↦ hΔp_ne (by
        rw [hp1_eq, h0, map_zero, add_zero]; simp only [map_mul, s5, s6, ratPerm2_algebraMap]; ring)
      exact ⟨c, d0, p 0, hd0_ne, hp_v 0, hp0', Or.inl ⟨rfl, hp1_eq⟩⟩
    · push Not at hp0'
      obtain ⟨d0, hd0_eq⟩ := exists_const_all2 (f := p 0) fun j ↦ by
        by_cases hj : j = 4
        · subst hj; exact hp0'
        · exact hp_v 0 j hj
      have hd0_ne : d0 ≠ 0 := fun h0 ↦ hΔp_ne (by
        rw [hd0_eq, h0, map_zero, map_zero, map_zero]; ring)
      have hp1' : pderivFrac 4 (p 1) ≠ 0 := fun h1 ↦ by
        obtain ⟨c1, hc1⟩ := exists_const_all2 (f := p 1) fun j ↦ by
          by_cases hj : j = 4; · subst hj; exact h1
          exact hp_v 1 j hj
        rw [hd0_eq, hc1] at hΔp_ne
        simp only [s5, s6, ratPerm2_algebraMap] at hΔp_ne
        exact hΔp_ne (by ring)
      exact ⟨0, d0, p 1, hd0_ne, hp_v 1, hp1', Or.inr ⟨rfl, by rw [hd0_eq, map_zero, zero_mul, zero_add]⟩⟩
  obtain ⟨c_aff, d0_aff, p0, hd0_aff, hp0_v, hp0'_ne, hp_cases⟩ := hp_aff
  -- Step 5: Compute `Q 0 0, Q 1 0, Q 0 1, Q 1 1` explicitly in terms of `p0` and `f`, and deduce `f * p0' = κ ≠ 0`!
  have hQ_explicit : ∃ (a1 b1 c1 a2 b2 c2 : K), a1 * b2 - b1 * a2 ≠ 0 ∧
      d.omega0 r₁ 2 = algebraMap K _ c1 / s6 f ∧
      d.omega0 r₂ 2 = algebraMap K _ c2 / s6 f ∧
      d.omega0 r₁ 0 * f * (p0 - s5 p0) + d.omega0 r₁ 2 * s6 f * s6 p0 = algebraMap K _ a1 ∧
      d.omega0 r₂ 0 * f * (p0 - s5 p0) + d.omega0 r₂ 2 * s6 f * s6 p0 = algebraMap K _ a2 ∧
      d.omega0 r₁ 0 * f = (algebraMap K _ a1 - algebraMap K _ c1 * s6 p0) / (p0 - s5 p0) ∧
      d.omega0 r₂ 0 * f = (algebraMap K _ a2 - algebraMap K _ c2 * s6 p0) / (p0 - s5 p0) ∧
      (c1 ≠ 0 ∨ c2 ≠ 0) := by
    have hp05_ne : p0 - s5 p0 ≠ 0 := fun h0 ↦ by
      have h := congrArg (pderivFrac 4) h0
      rw [pderivFrac_sub, pderivFrac_zero, pderivFrac_ratPerm2] at h
      have hs : (Equiv.swap (4 : Fin 8) 5).symm 4 = 5 := by decide
      rw [hs, hp0_v 5 (by decide), map_zero, sub_zero] at h; exact hp0'_ne h
    have hinv_det : (p 0 - s5 (p 0)) * (s6 f * s6 (p 1)) - (p 1 - s5 (p 1)) * (s6 f * s6 (p 0)) = 1 / ΔQ := by
      rw [← hinvQ0_p 0, ← hinvQ1_p 1, ← hinvQ0_p 1, ← hinvQ1_p 0]
      simp only [invQ0, invQ1, ↓reduceIte, fin2_one_eq_zero_iff]
      field_simp [hQ_det_ne]; simp only [ΔQ]; ring
    have hQ_from_inv : Q 0 0 = s6 f * s6 (p 1) * ΔQ ∧ Q 1 0 = -s6 f * s6 (p 0) * ΔQ ∧
        Q 0 1 = -(p 1 - s5 (p 1)) * ΔQ ∧ Q 1 1 = (p 0 - s5 (p 0)) * ΔQ := by
      have h00 := hinvQ1_p 1; have h10 := hinvQ1_p 0; have h01 := hinvQ0_p 1; have h11 := hinvQ0_p 0
      simp only [invQ0, invQ1, ↓reduceIte, fin2_one_eq_zero_iff] at h00 h10 h01 h11
      refine ⟨?_, ?_, ?_, ?_⟩
      · field_simp [hQ_det_ne] at h00; linear_combination h00
      · field_simp [hQ_det_ne] at h10; linear_combination -h10
      · field_simp [hQ_det_ne] at h01; linear_combination -h01
      · field_simp [hQ_det_ne] at h11; linear_combination h11
    have hd0_r : algebraMap K (RatF (Fin 8) K) d0_aff ≠ 0 := (map_ne_zero _).mpr hd0_aff
    have hf6_ne : s6 f ≠ 0 := (map_ne_zero s6).mpr hf_ne
    have hs5_alg : ∀ c : K, s5 (algebraMap K (RatF (Fin 8) K) c) = algebraMap K (RatF (Fin 8) K) c :=
      fun c ↦ ratPerm2_algebraMap _ c
    have hs6_alg : ∀ c : K, s6 (algebraMap K (RatF (Fin 8) K) c) = algebraMap K (RatF (Fin 8) K) c :=
      fun c ↦ ratPerm2_algebraMap _ c
    rcases hp_cases with ⟨hp0_e, hp1_e⟩ | ⟨hp1_e, hp0_e⟩
    · -- `p 0 = p0`, `p 1 = c_aff * p0 + d0_aff`, so `ΔQ = 1 / (d0_aff * s6 f * (p0 - s5 p0))`!
      have hΔQ_eq : ΔQ = 1 / (algebraMap K _ d0_aff * s6 f * (p0 - s5 p0)) := by
        rw [hp0_e, hp1_e] at hinv_det
        simp only [map_add, map_mul, hs5_alg, hs6_alg] at hinv_det
        have h1 : algebraMap K _ d0_aff * s6 f * (p0 - s5 p0) = 1 / ΔQ := by linear_combination hinv_det
        field_simp [hQ_det_ne, hd0_r, hf6_ne, hp05_ne] at h1 ⊢; linear_combination h1
      refine ⟨1, 0, -c_aff / d0_aff, 0, 1, 1 / d0_aff, by simp, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr (div_ne_zero one_ne_zero hd0_aff)⟩
      · have h := hQ_from_inv.2.2.1; simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h
        rw [h, hp1_e, hΔQ_eq]; simp only [map_add, map_mul, map_div₀, map_neg, hs5_alg]
        field_simp [hd0_r, hf6_ne, hp05_ne]; ring
      · have h := hQ_from_inv.2.2.2; simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h
        rw [h, hp0_e, hΔQ_eq]; simp only [map_div₀, map_one]
        field_simp [hd0_r, hf6_ne, hp05_ne]
      · have h1 := hQ_from_inv.1; have h2 := hQ_from_inv.2.2.1; simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h1 h2
        rw [h1, h2, hp1_e, hΔQ_eq]; simp only [map_add, map_mul, map_one, hs5_alg, hs6_alg]
        field_simp [hd0_r, hf6_ne, hp05_ne]; ring
      · have h1 := hQ_from_inv.2.1; have h2 := hQ_from_inv.2.2.2; simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h1 h2
        rw [h1, h2, hp0_e, hΔQ_eq]; simp only [map_zero]
        field_simp [hd0_r, hf6_ne, hp05_ne]; ring
      · have h1 := hQ_from_inv.1; simp only [Q, ↓reduceIte] at h1
        rw [h1, hp1_e, hΔQ_eq]; simp only [map_add, map_mul, map_div₀, map_neg, map_one, hs6_alg]
        field_simp [hd0_r, hf6_ne, hp05_ne]; ring
      · have h1 := hQ_from_inv.2.1; simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h1
        rw [h1, hp0_e, hΔQ_eq]; simp only [map_div₀, map_one, map_zero]
        field_simp [hd0_r, hf6_ne, hp05_ne]; ring
    · -- `p 1 = p0`, `p 0 = c_aff * p0 + d0_aff`, so `ΔQ = -1 / (d0_aff * s6 f * (p0 - s5 p0))`!
      have hΔQ_eq : ΔQ = -1 / (algebraMap K _ d0_aff * s6 f * (p0 - s5 p0)) := by
        rw [hp0_e, hp1_e] at hinv_det
        simp only [map_add, map_mul, hs5_alg, hs6_alg] at hinv_det
        have h1 : -(algebraMap K _ d0_aff * s6 f * (p0 - s5 p0)) = 1 / ΔQ := by linear_combination hinv_det
        field_simp [hQ_det_ne, hd0_r, hf6_ne, hp05_ne] at h1 ⊢; linear_combination -h1
      refine ⟨0, 1, 1 / d0_aff, 1, 0, -c_aff / d0_aff, by simp, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl (div_ne_zero one_ne_zero hd0_aff)⟩
      · have h := hQ_from_inv.2.2.1; simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h
        rw [h, hp1_e, hΔQ_eq]; simp only [map_div₀, map_one]
        field_simp [hd0_r, hf6_ne, hp05_ne]
      · have h := hQ_from_inv.2.2.2; simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h
        rw [h, hp0_e, hΔQ_eq]; simp only [map_add, map_mul, map_div₀, map_neg, hs5_alg]
        field_simp [hd0_r, hf6_ne, hp05_ne]; ring
      · have h1 := hQ_from_inv.1; have h2 := hQ_from_inv.2.2.1; simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h1 h2
        rw [h1, h2, hp1_e, hΔQ_eq]; simp only [map_zero]
        field_simp [hd0_r, hf6_ne, hp05_ne]; ring
      · have h1 := hQ_from_inv.2.1; have h2 := hQ_from_inv.2.2.2; simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h1 h2
        rw [h1, h2, hp0_e, hΔQ_eq]; simp only [map_add, map_mul, map_one, hs5_alg, hs6_alg]
        field_simp [hd0_r, hf6_ne, hp05_ne]; ring
      · have h1 := hQ_from_inv.1; simp only [Q, ↓reduceIte] at h1
        rw [h1, hp1_e, hΔQ_eq]; simp only [map_div₀, map_one, map_zero]
        field_simp [hd0_r, hf6_ne, hp05_ne]; ring
      · have h1 := hQ_from_inv.2.1; simp only [Q, ↓reduceIte, fin2_one_eq_zero_iff] at h1
        rw [h1, hp0_e, hΔQ_eq]; simp only [map_add, map_mul, map_div₀, map_neg, map_one, hs6_alg]
        field_simp [hd0_r, hf6_ne, hp05_ne]; ring
  obtain ⟨a1, b1, c1, a2, b2, c2, -, hom12, hom22, hcomb1, hcomb2, hom10, hom20, hc12_ne⟩ := hQ_explicit
  -- Deduce `f * pderivFrac 4 p0 = κ` (`κ ∈ K \ {0}`) from `D(d.omega0 r 0 * f) = 0`!
  have hfp0'_const : ∃ κ : K, κ ≠ 0 ∧ f * pderivFrac 4 p0 = algebraMap K (RatF (Fin 8) K) κ := by
    -- Pick `r ∈ {r₁, r₂}` with `c_r ≠ 0`, use `D(d.omega0 r 0 * f) = 0`!
    have hD_om0f : ∀ r : Fin 3,
        f * pderivFrac 4 (d.omega0 r 0 * f) + s5 f * pderivFrac 5 (d.omega0 r 0 * f) = 0 := fun r ↦ by
      -- From `deriv_op_omega0_ratio_eq_zero` proof step 3: `D(d.omega0 r 0) = -f' * d.omega0 r 0`!
      -- Re-derive directly in 6 lines from `f * ∂₄ Φ + s5 f * ∂₅ Φ = 0`:
      have hPhi0 : pderivFrac 0 d.Phi ≠ 0 := d.pderivFrac_Phi_ne_zero hirr hvars (by decide)
      have hDPhi : f * pderivFrac 4 d.Phi + s5 f * pderivFrac 5 d.Phi = 0 := by
        have h4 : -pderivFrac 4 d.Phi / pderivFrac 0 d.Phi =
            d.omega0 0 0 + d.omega0 1 0 * toRat (X 0) + d.omega0 2 0 * toRat (X 0) ^ 2 :=
          d.neg_pderivFrac_Phi_div_zero hirr hvars 0
        have h5 : -pderivFrac 5 d.Phi / pderivFrac 0 d.Phi =
            d.omega0 0 1 + d.omega0 1 1 * toRat (X 0) + d.omega0 2 1 * toRat (X 0) ^ 2 :=
          d.neg_pderivFrac_Phi_div_zero hirr hvars 1
        have h4' : pderivFrac 4 d.Phi = -pderivFrac 0 d.Phi * (d.omega0 0 0 + d.omega0 1 0 * toRat (X 0) + d.omega0 2 0 * toRat (X 0) ^ 2) := by
          have := (div_eq_iff hPhi0).mp h4; linear_combination -this
        have h5' : pderivFrac 5 d.Phi = -pderivFrac 0 d.Phi * (d.omega0 0 1 + d.omega0 1 1 * toRat (X 0) + d.omega0 2 1 * toRat (X 0) ^ 2) := by
          have := (div_eq_iff hPhi0).mp h5; linear_combination -this
        rw [h4', h5']
        have k0 := hkill_f 0; have k1 := hkill_f 1; have k2 := hkill_f 2
        simp only [mulVec, dotProduct, Fin.sum_univ_three, fvec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mul_zero, add_zero] at k0 k1 k2
        linear_combination -pderivFrac 0 d.Phi * (k0 + k1 * toRat (X 0) + k2 * toRat (X 0) ^ 2)
      have hs5_0 : pderivFrac 0 (s5 f) = 0 := by
        rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 5).symm 0 = 0 := by decide
        rw [this, hf_v 0 (by decide), map_zero]
      have hs5_4 : pderivFrac 4 (s5 f) = 0 := by
        rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 5).symm 4 = 5 := by decide
        rw [this, hf_v 5 (by decide), map_zero]
      have hD_d0 : f * pderivFrac 4 (pderivFrac 0 d.Phi) + s5 f * pderivFrac 5 (pderivFrac 0 d.Phi) = 0 := by
        have h := congrArg (pderivFrac 0) hDPhi
        rw [pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_zero, hf_v 0 (by decide), hs5_0,
          zero_mul, zero_add, zero_mul, zero_add, pderivFrac_comm 0 4, pderivFrac_comm 0 5] at h; exact h
      have hD_d4 : f * pderivFrac 4 (pderivFrac 4 d.Phi) + s5 f * pderivFrac 5 (pderivFrac 4 d.Phi) =
          -pderivFrac 4 f * pderivFrac 4 d.Phi := by
        have h := congrArg (pderivFrac 4) hDPhi
        rw [pderivFrac_add, pderivFrac_mul, pderivFrac_mul, pderivFrac_zero, hs5_4,
          zero_mul, zero_add, pderivFrac_comm 4 5] at h; linear_combination h
      have hD_rat : f * pderivFrac 4 (-pderivFrac 4 d.Phi / pderivFrac 0 d.Phi) +
          s5 f * pderivFrac 5 (-pderivFrac 4 d.Phi / pderivFrac 0 d.Phi) =
          -pderivFrac 4 f * (-pderivFrac 4 d.Phi / pderivFrac 0 d.Phi) := by
        simp only [pderivFrac_div, pderivFrac_neg]
        field_simp [hPhi0]; linear_combination -pderivFrac 0 d.Phi * hD_d4 + pderivFrac 4 d.Phi * hD_d0
      have hneg0 : -pderivFrac 4 d.Phi / pderivFrac 0 d.Phi =
          d.omega0 0 0 + d.omega0 1 0 * toRat (X 0) + d.omega0 2 0 * toRat (X 0) ^ 2 :=
        d.neg_pderivFrac_Phi_div_zero hirr hvars 0
      rw [hneg0] at hD_rat
      have hx0_d : ∀ s ∈ ({4, 5} : Finset (Fin 8)), pderivFrac s (toRat (X (0 : Fin 8) : MvPolynomial (Fin 8) K)) = 0 := fun s hs ↦ by
        rw [pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (by simp at hs; rcases hs with rfl | rfl <;> decide), toRat_zero]
      have hquad :
          (f * pderivFrac 4 (d.omega0 0 0) + s5 f * pderivFrac 5 (d.omega0 0 0) + pderivFrac 4 f * d.omega0 0 0) +
          (f * pderivFrac 4 (d.omega0 1 0) + s5 f * pderivFrac 5 (d.omega0 1 0) + pderivFrac 4 f * d.omega0 1 0) * toRat (X 0) +
          (f * pderivFrac 4 (d.omega0 2 0) + s5 f * pderivFrac 5 (d.omega0 2 0) + pderivFrac 4 f * d.omega0 2 0) * toRat (X 0) ^ 2 = 0 := by
        simp only [pderivFrac_add, pderivFrac_mul, sq, hx0_d 4 (by decide), hx0_d 5 (by decide), mul_zero, add_zero] at hD_rat
        linear_combination hD_rat
      have hfree0 : ∀ r' : Fin 3,
          pderivFrac 0 (f * pderivFrac 4 (d.omega0 r' 0) + s5 f * pderivFrac 5 (d.omega0 r' 0) + pderivFrac 4 f * d.omega0 r' 0) = 0 := fun r' ↦ by
        have h0m : pderivFrac 0 (d.omega0 r' 0) = 0 := omega0_pderivFrac_eq_zero d hirr hvars r' 0 (by decide)
        have h04 : pderivFrac 0 (pderivFrac 4 (d.omega0 r' 0)) = 0 := by rw [pderivFrac_comm 0 4, h0m, pderivFrac_zero]
        have h05 : pderivFrac 0 (pderivFrac 5 (d.omega0 r' 0)) = 0 := by rw [pderivFrac_comm 0 5, h0m, pderivFrac_zero]
        have hf40 : pderivFrac 0 (pderivFrac 4 f) = 0 := by rw [pderivFrac_comm 0 4, hf_v 0 (by decide), pderivFrac_zero]
        simp only [pderivFrac_add, pderivFrac_mul, hf_v 0 (by decide), hs5_0, hf40, h0m, h04, h05,
          zero_mul, mul_zero, add_zero]
      obtain ⟨h0, h1, h2⟩ := poly_deg2_eq_zero_of_pderivFrac 0 (hfree0 0) (hfree0 1) (hfree0 2) hquad
      rw [pderivFrac_mul, pderivFrac_mul, hf_v 5 (by decide), mul_zero, add_zero]
      fin_cases r
      · change f * (pderivFrac 4 (d.omega0 0 0) * f + d.omega0 0 0 * pderivFrac 4 f) +
            s5 f * (pderivFrac 5 (d.omega0 0 0) * f) = 0; linear_combination f * h0
      · change f * (pderivFrac 4 (d.omega0 1 0) * f + d.omega0 1 0 * pderivFrac 4 f) +
            s5 f * (pderivFrac 5 (d.omega0 1 0) * f) = 0; linear_combination f * h1
      · change f * (pderivFrac 4 (d.omega0 2 0) * f + d.omega0 2 0 * pderivFrac 4 f) +
            s5 f * (pderivFrac 5 (d.omega0 2 0) * f) = 0; linear_combination f * h2
    have hD_inv : f * pderivFrac 4 p0 - s5 f * s5 (pderivFrac 4 p0) = 0 := by
      have hp05_ne : p0 - s5 p0 ≠ 0 := fun h0 ↦ by
        have h := congrArg (pderivFrac 4) h0; rw [pderivFrac_sub, pderivFrac_zero, pderivFrac_ratPerm2] at h
        have hs : (Equiv.swap (4 : Fin 8) 5).symm 4 = 5 := by decide
        rw [hs, hp0_v 5 (by decide), map_zero, sub_zero] at h; exact hp0'_ne h
      have hstep : ∀ (a c : K), c ≠ 0 →
          f * pderivFrac 4 ((algebraMap K _ a - algebraMap K _ c * s6 p0) / (p0 - s5 p0)) +
          s5 f * pderivFrac 5 ((algebraMap K _ a - algebraMap K _ c * s6 p0) / (p0 - s5 p0)) = 0 →
          f * pderivFrac 4 p0 - s5 f * s5 (pderivFrac 4 p0) = 0 := by
        intro a c hc hD
        have h64 : pderivFrac 4 (s6 p0) = 0 := by
          rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 6).symm 4 = 6 := by decide
          rw [this, hp0_v 6 (by decide), map_zero]
        have h65 : pderivFrac 5 (s6 p0) = 0 := by
          rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 6).symm 5 = 5 := by decide
          rw [this, hp0_v 5 (by decide), map_zero]
        have h54 : pderivFrac 4 (s5 p0) = 0 := by
          rw [pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 5).symm 4 = 5 := by decide
          rw [this, hp0_v 5 (by decide), map_zero]
        have h55 : pderivFrac 5 (s5 p0) = s5 (pderivFrac 4 p0) := by rw [pderivFrac_ratPerm2]; rfl
        simp only [pderivFrac_div, pderivFrac_sub, pderivFrac_mul, pderivFrac_C, h64, h65, h54, h55,
          hp0_v 5 (by decide), zero_mul, mul_zero, add_zero, sub_zero, zero_sub] at hD
        have hnum : -(algebraMap K _ a - algebraMap K _ c * s6 p0) * (f * pderivFrac 4 p0 - s5 f * s5 (pderivFrac 4 p0)) = 0 := by
          field_simp [hp05_ne] at hD; linear_combination hD
        have hne : algebraMap K (RatF (Fin 8) K) a - algebraMap K (RatF (Fin 8) K) c * s6 p0 ≠ 0 := by
          intro h0; have h6 := congrArg (pderivFrac 6) h0
          rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, pderivFrac_C, pderivFrac_zero,
            show pderivFrac 6 (s6 p0) = s6 (pderivFrac 4 p0) from by rw [pderivFrac_ratPerm2]; rfl,
            zero_mul, zero_add, zero_sub, neg_eq_zero] at h6
          exact hp0'_ne (s6.injective (((mul_eq_zero.mp h6).resolve_left ((map_ne_zero _).mpr hc)).trans (map_zero s6).symm))
        exact (mul_eq_zero.mp hnum).resolve_left (neg_ne_zero.mpr hne)
      rcases hc12_ne with hc1 | hc2
      · exact hstep a1 c1 hc1 (by rw [← hom10]; exact hD_om0f r₁)
      · exact hstep a2 c2 hc2 (by rw [← hom20]; exact hD_om0f r₂)
    obtain ⟨κ, hκ⟩ := exists_const_all2 (f := f * pderivFrac 4 p0) fun j ↦ by
      by_cases hj4 : j = 4
      · subst hj4; have h := congrArg (pderivFrac 4) hD_inv
        rw [pderivFrac_sub, pderivFrac_zero] at h
        have h54 : pderivFrac 4 (s5 f * s5 (pderivFrac 4 p0)) = 0 := by
          rw [← map_mul, pderivFrac_ratPerm2]; have : (Equiv.swap (4 : Fin 8) 5).symm 4 = 5 := by decide
          rw [this, pderivFrac_mul, hf_v 5 (by decide), pderivFrac_comm 5 4, hp0_v 5 (by decide),
            pderivFrac_zero, zero_mul, mul_zero, add_zero, map_zero]
        rw [h54, sub_zero] at h; exact h
      · simp only [pderivFrac_mul, hf_v j hj4, pderivFrac_comm j 4, hp0_v j hj4, pderivFrac_zero,
          zero_mul, mul_zero, add_zero]
    exact ⟨κ, fun h0 ↦ mul_ne_zero hf_ne hp0'_ne (by rw [hκ, h0, map_zero]), hκ⟩
  obtain ⟨κ, hκ_ne, hfp0'_κ⟩ := hfp0'_const
  -- Step 6: `not_simple_root_rat_log` + `poly_deg2_no_simple_root` ⇒ `p0 = mobRat μ (toRat (X 4))` with `gdet μ ≠ 0`!
  have hp0_mob : ∃ μ : K × K × K × K, gdet μ ≠ 0 ∧ p0 = mobRat μ (toRat (X 4)) := by
    have hns : ∀ r : K, (Polynomial.X - Polynomial.C r) ∣ fp → (Polynomial.X - Polynomial.C r) ^ 2 ∣ fp := fun r hd1 ↦ by
      by_contra hnd2
      exact not_simple_root_rat_log hκ_ne hd1 hnd2 hp0_v (hf_fp ▸ hfp0'_κ)
    rcases poly_deg2_no_simple_root hfp_ne hfp_deg hns with ⟨c0, hc0, hfp_eq⟩ | ⟨c0, r, hc0, hfp_eq⟩
    · -- `f = C c0` ⇒ `p0' = κ / c0` ⇒ `p0 = (κ / c0) * X 4 + β`!
      have hp0' : pderivFrac 4 p0 = algebraMap K (RatF (Fin 8) K) (κ / c0) := by
        rw [hfp_eq, Polynomial.aeval_C] at hf_fp
        have hc0_r : algebraMap K (RatF (Fin 8) K) c0 ≠ 0 := (map_ne_zero _).mpr hc0
        have hf_c : f = algebraMap K (RatF (Fin 8) K) c0 := hf_fp
        rw [hf_c] at hfp0'_κ; rw [map_div₀]; field_simp [hc0_r]; linear_combination hfp0'_κ
      obtain ⟨β, hβ⟩ := exists_const_all2 (f := p0 - algebraMap K (RatF (Fin 8) K) (κ / c0) * toRat (X 4)) fun j ↦ by
        by_cases hj : j = 4
        · subst hj; rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, hp0', pderivFrac_toRat, pderiv_X,
            Pi.single_eq_same, toRat_one]; ring
        · rw [pderivFrac_sub, pderivFrac_mul, pderivFrac_C, hp0_v j hj, pderivFrac_toRat, pderiv_X,
            Pi.single_eq_of_ne (Ne.symm hj), toRat_zero]; ring
      refine ⟨(κ / c0, β, 0, 1), by simp [gdet, div_ne_zero hκ_ne hc0], ?_⟩
      simp only [mobRat, map_zero, map_one, zero_mul, zero_add, div_one]; linear_combination hβ
    · -- `f = C c0 * (X 4 - r)^2` ⇒ `p0' = (κ / c0) / (X 4 - r)^2` ⇒ `p0 = -(κ / c0) / (X 4 - r) + β`!
      have hX4r_ne : toRat (X (4 : Fin 8) : MvPolynomial (Fin 8) K) - algebraMap K (RatF (Fin 8) K) r ≠ 0 := by
        intro h0; have hp : (X 4 : MvPolynomial (Fin 8) K) = C r := toRat_injective (sub_eq_zero.mp h0)
        have e1 := congrArg (MvPolynomial.eval (Function.update (fun _ : Fin 8 ↦ (0 : K)) 4 1)) hp
        have e0 := congrArg (MvPolynomial.eval (fun _ : Fin 8 ↦ (0 : K))) hp
        simp at e1 e0; exact one_ne_zero (e1.trans e0.symm)
      have hp0' : pderivFrac 4 p0 = algebraMap K (RatF (Fin 8) K) (κ / c0) /
          (toRat (X 4) - algebraMap K (RatF (Fin 8) K) r) ^ 2 := by
        rw [hfp_eq] at hf_fp
        simp only [map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X] at hf_fp
        change f = algebraMap K (RatF (Fin 8) K) c0 * (toRat (X 4) - algebraMap K (RatF (Fin 8) K) r) ^ 2 at hf_fp
        rw [hf_fp] at hfp0'_κ
        have hc0_r : algebraMap K (RatF (Fin 8) K) c0 ≠ 0 := (map_ne_zero _).mpr hc0
        rw [map_div₀]; field_simp [hc0_r, hX4r_ne]; linear_combination hfp0'_κ
      obtain ⟨β, hβ⟩ := exists_const_all2
          (f := p0 + algebraMap K (RatF (Fin 8) K) (κ / c0) / (toRat (X 4) - algebraMap K (RatF (Fin 8) K) r)) fun j ↦ by
        by_cases hj : j = 4
        · subst hj
          rw [pderivFrac_add, pderivFrac_div, pderivFrac_C, pderivFrac_sub, pderivFrac_C,
            pderivFrac_toRat, pderiv_X, Pi.single_eq_same, toRat_one, hp0']
          field_simp [hX4r_ne]; ring
        · rw [pderivFrac_add, pderivFrac_div, pderivFrac_C, pderivFrac_sub, pderivFrac_C,
            pderivFrac_toRat, pderiv_X, Pi.single_eq_of_ne (Ne.symm hj), toRat_zero, hp0_v j hj]; ring
      refine ⟨(β, -(β * r + κ / c0), 1, -r), ?_, ?_⟩
      · simp only [gdet]; have : β * -r - -(β * r + κ / c0) * 1 = κ / c0 := by ring
        rw [this]; exact div_ne_zero hκ_ne hc0
      · simp only [mobRat, map_neg, map_add, map_mul, map_one, one_mul]
        have hden : toRat (X (4 : Fin 8) : MvPolynomial (Fin 8) K) + -algebraMap K (RatF (Fin 8) K) r ≠ 0 := by
          simpa [sub_eq_add_neg] using hX4r_ne
        field_simp [hden, hX4r_ne] at hβ ⊢; linear_combination hβ
  obtain ⟨μ, hμ_det, hp0_μ⟩ := hp0_mob
  -- Step 7: Extract the 3 matching PDEs on the ODD side (`d.Psi`) from `w`, `V0`, `V1` in `hw_up, hV0_up, hV1_up`!
  -- Define `R_u(k) := evenJac d (4+u) (1 + starSlot u k) / evenJac d (4+u) 7`!
  -- Wait: on upper cube `4+u`, `evenJac d (4+u) j = pderivFrac j (oddCubeFun d (4+u))`, and `oddCubeFun d (4+u) = ratPerm2 (upPerm u) d.Psi`!
  -- Let's define `upPerm u : Fin 8 ≃ Fin 8` matching `oddCubeMap (4+u)` on `oddSlots` (`1,2,3 ↦ 1 + starSlot u 0..2`, `7 ↦ 7`)!
  let upPermFun : Fin 4 → Fin 8 → Fin 8 :=
    ![![0, 1, 2, 3, 4, 5, 6, 7],
      ![0, 1, 4, 5, 2, 3, 6, 7],
      ![0, 2, 4, 6, 1, 3, 5, 7],
      ![0, 3, 5, 6, 1, 2, 4, 7]]
  let upPermInvFun : Fin 4 → Fin 8 → Fin 8 :=
    ![![0, 1, 2, 3, 4, 5, 6, 7],
      ![0, 1, 4, 5, 2, 3, 6, 7],
      ![0, 4, 1, 5, 2, 6, 3, 7],
      ![0, 4, 5, 1, 6, 2, 3, 7]]
  let upPerm (u : Fin 4) : Fin 8 ≃ Fin 8 :=
    { toFun := upPermFun u, invFun := upPermInvFun u,
      left_inv := by intro x; fin_cases u <;> fin_cases x <;> rfl,
      right_inv := by intro x; fin_cases u <;> fin_cases x <;> rfl }
  have hup_ratio : ∀ (u : Fin 4) (k : Fin 3),
      evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
        evenJac d ⟨4 + u.val, by omega⟩ 7 =
      ratPerm2 (upPerm u) (pderivFrac ⟨1 + k.val, by omega⟩ d.Psi / pderivFrac 7 d.Psi) := by
    intro u k
    have hfun : evenCubeFun d ⟨4 + u.val, by omega⟩ = ratPerm2 (upPerm u) d.Psi := by
      simp only [evenCubeFun, show ¬ (4 + u.val < 4) by omega, ↓reduceIte, ParityPencilData.Psi, map_div₀, ratPerm2_toRat]
      have hmap : ∀ (u0 : Fin 4) (s : Fin 8), s ∈ oddSlots → evenCubeMap ⟨4 + u0.val, by omega⟩ s = upPerm u0 s := by
        intro u0 s hs
        have hso : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 7 := by simp [oddSlots] at hs; exact hs
        rcases hso with rfl | rfl | rfl | rfl <;> fin_cases u0 <;> rfl
      have hcongr : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ oddSlots →
          rename (evenCubeMap ⟨4 + u.val, by omega⟩) Q = rename (upPerm u) Q := fun Q hQ ↦ by
        rw [rename_eq_aeval, rename_eq_aeval]; refine aeval_congr_vars fun s hs ↦ ?_
        exact congrArg MvPolynomial.X (hmap u s (hQ hs))
      rw [hcongr d.D d.hD_vars, hcongr d.C_p d.hC_vars]
    have hej : ∀ j : Fin 8, evenJac d ⟨4 + u.val, by omega⟩ j = pderivFrac j (evenCubeFun d ⟨4 + u.val, by omega⟩) :=
      fun _ ↦ rfl
    rw [hej, hej, hfun, pderivFrac_ratPerm2, pderivFrac_ratPerm2, map_div₀]
    have hinv1 : (upPerm u).symm ⟨1 + (starSlot u k).val, by omega⟩ = ⟨1 + k.val, by omega⟩ :=
      (Equiv.symm_apply_eq (upPerm u)).mpr (by
        change ⟨1 + (starSlot u k).val, _⟩ = upPermFun u ⟨1 + k.val, _⟩
        fin_cases u <;> fin_cases k <;> rfl)
    have hinv7 : (upPerm u).symm 7 = 7 :=
      (Equiv.symm_apply_eq (upPerm u)).mpr (by
        change (7 : Fin 8) = upPermFun u 7
        fin_cases u <;> rfl)
    rw [hinv1, hinv7]
  -- Define `R_odd k := pderivFrac (1 + k) d.Psi / pderivFrac 7 d.Psi` (vars in `oddSlots = {1, 2, 3, 7}`)!
  let Rodd (k : Fin 3) : RatF (Fin 8) K := pderivFrac ⟨1 + k.val, by omega⟩ d.Psi / pderivFrac 7 d.Psi
  have hRodd_even : ∀ (k : Fin 3) (j : Fin 8), j ∈ evenSlots → pderivFrac j (Rodd k) = 0 := fun k j hj ↦ by
    simp only [Rodd, pderivFrac_div, pderivFrac_comm j, d.pderivFrac_Psi_eq_zero_of_even hj,
      pderivFrac_zero, zero_mul, mul_zero, sub_self, zero_div]
  let fs (s : Fin 8) : RatF (Fin 8) K := ratPerm2 (Equiv.swap 4 s) f
  let ps (s : Fin 8) : RatF (Fin 8) K := ratPerm2 (Equiv.swap 4 s) p0
  have hfs_ne : ∀ s : Fin 8, fs s ≠ 0 := fun s ↦ (map_ne_zero _).mpr hf_ne
  -- Plug `w` (`w = c_w * (fe 0, fe 1, fe 2, 0, 0, 0)`) into `hw_up`:
  have hw_eq_fe : ∀ m : Fin 3, w ⟨m.val, by omega⟩ = (w 0 / fe 0) * fe ⟨m.val, by omega⟩ := by
    intro m; fin_cases m
    · exact (div_mul_cancel₀ (w 0) (hfe_ne 0)).symm
    · have r0 := hw_rat1 0; change w 1 / w 0 = ratPerm2 (loPerm2 0) R1 at r0
      rw [hR1_f, map_div₀, hfe_lo0 0, hfe_lo1 0] at r0
      change w 1 / w 0 = fe 1 / fe 0 at r0
      change w 1 = (w 0 / fe 0) * fe 1
      rw [div_mul_eq_mul_div, eq_div_iff (hfe_ne 0)]
      rw [div_eq_div_iff hw012_ne.1 (hfe_ne 0)] at r0; linear_combination r0
    · have r1 := hw_rat1 1; change w 2 / w 0 = ratPerm2 (loPerm2 1) R1 at r1
      rw [hR1_f, map_div₀, hfe_lo0 1, hfe_lo1 1] at r1
      change w 2 / w 0 = fe 2 / fe 0 at r1
      change w 2 = (w 0 / fe 0) * fe 2
      rw [div_mul_eq_mul_div, eq_div_iff (hfe_ne 0)]
      rw [div_eq_div_iff hw012_ne.1 (hfe_ne 0)] at r1; linear_combination r1
  have hodd_pde12 :
      (∀ j ∈ ({1, 2, 3} : Finset (Fin 8)), pderivFrac j (Rodd 0 * fs 1) = 0) ∧
      Rodd 1 * fs 2 + Rodd 2 * fs 3 = 0 := by
    have hup_w : ∀ u : Fin 4,
        ∑ k : Fin 3, ratPerm2 (upPerm u) (Rodd k) * w (starSlot u k) =
        ∑ k : Fin 3, ratPerm2 (upPerm 0) (Rodd k) * w (starSlot 0 k) := fun u ↦ by
      have h := hw_up u
      have h0 : ∀ k : Fin 3, evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ / evenJac d 4 7 =
          ratPerm2 (upPerm 0) (Rodd k) := fun k ↦ hup_ratio 0 k
      simp only [hup_ratio, h0] at h; exact h
    have hu0 : upPerm 0 = Equiv.refl (Fin 8) := by ext x; fin_cases x <;> rfl
    have hfe012 : fe 0 = fs 1 ∧ fe 1 = fs 2 ∧ fe 2 = fs 3 := ⟨rfl, rfl, rfl⟩
    have hcw_ne : w 0 / fe 0 ≠ 0 := div_ne_zero hw012_ne.1 (hfe_ne 0)
    have hstar : ∀ (u : Fin 3),
        ratPerm2 (upPerm ⟨1 + u.val, by omega⟩) (Rodd 0) * fe ⟨u.val, by omega⟩ =
        Rodd 0 * fs 1 + Rodd 1 * fs 2 + Rodd 2 * fs 3 := by
      intro u
      have h := hup_w ⟨1 + u.val, by omega⟩
      simp only [Fin.sum_univ_three, hu0, ratPerm2_refl] at h
      have h1 : ∀ (x y : RatF (Fin 8) K), (w 0 / fe 0) * x = (w 0 / fe 0) * y → x = y :=
        fun x y hxy ↦ mul_left_cancel₀ hcw_ne hxy
      have hw1' : w 1 = (w 0 / fe 0) * fe 1 := hw_eq_fe 1
      have hw2' : w 2 = (w 0 / fe 0) * fe 2 := hw_eq_fe 2
      have hmul0 : (w 0 / fe 0) * fs 1 = w 0 := div_mul_cancel₀ (w 0) (hfe_ne 0)
      have hmul0' : (w 0 / fs 1) * fs 1 = w 0 := hfe012.1 ▸ hmul0
      apply h1
      fin_cases u
      · change (w 0 / fe 0) * (ratPerm2 (upPerm 1) (Rodd 0) * fe 0) = _
        have h' : ratPerm2 (upPerm 1) (Rodd 0) * w 0 + ratPerm2 (upPerm 1) (Rodd 1) * w 3 + ratPerm2 (upPerm 1) (Rodd 2) * w 4 =
            Rodd 0 * w 0 + Rodd 1 * w 1 + Rodd 2 * w 2 := h
        simp only [hw345.1, hw345.2.1, mul_zero, add_zero, hw1', hw2', hfe012.1, hfe012.2.1, hfe012.2.2] at h' ⊢
        linear_combination h' + (ratPerm2 (upPerm 1) (Rodd 0) - Rodd 0) * hmul0'
      · change (w 0 / fe 0) * (ratPerm2 (upPerm 2) (Rodd 0) * fe 1) = _
        have h' : ratPerm2 (upPerm 2) (Rodd 0) * w 1 + ratPerm2 (upPerm 2) (Rodd 1) * w 3 + ratPerm2 (upPerm 2) (Rodd 2) * w 5 =
            Rodd 0 * w 0 + Rodd 1 * w 1 + Rodd 2 * w 2 := h
        simp only [hw345.1, hw345.2.2, mul_zero, add_zero, hw1', hw2', hfe012.1, hfe012.2.1, hfe012.2.2] at h' ⊢
        linear_combination h' - Rodd 0 * hmul0'
      · change (w 0 / fe 0) * (ratPerm2 (upPerm 3) (Rodd 0) * fe 2) = _
        have h' : ratPerm2 (upPerm 3) (Rodd 0) * w 2 + ratPerm2 (upPerm 3) (Rodd 1) * w 4 + ratPerm2 (upPerm 3) (Rodd 2) * w 5 =
            Rodd 0 * w 0 + Rodd 1 * w 1 + Rodd 2 * w 2 := h
        simp only [hw345.2.1, hw345.2.2, mul_zero, add_zero, hw1', hw2', hfe012.1, hfe012.2.1, hfe012.2.2] at h' ⊢
        linear_combination h' - Rodd 0 * hmul0'
    -- Note `ratPerm2 (upPerm 1) (Rodd 0 * fs 1) = ratPerm2 (upPerm 2) (Rodd 0 * fs 1) = ratPerm2 (upPerm 3) (Rodd 0 * fs 1)`!
    have hfs_up : ∀ (u : Fin 4), ratPerm2 (upPerm u) (fs 1) = fe (starSlot u 0) := fun u ↦ by
      simp only [fs, fe, ratPerm2_comp]
      refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hf_v j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
      intro j hj; have h4 := mem_singleton.mp hj; subst h4; fin_cases u <;> rfl
    have h12 : ratPerm2 (upPerm 1) (Rodd 0 * fs 1) = ratPerm2 (upPerm 2) (Rodd 0 * fs 1) := by
      simp only [map_mul, hfs_up]; exact (hstar 0).trans (hstar 1).symm
    have h13 : ratPerm2 (upPerm 1) (Rodd 0 * fs 1) = ratPerm2 (upPerm 3) (Rodd 0 * fs 1) := by
      simp only [map_mul, hfs_up]; exact (hstar 0).trans (hstar 2).symm
    have hR0f_even : ∀ j ∈ evenSlots, pderivFrac j (Rodd 0 * fs 1) = 0 := fun j hj ↦ by
      have hj1 : j ≠ 1 := fun h ↦ absurd (h ▸ hj) (by decide)
      have hfs1 : pderivFrac j (fs 1) = 0 := by
        simp only [fs, pderivFrac_ratPerm2]
        have hne4 : (Equiv.swap (4 : Fin 8) 1).symm j ≠ 4 := fun h ↦ hj1 (by
          have := congrArg (Equiv.swap (4 : Fin 8) 1) h; simpa using this)
        rw [hf_v _ hne4, map_zero]
      rw [pderivFrac_mul, hRodd_even 0 j hj, hfs1, zero_mul, mul_zero, add_zero]
    -- `upPerm 1` maps `{1,2,3} ↦ {1,4,5}`; `upPerm 2` maps `{1,2,3} ↦ {2,4,6}`; `upPerm 3` maps `{1,2,3} ↦ {3,5,6}`!
    have hd1 : pderivFrac 1 (Rodd 0 * fs 1) = 0 := by
      have h := congrArg (pderivFrac 1) h12; rw [pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
      have s1 : (upPerm 1).symm 1 = 1 := by decide
      have s2 : (upPerm 2).symm 1 = 4 := by decide
      rw [s1, s2, hR0f_even 4 (by decide), map_zero] at h
      exact (ratPerm2 (upPerm 1)).injective (h.trans (map_zero _).symm)
    have hd2 : pderivFrac 2 (Rodd 0 * fs 1) = 0 := by
      have h := congrArg (pderivFrac 4) h13; rw [pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
      have s1 : (upPerm 1).symm 4 = 2 := by decide
      have s3 : (upPerm 3).symm 4 = 6 := by decide
      rw [s1, s3, hR0f_even 6 (by decide), map_zero] at h
      exact (ratPerm2 (upPerm 1)).injective (h.trans (map_zero _).symm)
    have hd3 : pderivFrac 3 (Rodd 0 * fs 1) = 0 := by
      have h := congrArg (pderivFrac 5) h12; rw [pderivFrac_ratPerm2, pderivFrac_ratPerm2] at h
      have s1 : (upPerm 1).symm 5 = 3 := by decide
      have s2 : (upPerm 2).symm 5 = 6 := by decide
      rw [s1, s2, hR0f_even 6 (by decide), map_zero] at h
      exact (ratPerm2 (upPerm 1)).injective (h.trans (map_zero _).symm)
    have hall : ∀ j ∈ ({1, 2, 3} : Finset (Fin 8)), pderivFrac j (Rodd 0 * fs 1) = 0 := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact hd1
      · exact hd2
      · exact hd3
    -- Since `Rodd 0 * fs 1` depends ONLY on `X 7`, `upPerm 1` fixes it (`upPerm 1 7 = 7`)!
    have hfix1 : ratPerm2 (upPerm 1) (Rodd 0 * fs 1) = Rodd 0 * fs 1 := by
      refine (ratPerm2_congr_pderiv (S := {7}) ?_ (τ := Equiv.refl (Fin 8)) (fun j hj ↦ by
        have h7 := mem_singleton.mp hj; subst h7; rfl)).trans (ratPerm2_refl _)
      intro j hj
      by_cases hje : j ∈ evenSlots
      · exact hR0f_even j hje
      · exact hall j (by fin_cases j <;> simp_all [evenSlots])
    have h0 : ratPerm2 (upPerm 1) (Rodd 0) * fe 0 = Rodd 0 * fs 1 + Rodd 1 * fs 2 + Rodd 2 * fs 3 := hstar 0
    rw [show ratPerm2 (upPerm 1) (Rodd 0) * fe 0 = ratPerm2 (upPerm 1) (Rodd 0 * fs 1) by
      rw [map_mul, hfs_up 1]; rfl, hfix1] at h0
    exact ⟨hall, by linear_combination -h0⟩
  -- Plug `Va` (`Va m = fe m * ps (1 + m)`) into the upper-cube equation to get odd PDE 3!
  have hodd_pde3 : ∀ j ∈ ({1, 2, 3} : Finset (Fin 8)),
      pderivFrac j ((ps 2 - ps 3) * fs 2 * Rodd 1 + ps 1 * fs 1 * Rodd 0) = 0 := by
    -- Pick `V_main := V0` (if `p 0 = p0`) or `V1` (if `p 1 = p0`), shift by `w` so `Va m = fe m * ps (1 + m)` for ALL `m : Fin 6`!
    obtain ⟨V_main, hVm_up, hVm_345, hVm_012⟩ : ∃ Vm : Fin 6 → RatF (Fin 8) K,
        (∀ u : Fin 4,
          ∑ k : Fin 3, (evenJac d ⟨4 + u.val, by omega⟩ ⟨1 + (starSlot u k).val, by omega⟩ /
            evenJac d ⟨4 + u.val, by omega⟩ 7) * Vm (starSlot u k) =
          ∑ k : Fin 3, (evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ /
            evenJac d 4 7) * Vm (starSlot 0 k)) ∧
        (Vm 3 = fe 3 * ps 4 ∧ Vm 4 = fe 4 * ps 5 ∧ Vm 5 = fe 5 * ps 6) ∧
        (Vm 0 / fe 0 - Vm 1 / fe 1 = ps 1 - ps 2 ∧ Vm 0 / fe 0 - Vm 2 / fe 2 = ps 1 - ps 3) := by
      have hlo_inv1 : ∀ (i : Fin 2) (ℓ : Fin 4),
          ratPerm2 (loPerm2 ℓ) (invQ1 i) = fe (edgeSlot ℓ 2) * ratPerm2 (Equiv.swap 4 ⟨1 + (edgeSlot ℓ 2).val, by omega⟩) (p i) := fun i ℓ ↦ by
        rw [hinvQ1_p i, map_mul]
        change ratPerm2 (loPerm2 ℓ) (ratPerm2 (Equiv.swap 4 (ParityPencilData.evenSlot3 2)) f) *
          ratPerm2 (loPerm2 ℓ) (ratPerm2 (Equiv.swap 4 6) (p i)) = _
        rw [hfe_lo ℓ 2, ratPerm2_comp]
        congr 1
        refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hp_v i j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
        intro j hj; have h4 := mem_singleton.mp hj; subst h4; fin_cases ℓ <;> rfl
      have hlo_inv0 : ∀ (i : Fin 2) (ℓ : Fin 4),
          ratPerm2 (loPerm2 ℓ) (invQ0 i) =
            ratPerm2 (Equiv.swap 4 ⟨1 + (edgeSlot ℓ 0).val, by omega⟩) (p i) -
            ratPerm2 (Equiv.swap 4 ⟨1 + (edgeSlot ℓ 1).val, by omega⟩) (p i) := fun i ℓ ↦ by
        rw [hinvQ0_p i, map_sub, ratPerm2_comp]
        congr 1
        · refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hp_v i j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
          intro j hj; have h4 := mem_singleton.mp hj; subst h4; fin_cases ℓ <;> rfl
        · refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hp_v i j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
          intro j hj; have h4 := mem_singleton.mp hj; subst h4; fin_cases ℓ <;> rfl
      rcases hp_cases with ⟨hp0_e, _⟩ | ⟨hp1_e, _⟩
      · refine ⟨V0, hV0_up, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · have h := (hQ_inv_eq 0 0).2; simp only [↓reduceIte, hlo_inv1, hp0_e] at h; exact h
          · have h := (hQ_inv_eq 1 0).2; simp only [↓reduceIte, hlo_inv1, hp0_e] at h; exact h
          · have h := (hQ_inv_eq 2 0).2; simp only [↓reduceIte, hlo_inv1, hp0_e] at h; exact h
        · refine ⟨?_, ?_⟩
          · have h := (hQ_inv_eq 0 0).1; simp only [↓reduceIte, hlo_inv0, hp0_e] at h; exact h
          · have h := (hQ_inv_eq 1 0).1; simp only [↓reduceIte, hlo_inv0, hp0_e] at h; exact h
      · refine ⟨V1, hV1_up, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · have h := (hQ_inv_eq 0 1).2; simp only [fin2_one_eq_zero_iff, ↓reduceIte, hlo_inv1, hp1_e] at h; exact h
          · have h := (hQ_inv_eq 1 1).2; simp only [fin2_one_eq_zero_iff, ↓reduceIte, hlo_inv1, hp1_e] at h; exact h
          · have h := (hQ_inv_eq 2 1).2; simp only [fin2_one_eq_zero_iff, ↓reduceIte, hlo_inv1, hp1_e] at h; exact h
        · refine ⟨?_, ?_⟩
          · have h := (hQ_inv_eq 0 1).1; simp only [fin2_one_eq_zero_iff, ↓reduceIte, hlo_inv0, hp1_e] at h; exact h
          · have h := (hQ_inv_eq 1 1).1; simp only [fin2_one_eq_zero_iff, ↓reduceIte, hlo_inv0, hp1_e] at h; exact h
    let cshift : RatF (Fin 8) K := (ps 1 - V_main 0 / fe 0) * (fe 0 / w 0)
    let Va : Fin 6 → RatF (Fin 8) K := fun m ↦ V_main m + cshift * w m
    have hVa_eq : ∀ m : Fin 6, Va m = fe m * ps ⟨1 + m.val, by omega⟩ := fun m ↦ by
      fin_cases m
      · change V_main 0 + cshift * w 0 = fe 0 * ps 1
        simp only [cshift]; field_simp [hfe_ne 0, hw012_ne.1]; ring
      · change V_main 1 + cshift * w 1 = fe 1 * ps 2
        have hw1' : w 1 = (w 0 / fe 0) * fe 1 := hw_eq_fe 1
        simp only [cshift, hw1']
        have h := hVm_012.1
        rw [div_sub_div _ _ (hfe_ne 0) (hfe_ne 1), div_eq_iff (mul_ne_zero (hfe_ne 0) (hfe_ne 1))] at h
        field_simp [hfe_ne 0, hw012_ne.1]
        linear_combination -h
      · change V_main 2 + cshift * w 2 = fe 2 * ps 3
        have hw2' : w 2 = (w 0 / fe 0) * fe 2 := hw_eq_fe 2
        simp only [cshift, hw2']
        have h := hVm_012.2
        rw [div_sub_div _ _ (hfe_ne 0) (hfe_ne 2), div_eq_iff (mul_ne_zero (hfe_ne 0) (hfe_ne 2))] at h
        field_simp [hfe_ne 0, hw012_ne.1]
        linear_combination -h
      · change V_main 3 + cshift * w 3 = fe 3 * ps 4
        rw [hw345.1, mul_zero, add_zero]; exact hVm_345.1
      · change V_main 4 + cshift * w 4 = fe 4 * ps 5
        rw [hw345.2.1, mul_zero, add_zero]; exact hVm_345.2.1
      · change V_main 5 + cshift * w 5 = fe 5 * ps 6
        rw [hw345.2.2, mul_zero, add_zero]; exact hVm_345.2.2
    have hVa_up : ∀ u : Fin 4,
        ∑ k : Fin 3, ratPerm2 (upPerm u) (Rodd k) * Va (starSlot u k) =
        ∑ k : Fin 3, ratPerm2 (upPerm 0) (Rodd k) * Va (starSlot 0 k) := fun u ↦ by
      have h1 := hVm_up u; have h2 := hw_up u
      have h0 : ∀ k : Fin 3, evenJac d 4 ⟨1 + (starSlot 0 k).val, by omega⟩ / evenJac d 4 7 =
          ratPerm2 (upPerm 0) (Rodd k) := fun k ↦ hup_ratio 0 k
      simp only [hup_ratio, h0] at h1 h2
      simp only [Va, mul_add, Finset.sum_add_distrib]
      have hmul : ∀ u' : Fin 4,
          ∑ k : Fin 3, ratPerm2 (upPerm u') (Rodd k) * (cshift * w (starSlot u' k)) =
          cshift * ∑ k : Fin 3, ratPerm2 (upPerm u') (Rodd k) * w (starSlot u' k) := fun u' ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul u, hmul 0, h1, h2]
    -- Rewrite `∑ k, upPerm u (Rodd k) * Va (starSlot u k)` as `upPerm u (T_odd)` where
    -- `T_odd := (ps 2 - ps 3) * fs 2 * Rodd 1 + ps 1 * fs 1 * Rodd 0`!
    let Todd : RatF (Fin 8) K := (ps 2 - ps 3) * fs 2 * Rodd 1 + ps 1 * fs 1 * Rodd 0
    have hVa_Todd : ∀ u : Fin 4,
        ∑ k : Fin 3, ratPerm2 (upPerm u) (Rodd k) * Va (starSlot u k) = ratPerm2 (upPerm u) Todd := by
      intro u
      have hfs_u : ∀ k : Fin 3, ratPerm2 (upPerm u) (fs ⟨1 + k.val, by omega⟩) = fe (starSlot u k) := fun k ↦ by
        simp only [fs, fe, ratPerm2_comp]
        refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hf_v j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
        intro j hj; have h4 := mem_singleton.mp hj; subst h4; fin_cases u <;> fin_cases k <;> rfl
      have hps_u : ∀ k : Fin 3, ratPerm2 (upPerm u) (ps ⟨1 + k.val, by omega⟩) = ps ⟨1 + (starSlot u k).val, by omega⟩ := fun k ↦ by
        simp only [ps, ratPerm2_comp]
        refine ratPerm2_congr_pderiv (S := {4}) (fun j hj ↦ hp0_v j (fun h4 ↦ hj (mem_singleton.mpr h4))) ?_
        intro j hj; have h4 := mem_singleton.mp hj; subst h4; fin_cases u <;> fin_cases k <;> rfl
      have hfs1 : ratPerm2 (upPerm u) (fs 1) = fe (starSlot u 0) := hfs_u 0
      have hfs2 : ratPerm2 (upPerm u) (fs 2) = fe (starSlot u 1) := hfs_u 1
      have hfs3 : ratPerm2 (upPerm u) (fs 3) = fe (starSlot u 2) := hfs_u 2
      have hps1 : ratPerm2 (upPerm u) (ps 1) = ps ⟨1 + (starSlot u 0).val, by omega⟩ := hps_u 0
      have hps2 : ratPerm2 (upPerm u) (ps 2) = ps ⟨1 + (starSlot u 1).val, by omega⟩ := hps_u 1
      have hps3 : ratPerm2 (upPerm u) (ps 3) = ps ⟨1 + (starSlot u 2).val, by omega⟩ := hps_u 2
      have h12_u := congrArg (ratPerm2 (upPerm u)) hodd_pde12.2
      simp only [map_add, map_mul, map_zero, hfs2, hfs3] at h12_u
      simp only [Fin.sum_univ_three, hVa_eq, Todd, map_add, map_mul, map_sub, hfs1, hfs2, hps1, hps2, hps3]
      linear_combination ps ⟨1 + (starSlot u 2).val, by omega⟩ * h12_u
    have hTodd_inv : ∀ u : Fin 4, ratPerm2 (upPerm u) Todd = Todd := fun u ↦ by
      rw [← hVa_Todd u, hVa_up u, hVa_Todd 0]
      have hu0 : upPerm 0 = Equiv.refl (Fin 8) := by ext x; fin_cases x <;> rfl
      rw [hu0]; exact ratPerm2_refl Todd
    have hTodd_even : ∀ j ∈ evenSlots, pderivFrac j Todd = 0 := fun j hj ↦ by
      have hne : ∀ s ∈ ({1, 2, 3} : Finset (Fin 8)), j ≠ s := fun s hs h ↦ absurd (h ▸ hj) (by simp at hs; rcases hs with rfl | rfl | rfl <;> decide)
      have hfs_j : ∀ s ∈ ({1, 2, 3} : Finset (Fin 8)), pderivFrac j (fs s) = 0 := fun s hs ↦ by
        simp only [fs, pderivFrac_ratPerm2]
        rw [hf_v _ (fun h ↦ hne s hs (by have := congrArg (Equiv.swap (4 : Fin 8) s) h; simpa using this)), map_zero]
      have hps_j : ∀ s ∈ ({1, 2, 3} : Finset (Fin 8)), pderivFrac j (ps s) = 0 := fun s hs ↦ by
        simp only [ps, pderivFrac_ratPerm2]
        rw [hp0_v _ (fun h ↦ hne s hs (by have := congrArg (Equiv.swap (4 : Fin 8) s) h; simpa using this)), map_zero]
      simp only [Todd, pderivFrac_add, pderivFrac_mul, pderivFrac_sub,
        hRodd_even _ j hj, hfs_j 1 (by decide), hfs_j 2 (by decide),
        hps_j 1 (by decide), hps_j 2 (by decide), hps_j 3 (by decide),
        zero_mul, mul_zero, sub_self, add_zero]
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · have h := congrArg (pderivFrac 1) (hTodd_inv 2).symm
      rw [pderivFrac_ratPerm2] at h; have s2 : (upPerm 2).symm 1 = 4 := by decide
      rw [s2, hTodd_even 4 (by decide), map_zero] at h; exact h
    · have h := congrArg (pderivFrac 2) (hTodd_inv 1).symm
      rw [pderivFrac_ratPerm2] at h; have s1 : (upPerm 1).symm 2 = 4 := by decide
      rw [s1, hTodd_even 4 (by decide), map_zero] at h; exact h
    · have h := congrArg (pderivFrac 3) (hTodd_inv 1).symm
      rw [pderivFrac_ratPerm2] at h; have s1 : (upPerm 1).symm 3 = 5 := by decide
      rw [s1, hTodd_even 5 (by decide), map_zero] at h; exact h
  refine ⟨f, p0, μ, κ, a1, c1, a2, c2, hf_ne, hf_v, fun r ↦ ?_, hμ_det, hp0_μ, hκ_ne, hfp0'_κ,
    hom12, hom22, hcomb1, hcomb2, hodd_pde12.1, hodd_pde12.2, hodd_pde3⟩
  have hr := hkill_f r
  simpa only [mulVec, dotProduct, Fin.sum_univ_three, fvec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero] using hr


end ParityRank2Case2Proof

end

end IntegrableSystems.CubeType.O2Direct
