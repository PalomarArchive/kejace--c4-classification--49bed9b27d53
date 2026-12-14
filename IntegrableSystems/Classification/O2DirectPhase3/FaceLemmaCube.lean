/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaRes
public import IntegrableSystems.Classification.O2DirectPhase3.NoE3Face

/-!
# O2 Direct-Proof Phase 3 — `FaceLemmaCube`: the two-path identity

Lemma 3 of draft 1 of the round `o2-face-lemma-exact-20261129`. On the generic 4-cube solution in
`RatF (Fin 11) K`, differentiate the vanishing of `P` on an upper cube `c` and on the upper cube
`up-4` with respect to a face coordinate `ξ` of the lower cube `123`, and eliminate the derivative
of the top vertex:

    D₄(u_c) · (A(u₄) A_{L2})² · W₁₂₃ = D_{t'}(u₄) · (A(u_c) A₁₂₃)² · W_{L2},

where `W_ℓ = lowerW ξ ℓ` (`= D_j(v_ℓ)` renamed, `lowerW_eq_rename_splitDet`).

Dependency discipline: ZERO import of `CubeTypeO2MainProof*`, `CubeTypeO2ConjS*`,
`CubeTypeO2Residual*`, or `CubeTypeO2CommonMob*`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil FirstOrderStarCycle

noncomputable section

variable {K : Type*} [Field K]

/-- The lower Wronskian in a coordinate of the lower cube is the renamed split determinant. -/
theorem lowerW_eq_rename_splitDet [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (ℓ : Fin 4) (s : Fin 8) :
    lowerW (evalP P) (faceMap ℓ s) ℓ = rename (faceMap ℓ) (splitDet P s) := by
  rw [lowerW, lowerA_eq_rename hMA, lowerB_eq_rename hMA,
    ← rename_pderiv_of_injective (faceMap_injective ℓ),
    ← rename_pderiv_of_injective (faceMap_injective ℓ), splitDet]
  simp only [map_sub, map_mul]

/-- Differentiating the vanishing of `P` on upper cube `i` in a coordinate `ξ` that enters it
only through the lower entry `k0`. -/
theorem upper_deriv_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) (i : Fin 4) (ξ : Fin 11) (k0 : Fin 3)
    (hraw : ∀ s, upperRaw i s ≠ ξ)
    (hlow : ∀ k, k ≠ k0 → ∀ s : Fin 8, s ≠ 7 → faceMap (upperLow i k) s ≠ ξ) :
    gradP P ⟨4 + i.val, by omega⟩ ⟨4 + k0.val, by omega⟩ *
        pderivFrac ξ (solCoord P ⟨11 + (upperLow i k0).val, by omega⟩) +
      gradP P ⟨4 + i.val, by omega⟩ 7 * pderivFrac ξ (solCoord P 15) = 0 := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have h0 := congrArg (pderivFrac ξ) (aeval_cubeRestrict_eq_zero hMA hGA ⟨4 + i.val, by omega⟩)
  rw [pderivFrac_aeval, pderivFrac_zero, Fin.sum_univ_eight] at h0
  have e : ∀ s : Fin 4, pderivFrac ξ
      (cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨s.val, by omega⟩) = 0 := fun s ↦ by
    rw [cubeRestrict_upper_raw, pderivFrac_X, if_neg (hraw s)]
  have el : ∀ k : Fin 3, k ≠ k0 → pderivFrac ξ
      (cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨4 + k.val, by omega⟩) = 0 := fun k hk ↦ by
    rw [cubeRestrict_upper_low]
    exact pderivFrac_solCoord_lower_eq_zero hreg ξ _ (hlow k hk)
  have ek : pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨4 + k0.val, by omega⟩) =
      pderivFrac ξ (solCoord P ⟨11 + (upperLow i k0).val, by omega⟩) := by
    rw [cubeRestrict_upper_low]
  have e7 := cubeRestrict_upper_seven P i
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2 e3
  change pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ 0) = 0 at e0
  change pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ 1) = 0 at e1
  change pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ 2) = 0 at e2
  change pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ 3) = 0 at e3
  rw [e0, e1, e2, e3, e7] at h0
  unfold gradP
  rw [← ek]
  fin_cases k0
  · have h5 := el 1 (by decide)
    have h6 := el 2 (by decide)
    change pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ 5) = 0 at h5
    change pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ 6) = 0 at h6
    rw [h5, h6] at h0
    simpa using h0
  · have h4 := el 0 (by decide)
    have h6 := el 2 (by decide)
    change pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ 4) = 0 at h4
    change pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ 6) = 0 at h6
    rw [h4, h6] at h0
    simpa using h0
  · have h4 := el 0 (by decide)
    have h5 := el 1 (by decide)
    change pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ 4) = 0 at h4
    change pderivFrac ξ (cubeRestrict P ⟨4 + i.val, by omega⟩ 5) = 0 at h5
    rw [h4, h5] at h0
    simpa using h0

/-- **The two-path identity** (Lemma 3 of draft 1). -/
theorem two_path_identity [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) (ic L2 : Fin 4) (ξ : Fin 11) (k4 : Fin 3)
    (hic : upperLow ic 0 = 0) (hk4 : upperLow 3 k4 = L2)
    (hrawc : ∀ s, upperRaw ic s ≠ ξ)
    (hlowc : ∀ k, k ≠ 0 → ∀ s : Fin 8, s ≠ 7 → faceMap (upperLow ic k) s ≠ ξ)
    (hraw4 : ∀ s, upperRaw 3 s ≠ ξ)
    (hlow4 : ∀ k, k ≠ k4 → ∀ s : Fin 8, s ≠ 7 → faceMap (upperLow 3 k) s ≠ ξ) :
    aeval (cubeRestrict P ⟨4 + ic.val, by omega⟩) (splitDet P 4) *
        (gradP P 7 7 * toRat (lowerA (evalP P) L2)) ^ 2 * toRat (lowerW (evalP P) ξ 0) =
      aeval (cubeRestrict P 7) (splitDet P ⟨4 + k4.val, by omega⟩) *
        (gradP P ⟨4 + ic.val, by omega⟩ 7 * toRat (lowerA (evalP P) 0)) ^ 2 *
          toRat (lowerW (evalP P) ξ L2) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  have e1 := upper_deriv_eq hMA hGA ic ξ 0 hrawc hlowc
  have e2 := upper_deriv_eq hMA hGA 3 ξ k4 hraw4 hlow4
  rw [pderivFrac_solCoord_lower hreg ξ, hic] at e1
  rw [pderivFrac_solCoord_lower hreg ξ, hk4] at e2
  change gradP P 7 ⟨4 + k4.val, by omega⟩ *
      (-toRat (lowerW (evalP P) ξ L2) / toRat (lowerA (evalP P) L2) ^ 2) +
    gradP P 7 7 * pderivFrac ξ (solCoord P 15) = 0 at e2
  rw [aeval_splitDet_eq_gradP_mul hMA hGA _ (by decide),
    aeval_splitDet_eq_gradP_mul hMA hGA _ (fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega)]
  have hA0 : toRat (lowerA (evalP P) 0) ≠ 0 := toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg 0)
  have hA2 : toRat (lowerA (evalP P) L2) ≠ 0 :=
    toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg L2)
  set gc4 := gradP P ⟨4 + ic.val, by omega⟩ 4
  set gc7 := gradP P ⟨4 + ic.val, by omega⟩ 7
  set g7t := gradP P 7 ⟨4 + k4.val, by omega⟩
  set g77 := gradP P 7 7
  set dT := pderivFrac ξ (solCoord P 15)
  set W1 := toRat (lowerW (evalP P) ξ 0)
  set W2 := toRat (lowerW (evalP P) ξ L2)
  set A1 := toRat (lowerA (evalP P) 0)
  set A2 := toRat (lowerA (evalP P) L2)
  change gc4 * (-W1 / A1 ^ 2) + gc7 * dT = 0 at e1
  have e1' : gc4 * (-W1) + gc7 * dT * A1 ^ 2 = 0 := by
    have := congrArg (· * A1 ^ 2) e1
    rw [zero_mul, add_mul, mul_assoc gc4, div_mul_cancel₀ _ (pow_ne_zero 2 hA0)] at this
    linear_combination this
  have e2' : g7t * (-W2) + g77 * dT * A2 ^ 2 = 0 := by
    have := congrArg (· * A2 ^ 2) e2
    rw [zero_mul, add_mul, mul_assoc g7t, div_mul_cancel₀ _ (pow_ne_zero 2 hA2)] at this
    linear_combination this
  linear_combination (-(gc7 * g77 ^ 2 * A2 ^ 2)) * e1' + (g77 * gc7 ^ 2 * A1 ^ 2) * e2'

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
