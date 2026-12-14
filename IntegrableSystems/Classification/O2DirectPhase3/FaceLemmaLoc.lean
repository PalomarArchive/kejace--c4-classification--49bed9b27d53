/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceLemmaCube

/-!
# O2 Direct-Proof Phase 3 — `FaceLemmaLoc`: the two-path identity in the local ring at `h`

For a prime ideal `I` of `K[z]` (`z` the 11 initial coordinates), the upper-cube points with
entries in the local ring `R_I` (`upPt`): raw coordinates, and for each entering lower cube `ℓ`
with `A_ℓ ∉ I` its solved vertex `-B_ℓ / A_ℓ` (`yhat`). The two-path identity of `FaceLemmaCube`
is pulled back to `R_I` (`two_path_loc`) and reduced to the residue field (`two_path_res`):

    resL (D_{t'}(u₄)) · resL (A(u_c) A₁₂₃)² · ψ(W_{L2}) = 0   when `W₁₂₃ ∈ I`.

These are the cleared forms (**) of draft 1, §2.6.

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
variable (P : MvPolynomial (Fin 8) K) (I : Ideal (MvPolynomial (Fin 11) K)) [I.IsPrime]

open Classical in
/-- The solved vertex `-B_ℓ / A_ℓ` of lower cube `ℓ` in `R_I` (`0` if `A_ℓ ∈ I`). -/
def yhat (ℓ : Fin 4) : locI I :=
  if hA : lowerA (evalP P) ℓ ∈ I.primeCompl then
    IsLocalization.mk' (locI I) (-lowerB (evalP P) ℓ) ⟨_, hA⟩ else 0

/-- The point of upper cube `i` in `R_I` (top slot `0`). -/
def upPt (i : Fin 4) : Fin 8 → locI I :=
  ![algebraMap (MvPolynomial (Fin 11) K) (locI I) (X (upperRaw i 0)), algebraMap (MvPolynomial (Fin 11) K) (locI I) (X (upperRaw i 1)),
    algebraMap (MvPolynomial (Fin 11) K) (locI I) (X (upperRaw i 2)), algebraMap (MvPolynomial (Fin 11) K) (locI I) (X (upperRaw i 3)),
    yhat P I (upperLow i 0), yhat P I (upperLow i 1), yhat P I (upperLow i 2), 0]

variable {P I}

theorem iotaL_yhat {ℓ : Fin 4} (hA : lowerA (evalP P) ℓ ∉ I) :
    iotaL I (yhat P I ℓ) = solCoord P ⟨11 + ℓ.val, by omega⟩ := by
  rw [yhat, dif_pos (show lowerA (evalP P) ℓ ∈ I.primeCompl from hA), iotaL_mk', solCoord_lower, map_neg, neg_div]

theorem resL_yhat {ℓ : Fin 4} (hA : lowerA (evalP P) ℓ ∉ I) :
    resL I (yhat P I ℓ) = -psi I (lowerB (evalP P) ℓ) / psi I (lowerA (evalP P) ℓ) := by
  rw [yhat, dif_pos (show lowerA (evalP P) ℓ ∈ I.primeCompl from hA), resL_mk', map_neg, neg_div]

theorem resL_upPt_raw (i : Fin 4) (s : Fin 4) :
    resL I (upPt P I i ⟨s.val, by omega⟩) = psi I (X (upperRaw i s)) := by
  fin_cases s <;> simp [upPt]

theorem resL_upPt_low (i : Fin 4) (k : Fin 3) :
    resL I (upPt P I i ⟨4 + k.val, by omega⟩) = resL I (yhat P I (upperLow i k)) := by
  fin_cases k <;> simp [upPt]

theorem upPt_seven (i : Fin 4) : upPt P I i 7 = 0 := rfl

/-- Transport of an evaluation at the `R_I`-point of upper cube `i` to the generic 4-cube. -/
theorem iotaL_aeval_upPt [Infinite K] (i : Fin 4) {Q : MvPolynomial (Fin 8) K}
    (hQ : ∀ s ∈ Q.vars, s ≠ 7 ∧ ∀ k : Fin 3, s.val = 4 + k.val →
      lowerA (evalP P) (upperLow i k) ∉ I) :
    iotaL I (aeval (upPt P I i) Q) = aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) Q := by
  rw [ringHom_aeval _ (iotaL_algebraMap_K I)]
  refine aeval_congr_vars fun s hs ↦ ?_
  obtain ⟨h7, hlow⟩ := hQ s hs
  have hraw : ∀ t : Fin 4, iotaL I (upPt P I i ⟨t.val, by omega⟩) =
      cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨t.val, by omega⟩ := fun t ↦ by
    rw [cubeRestrict_upper_raw]
    fin_cases t <;> simp [upPt]
  have hlo : ∀ k : Fin 3, s.val = 4 + k.val → iotaL I (upPt P I i ⟨4 + k.val, by omega⟩) =
      cubeRestrict P ⟨4 + i.val, by omega⟩ ⟨4 + k.val, by omega⟩ := fun k hk ↦ by
    rw [cubeRestrict_upper_low, ← iotaL_yhat (hlow k hk)]
    fin_cases k <;> simp [upPt]
  simp only [comp_apply]
  fin_cases s
  · exact hraw 0
  · exact hraw 1
  · exact hraw 2
  · exact hraw 3
  · exact hlo 0 rfl
  · exact hlo 1 rfl
  · exact hlo 2 rfl
  · exact absurd rfl h7

theorem resL_aeval_upPt (i : Fin 4) (Q : MvPolynomial (Fin 8) K) :
    resL I (aeval (upPt P I i) Q) = aeval (resL I ∘ upPt P I i) Q :=
  ringHom_aeval _ (resL_algebraMap_K I) _ _

variable (P I) in
/-- `A(u_c) · A₁₂₃` (cleared): `a₀(u_c) A₁₂₃ − a₁(u_c) B₁₂₃` with `A = a₀ + a₁ X_t`. -/
def clearedA (i : Fin 4) (t : Fin 8) (ℓ : Fin 4) : locI I :=
  aeval (upPt P I i) (evalVarZero t (pderiv 7 P)) * algebraMap (MvPolynomial (Fin 11) K) (locI I) (lowerA (evalP P) ℓ) -
    aeval (upPt P I i) (pderiv t (pderiv 7 P)) * algebraMap (MvPolynomial (Fin 11) K) (locI I) (lowerB (evalP P) ℓ)

/-- `ιL` of the cleared `A`: the slot `4 + k` of upper cube `i` holds the vertex of `ℓ`. -/
theorem iotaL_clearedA [Infinite K] (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) (i : Fin 4)
    (k : Fin 3) (ℓ : Fin 4) (hk : upperLow i k = ℓ)
    (hoth : ∀ k' : Fin 3, k' ≠ k → lowerA (evalP P) (upperLow i k') ∉ I) :
    iotaL I (clearedA P I i ⟨4 + k.val, by omega⟩ ℓ) =
      gradP P ⟨4 + i.val, by omega⟩ 7 * toRat (lowerA (evalP P) ℓ) := by
  obtain ⟨hreg, -, -, -⟩ := (genericAgree_iff (multiAffine_evalP hMA)).mp hGA
  set t : Fin 8 := ⟨4 + k.val, by omega⟩ with ht
  have ht7 : t ≠ 7 := fun h ↦ by have := congrArg Fin.val h; simp [ht] at this; omega
  have hA7 : (7 : Fin 8) ∉ (pderiv 7 P).vars := notMem_vars_pderiv_of_deg_le_one (hMA 7)
  have hAdeg : (pderiv 7 P).degreeOf t ≤ 1 := (degreeOf_pderiv_le_self 7 t P).trans (hMA t)
  have hvars : ∀ Q : MvPolynomial (Fin 8) K, Q.vars ⊆ (pderiv 7 P).vars → t ∉ Q.vars →
      ∀ s ∈ Q.vars, s ≠ 7 ∧ ∀ k' : Fin 3, s.val = 4 + k'.val →
        lowerA (evalP P) (upperLow i k') ∉ I := by
    intro Q hQ htQ s hs
    refine ⟨fun h ↦ hA7 (h ▸ hQ hs), fun k' hk' ↦ hoth k' fun h ↦ htQ ?_⟩
    have : s = t := Fin.ext (by rw [hk', h])
    exact this ▸ hs
  have h0 := iotaL_aeval_upPt (P := P) (I := I) i (Q := evalVarZero t (pderiv 7 P))
    (hvars _ (vars_evalVarZero_subset t _) (notMem_vars_evalVarZero t _))
  have h1 := iotaL_aeval_upPt (P := P) (I := I) i (Q := pderiv t (pderiv 7 P))
    (hvars _ (vars_pderiv_subset t _) (notMem_vars_pderiv_of_deg_le_one hAdeg))
  have hsplit := eq_pderiv_mul_X_add_of_deg_le_one hAdeg
  have hgrad : gradP P ⟨4 + i.val, by omega⟩ 7 =
      aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (pderiv t (pderiv 7 P)) *
        cubeRestrict P ⟨4 + i.val, by omega⟩ t +
      aeval (cubeRestrict P ⟨4 + i.val, by omega⟩) (evalVarZero t (pderiv 7 P)) := by
    rw [gradP]
    conv_lhs => rw [hsplit]
    rw [map_add, map_mul, aeval_X]
  have hct : cubeRestrict P ⟨4 + i.val, by omega⟩ t =
      -toRat (lowerB (evalP P) ℓ) / toRat (lowerA (evalP P) ℓ) := by
    rw [ht, cubeRestrict_upper_low, ← solCoord_lower]
    subst hk; rfl
  have hA : toRat (lowerA (evalP P) ℓ) ≠ 0 := toRat_ne_zero_iff.mpr (lowerA_ne_zero_of_reg hreg ℓ)
  rw [clearedA, map_sub, map_mul, map_mul, h0, h1, iotaL_algebraMap, iotaL_algebraMap, hgrad, hct]
  field_simp
  ring

private theorem splitDet_vars_cond [Infinite K] (hMA : PolyMA P) (i : Fin 4) (k0 : Fin 3)
    (hoth : ∀ k : Fin 3, k ≠ k0 → lowerA (evalP P) (upperLow i k) ∉ I) :
    ∀ s ∈ (splitDet P ⟨4 + k0.val, by omega⟩).vars, s ≠ 7 ∧ ∀ k : Fin 3, s.val = 4 + k.val →
      lowerA (evalP P) (upperLow i k) ∉ I := by
  intro s hs
  refine ⟨fun h ↦ notMem_vars_splitDet_seven hMA _ (h ▸ hs), fun k hk ↦ hoth k fun hkk ↦ ?_⟩
  have : s = ⟨4 + k0.val, by omega⟩ := Fin.ext (by subst hkk; simp [hk])
  exact notMem_vars_splitDet_self hMA _ (this ▸ hs)

/-- **The two-path identity in the residue field** (the cleared identity (**) of draft 1, reduced
modulo `I`): if `W₁₂₃ ∈ I` then `resL(D_{t'}(u₄)) · resL(A(u_c)A₁₂₃)² · ψ(W_{L2}) = 0`. -/
theorem two_path_res [Infinite K] (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (ic L2 : Fin 4) (ξ : Fin 11) (k4 : Fin 3)
    (hic : upperLow ic 0 = 0) (hk4 : upperLow 3 k4 = L2)
    (hrawc : ∀ s, upperRaw ic s ≠ ξ)
    (hlowc : ∀ k, k ≠ 0 → ∀ s : Fin 8, s ≠ 7 → faceMap (upperLow ic k) s ≠ ξ)
    (hraw4 : ∀ s, upperRaw 3 s ≠ ξ)
    (hlow4 : ∀ k, k ≠ k4 → ∀ s : Fin 8, s ≠ 7 → faceMap (upperLow 3 k) s ≠ ξ)
    (hothc : ∀ k : Fin 3, k ≠ 0 → lowerA (evalP P) (upperLow ic k) ∉ I)
    (hoth4 : ∀ k : Fin 3, k ≠ k4 → lowerA (evalP P) (upperLow 3 k) ∉ I)
    (hW : lowerW (evalP P) ξ 0 ∈ I) :
    resL I (aeval (upPt P I 3) (splitDet P ⟨4 + k4.val, by omega⟩)) *
        resL I (clearedA P I ic ⟨4 + (0 : Fin 3).val, by omega⟩ 0) ^ 2 *
          psi I (lowerW (evalP P) ξ L2) = 0 := by
  have hid : aeval (upPt P I ic) (splitDet P ⟨4 + (0 : Fin 3).val, by omega⟩) *
        clearedA P I 3 ⟨4 + k4.val, by omega⟩ L2 ^ 2 *
          algebraMap _ (locI I) (lowerW (evalP P) ξ 0) =
      aeval (upPt P I 3) (splitDet P ⟨4 + k4.val, by omega⟩) *
        clearedA P I ic ⟨4 + (0 : Fin 3).val, by omega⟩ 0 ^ 2 *
          algebraMap _ (locI I) (lowerW (evalP P) ξ L2) := by
    apply iotaL_injective I
    simp only [map_mul, map_pow, iotaL_algebraMap]
    rw [iotaL_aeval_upPt ic (splitDet_vars_cond hMA ic 0 hothc),
      iotaL_aeval_upPt 3 (splitDet_vars_cond hMA 3 k4 hoth4),
      iotaL_clearedA hMA hGA 3 k4 L2 hk4 hoth4, iotaL_clearedA hMA hGA ic 0 0 hic hothc]
    exact two_path_identity hMA hGA ic L2 ξ k4 hic hk4 hrawc hlowc hraw4 hlow4
  have := congrArg (resL I) hid
  simp only [map_mul, map_pow, resL_algebraMap, (psi_eq_zero_iff I).mpr hW, mul_zero] at this
  exact this.symm

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
