/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorLower

/-!
# GenericAgree cross identities and common finite upper root on a divisor

For an arbitrary divisor context `C : Context K L` (not restricted to a three-variable template
or a specific face), a multi-affine polynomial `P` over an infinite field `K` satisfying
`GenericAgree (evalP P)`, and all four lower slopes `C.aL P ℓ` nonzero, the homogenized upper
coefficients `upperB`, `upperA` reduce under `C.ψ` to nonzero lower-slope products times the
affine upper evaluations `aeval (C.upN P i) (evalVarZero 7 P)` and
`aeval (C.upN P i) (pderiv 7 P)`.

Cancelling those nonzero lower-slope products from `O2Direct.crossPoly_eq_zero_of_genericAgree`
gives all six affine upper cross identities in `L`. Combining with `Context.finite_face_chart`
produces the finite common upper root `T = -B(u3) / A(u3) = -B(u4) / A(u4)` satisfying
`B(ui) + T * A(ui) = 0` for all four upper cubes, without assuming that the remaining two upper
coefficient vectors are nonzero.

This formalizes the generic-to-divisor bridge of Lemma 6 in
`docs/research/rounds/o2-face-constant-fibre-20261201/draft-1.md` and Lemma 5 in
`docs/research/rounds/o2-face-nonconstant-descent-20261201/draft-0.md`.
No face-type closure or excluded O2 classification route is used or claimed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux

noncomputable section

section FiniteChart

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem polyMA_pderiv {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (k : Fin 8) :
    PolyMA (pderiv k P) :=
  fun j ↦ (degreeOf_pderiv_le_self k j P).trans (hMA j)

private theorem polyMA_evalVarZero {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (k : Fin 8) :
    PolyMA (evalVarZero k P) := fun j ↦ by
  rw [evalVarZero_eq_evalSetZero]
  exact (degreeOf_evalSetZero_le _ _ _).trans (hMA j)

/-- In the finite chart (all input denominators `1`), setting the top slot `(7)` to `(0, 1)`
extracts the affine constant coefficient `evalVarZero 7 P`. -/
theorem homog_top_zero_one [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (n : Fin 8 → L) :
    homog (evalP P) (update n 7 0) (update (1 : Fin 8 → L) 7 1) =
      aeval n (evalVarZero 7 P) := by
  rw [homog_slot (hMA 7) n (1 : Fin 8 → L) 0 1, zero_mul, zero_add, one_mul]
  have h1 : update (1 : Fin 8 → L) 7 1 = 1 := update_eq_self 7 (1 : Fin 8 → L)
  rw [h1, homog_one_aeval (polyMA_evalVarZero hMA 7)]
  refine aeval_congr_vars fun k hk ↦ ?_
  have hk7 : k ≠ 7 := fun e ↦ notMem_vars_evalVarZero 7 P (e ▸ hk)
  exact update_of_ne hk7 0 n

/-- In the finite chart (all input denominators `1`), setting the top slot `(7)` to `(1, 0)`
extracts the affine top slope `pderiv 7 P`. -/
theorem homog_top_one_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (n : Fin 8 → L) :
    homog (evalP P) (update n 7 1) (update (1 : Fin 8 → L) 7 0) =
      aeval n (pderiv 7 P) := by
  rw [homog_slot (hMA 7) n (1 : Fin 8 → L) 1 0, one_mul, zero_mul, add_zero]
  have h1 : update (1 : Fin 8 → L) 7 1 = 1 := update_eq_self 7 (1 : Fin 8 → L)
  rw [h1, homog_one_aeval (polyMA_pderiv hMA 7)]
  refine aeval_congr_vars fun k hk ↦ ?_
  have hk7 : k ≠ 7 := fun e ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (e ▸ hk)
  exact update_of_ne hk7 0 n

end FiniteChart

namespace Context

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : Context K L)
variable (P : MvPolynomial (Fin 8) K)

/-- Finite-chart scales converting affine upper-cube entries to cleared homogeneous pairs:
raw and top entries have scale `1`, and lower entry `ℓ` has scale `C.aL P ℓ`. -/
def entScale : Ent → L
  | .raw _ => 1
  | .low ℓ => C.aL P ℓ
  | .top => 1

/-- The product of the eight finite-chart entry scales for upper cube `i`. -/
def upScale (i : Fin 4) : L := ∏ k : Fin 8, C.entScale P (upEnt i k)

/-- The affine upper root `-B(u_i) / A(u_i)` of upper cube `i` in `L`. -/
def upRoot (i : Fin 4) : L :=
  -aeval (C.upN P i) (evalVarZero 7 P) / aeval (C.upN P i) (pderiv 7 P)

variable {P}

theorem entScale_ne_zero (haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) (e : Ent) :
    C.entScale P e ≠ 0 := by
  cases e with
  | raw _ => exact one_ne_zero
  | low ℓ => exact haL ℓ
  | top => exact one_ne_zero

theorem upScale_eq (i : Fin 4) :
    C.upScale P i = C.aL P (upperLow i 0) * C.aL P (upperLow i 1) * C.aL P (upperLow i 2) := by
  fin_cases i <;> simp [upScale, Fin.prod_univ_eight, upEnt, entScale, upperLow, mul_assoc]

theorem upScale_ne_zero (haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) (i : Fin 4) :
    C.upScale P i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ C.entScale_ne_zero haL (upEnt i k)

private theorem neg_bL_eq_aL_mul_root (haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) (ℓ : Fin 4) :
    -C.bL P ℓ = C.aL P ℓ * C.root P ℓ := by
  rw [root, mul_div_cancel₀ _ (haL ℓ)]

/-- Reduction of the cleared upper numerator vector `upperN` in the finite lower chart. -/
theorem psi_upperN (haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) (i : Fin 4)
    (c : MvPolynomial (Fin 11) K) (k : Fin 8) :
    C.ψ (upperN (evalP P) c i k) =
      C.entScale P (upEnt i k) * update (C.upN P i) 7 (C.ψ c) k := by
  have hb : ∀ ℓ, C.ψ (-lowerB (evalP P) ℓ) = C.aL P ℓ * C.root P ℓ := fun ℓ ↦ by
    rw [map_neg]; exact C.neg_bL_eq_aL_mul_root haL ℓ
  fin_cases i <;> fin_cases k <;>
    simp [upperN, upEnt, upN, entN, entScale, upperRaw, upperLow, hb]

/-- Reduction of the cleared upper denominator vector `upperD` in the finite lower chart. -/
theorem psi_upperD (i : Fin 4) (c : MvPolynomial (Fin 11) K) (k : Fin 8) :
    C.ψ (upperD (evalP P) c i k) =
      C.entScale P (upEnt i k) * update (1 : Fin 8 → L) 7 (C.ψ c) k := by
  have ha : ∀ ℓ, C.ψ (lowerA (evalP P) ℓ) = C.aL P ℓ := fun _ ↦ rfl
  fin_cases i <;> fin_cases k <;>
    simp [upperD, upEnt, entScale, upperLow, ha]

/-- Reduction of the cleared upper constant polynomial `upperB` to the affine upper constant
coefficient times the product of the lower scales. -/
theorem psi_upperB [Infinite K] (hMA : PolyMA P) (haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) (i : Fin 4) :
    C.ψ (upperB (evalP P) i) =
      C.upScale P i * aeval (C.upN P i) (evalVarZero 7 P) := by
  rw [upperB, map_homog_rr]
  have hN : (⇑C.ψ ∘ upperN (evalP P) 0 i) =
      fun k ↦ C.entScale P (upEnt i k) * update (C.upN P i) 7 0 k := by
    funext k; rw [comp_apply, C.psi_upperN haL i 0 k, map_zero]
  have hD : (⇑C.ψ ∘ upperD (evalP P) 1 i) =
      fun k ↦ C.entScale P (upEnt i k) * update (1 : Fin 8 → L) 7 1 k := by
    funext k; rw [comp_apply, C.psi_upperD i 1 k, map_one]
  rw [hN, hD, homog_mul, homog_top_zero_one hMA, upScale]

/-- Reduction of the cleared upper slope polynomial `upperA` to the affine upper slope
times the product of the lower scales. -/
theorem psi_upperA [Infinite K] (hMA : PolyMA P) (haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) (i : Fin 4) :
    C.ψ (upperA (evalP P) i) =
      C.upScale P i * aeval (C.upN P i) (pderiv 7 P) := by
  rw [upperA, map_homog_rr]
  have hN : (⇑C.ψ ∘ upperN (evalP P) 1 i) =
      fun k ↦ C.entScale P (upEnt i k) * update (C.upN P i) 7 1 k := by
    funext k; rw [comp_apply, C.psi_upperN haL i 1 k, map_one]
  have hD : (⇑C.ψ ∘ upperD (evalP P) 0 i) =
      fun k ↦ C.entScale P (upEnt i k) * update (1 : Fin 8 → L) 7 0 k := by
    funext k; rw [comp_apply, C.psi_upperD i 0 k, map_zero]
  rw [hN, hD, homog_mul, homog_top_one_zero hMA, upScale]

/-- **The six affine upper cross identities** on any divisor context where all four lower
slopes survive. -/
theorem upper_cross [Infinite K] (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) (i j : Fin 4) :
    aeval (C.upN P i) (evalVarZero 7 P) * aeval (C.upN P j) (pderiv 7 P) -
      aeval (C.upN P j) (evalVarZero 7 P) * aeval (C.upN P i) (pderiv 7 P) = 0 := by
  have h0 := congrArg C.ψ (O2Direct.crossPoly_eq_zero_of_genericAgree hMA hGA i j)
  rw [crossPoly, map_sub, map_mul, map_mul, map_zero,
    C.psi_upperB hMA haL, C.psi_upperA hMA haL,
    C.psi_upperB hMA haL, C.psi_upperA hMA haL] at h0
  have hs : C.upScale P i * C.upScale P j ≠ 0 :=
    mul_ne_zero (C.upScale_ne_zero haL i) (C.upScale_ne_zero haL j)
  refine (mul_eq_zero.mp ?_).resolve_left hs
  linear_combination h0

/-- Any upper cube `r` with nonzero slope defines a finite common upper root `T = C.upRoot P r`
solving `B(u_i) + T * A(u_i) = 0` for all four upper cubes `i`. -/
theorem upper_common_root_of_slope [Infinite K] (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) {r : Fin 4}
    (hAr : aeval (C.upN P r) (pderiv 7 P) ≠ 0) (i : Fin 4) :
    aeval (C.upN P i) (evalVarZero 7 P) +
      C.upRoot P r * aeval (C.upN P i) (pderiv 7 P) = 0 := by
  have hc := C.upper_cross hMA hGA haL i r
  unfold upRoot
  field_simp [hAr]
  linear_combination hc

/-- Two upper cubes with nonzero slopes share the same finite upper root. -/
theorem upper_root_eq_of_slope [Infinite K] (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) {i j : Fin 4}
    (hAi : aeval (C.upN P i) (pderiv 7 P) ≠ 0) (hAj : aeval (C.upN P j) (pderiv 7 P) ≠ 0) :
    C.upRoot P i = C.upRoot P j := by
  have hc := C.upper_cross hMA hGA haL i j
  unfold upRoot
  field_simp [hAi, hAj]
  linear_combination -hc

/-- Once one upper cube `r` has nonzero slope, any other upper cube `i` whose coefficient
vector `(B(u_i), A(u_i))` is nonzero must also have nonzero slope and the same root. -/
theorem upper_slope_ne_of_vec_ne [Infinite K] (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    (haL : ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) {r : Fin 4}
    (hAr : aeval (C.upN P r) (pderiv 7 P) ≠ 0) {i : Fin 4}
    (hvec : ¬(aeval (C.upN P i) (evalVarZero 7 P) = 0 ∧ aeval (C.upN P i) (pderiv 7 P) = 0)) :
    aeval (C.upN P i) (pderiv 7 P) ≠ 0 ∧ C.upRoot P i = C.upRoot P r := by
  have hAi : aeval (C.upN P i) (pderiv 7 P) ≠ 0 := by
    intro h0
    have he := C.upper_common_root_of_slope hMA hGA haL hAr i
    rw [h0, mul_zero, add_zero] at he
    exact hvec ⟨he, h0⟩
  exact ⟨hAi, C.upper_root_eq_of_slope hMA hGA haL hAi hAr⟩

/-- **Common finite upper root on the actual face-divisor chart.**
Combines `finite_face_chart` with `upper_cross` to obtain `T = C.upRoot P 2 = C.upRoot P 3`
satisfying `B(u_i) + T * A(u_i) = 0` for all four upper cubes `i`, without assuming that
upper cubes `0` and `1` have nonzero slopes or nonzero coefficient vectors. -/
theorem finite_face_common_upper_root [Infinite K] [CharZero L]
    {h : MvPolynomial (Fin 8) K} (hP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4})
    (h4 : (4 : Fin 8) ∈ h.vars) (hirr : Irreducible h) (hNo : NoE3Factor P)
    (hAll : NoE3All P) {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j) :
    (∀ i : Fin 4,
      aeval (C.upN P i) (evalVarZero 7 P) +
        C.upRoot P 2 * aeval (C.upN P i) (pderiv 7 P) = 0) ∧
      C.upRoot P 2 = C.upRoot P 3 ∧
      (∀ i : Fin 4,
        ¬(aeval (C.upN P i) (evalVarZero 7 P) = 0 ∧ aeval (C.upN P i) (pderiv 7 P) = 0) →
          aeval (C.upN P i) (pderiv 7 P) ≠ 0 ∧ C.upRoot P i = C.upRoot P 2) := by
  obtain ⟨haL, hA⟩ := C.finite_face_chart hP hMA hvars hC hs h4 hirr hNo hAll hj hd
  have hA2 : aeval (C.upN P 2) (pderiv 7 P) ≠ 0 := hA 2 (Or.inl rfl)
  have hA3 : aeval (C.upN P 3) (pderiv 7 P) ≠ 0 := hA 3 (Or.inr rfl)
  refine ⟨fun i ↦ C.upper_common_root_of_slope hMA hGA haL hA2 i,
    C.upper_root_eq_of_slope hMA hGA haL hA2 hA3,
    fun i hvec ↦ C.upper_slope_ne_of_vec_ne hMA hGA haL hA2 hvec⟩

end Context

/-- Residue-field wrapper for `finite_face_common_upper_root` in `resF (Ideal.span {H})`. -/
theorem finite_face_common_upper_root_residue {K : Type*} [Field K] [CharZero K]
    (P h : MvPolynomial (Fin 8) K) (hP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    (∀ i : Fin 4,
      aeval (C.upN P i) (evalVarZero 7 P) +
        C.upRoot P 2 * aeval (C.upN P i) (pderiv 7 P) = 0) ∧
      C.upRoot P 2 = C.upRoot P 3 ∧
      (∀ i : Fin 4,
        ¬(aeval (C.upN P i) (evalVarZero 7 P) = 0 ∧ aeval (C.upN P i) (pderiv 7 P) = 0) →
          aeval (C.upN P i) (pderiv 7 P) ≠ 0 ∧ C.upRoot P i = C.upRoot P 2) := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  exact (ofPrime H).finite_face_common_upper_root hP hMA hvars hGA rfl hs h4 hirr hNo hAll hj hd

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
