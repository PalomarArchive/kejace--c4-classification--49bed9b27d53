/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorRegular
public import IntegrableSystems.Classification.O2DirectPhase3.NoE3IrreducibleSlope

/-!
# Finite upper slopes on a face divisor

The slope part of the reviewed nonconstant-face reduction. Instead of expanding
coefficients over a relative constant field, differentiate a supposed vanishing
slope along three private directions. Its partial derivative in slot 3 vanishes,
so the `(4,3)` derivative minor vanishes at six independent entries. NoE3All
excludes this.

This does not prove face-root descent or `BranchBFaceTypeProp`.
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

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The chain rule with coefficients in the base field. -/
theorem derivation_aeval (δ : Derivation K L L) (g : Fin 8 → L)
    (Q : MvPolynomial (Fin 8) K) :
    δ (aeval g Q) = ∑ k : Fin 8, aeval g (pderiv k Q) * δ (g k) := by
  have he := derivation_eval₂_consts (fun _ : Unit ↦ δ) () g
    (map (constK (fun _ : Unit ↦ δ)) Q)
  simpa only [pderiv_map, eval₂_map, subtype_comp_constK, ← aeval_def] using he

/-- A triangular set of moving entries, with all other entries constant,
forces the corresponding partial derivatives of a vanishing polynomial to vanish. -/
theorem partials_zero_of_tri (δ : Fin 8 → Derivation K L L) (g : Fin 8 → L)
    (l : List (Fin 8)) (hnd : l.Nodup) (ht : TriOK δ g l)
    (hc : ∀ i ∈ l, ∀ j ∉ l, δ i (g j) = 0) {Q : MvPolynomial (Fin 8) K}
    (hQ : aeval g Q = 0) : ∀ k ∈ l, aeval g (pderiv k Q) = 0 := by
  apply tri_nondeg δ g l hnd ht (fun k ↦ aeval g (pderiv k Q))
  intro i hi
  have he := derivation_aeval (δ i) g Q
  rw [hQ, map_zero] at he
  rw [← Finset.sum_subset (Finset.subset_univ l.toFinset) (fun k _ hk ↦ by
    rw [hc i hi k (fun h ↦ hk (List.mem_toFinset.mpr h)), mul_zero])] at he
  exact he.symm

private theorem tri_prefix (δ : Fin 8 → Derivation K L L) (g : Fin 8 → L)
    (l r : List (Fin 8)) : TriOK δ g (l ++ r) → TriOK δ g l := by
  induction l with
  | nil => exact fun _ ↦ trivial
  | cons k l ih =>
    rintro ⟨hd, hz, ht⟩
    exact ⟨hd, fun j hj ↦ hz j (List.mem_append_left _ hj), ih ht⟩

private theorem pairDet_left_free {Q : MvPolynomial (Fin 8) K} {u v : Fin 8}
    (hu : Q.degreeOf u ≤ 1) : u ∉ (pairDet u v Q).vars := by
  have hN := notMem_vars_evalVarZero u Q
  have hD := notMem_vars_pderiv_of_deg_le_one hu
  intro hm
  rcases mem_union.mp (vars_sub_subset _ hm) with hm | hm
  · rcases mem_union.mp (vars_mul _ _ hm) with hm | hm
    · exact hN hm
    · exact hD (vars_pderiv_subset v _ hm)
  · rcases mem_union.mp (vars_mul _ _ hm) with hm | hm
    · exact hD hm
    · exact hN (vars_pderiv_subset v _ hm)

private theorem vars_pairDet_subset (u v : Fin 8) (Q : MvPolynomial (Fin 8) K) :
    (pairDet u v Q).vars ⊆ Q.vars := by
  intro k hk
  rcases mem_union.mp (vars_sub_subset _ hk) with hk | hk
  · rcases mem_union.mp (vars_mul _ _ hk) with hk | hk
    · exact vars_evalVarZero_subset u Q hk
    · exact vars_pderiv_subset u Q (vars_pderiv_subset v _ hk)
  · rcases mem_union.mp (vars_mul _ _ hk) with hk | hk
    · exact vars_pderiv_subset u Q hk
    · exact vars_evalVarZero_subset u Q (vars_pderiv_subset v _ hk)

namespace Context

variable (C : Context K L) {P : MvPolynomial (Fin 8) K}

/-- An omitted coordinate kills the total affine root even when its slope is
zero: in that case the total field division defines the root as zero. -/
theorem D_root_out_any [Infinite K] (hMA : PolyMA P) {w : Fin 11}
    (hw : w ∉ C.h.vars) {ℓ : Fin 4} (hout : outB ℓ w = true) :
    C.D w (C.root P ℓ) = 0 := by
  by_cases ha : C.aL P ℓ = 0
  · simp [root, ha]
  · exact C.D_root_out hMA hw ha hout

private theorem upperThree_constants [Infinite K] (hMA : PolyMA P)
    (hs : C.h.vars ⊆ {0, 1, 2, 5}) :
    ∀ j ∈ ([5, 6, 3] : List (Fin 8)), ∀ k ∉ ([5, 6, 3] : List (Fin 8)),
      C.D (upperThreeRows j) (C.upN P 2 k) = 0 := by
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset (Fin 11)) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hs hm)
  have hx : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset (Fin 11)) →
      ∀ v : Fin 11, v ≠ w → C.D w (C.ψ (X v)) = 0 := by
    intro w hw v hv
    rw [C.D_X (hf w hw), ite_eq_right hv]
  intro j hj k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> fin_cases k
  all_goals try exact (hk (by decide)).elim
  all_goals dsimp only [upperThreeRows, upN, upEnt, upperRaw, upperLow, entN]
  all_goals first
    | exact map_zero _
    | exact hx _ (by decide) _ (by decide)
    | exact C.D_root_out_any hMA (hf _ (by decide)) (by decide)

private theorem upperFour_constants [Infinite K] (hMA : PolyMA P)
    (hs : C.h.vars ⊆ {0, 1, 2, 5}) :
    ∀ j ∈ ([5, 6, 3] : List (Fin 8)), ∀ k ∉ ([5, 6, 3] : List (Fin 8)),
      C.D (upperFourRows j) (C.upN P 3 k) = 0 := by
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset (Fin 11)) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hs hm)
  have hx : ∀ w : Fin 11, w ∉ ({0, 1, 2, 5} : Finset (Fin 11)) →
      ∀ v : Fin 11, v ≠ w → C.D w (C.ψ (X v)) = 0 := by
    intro w hw v hv
    rw [C.D_X (hf w hw), ite_eq_right hv]
  intro j hj k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> fin_cases k
  all_goals try exact (hk (by decide)).elim
  all_goals dsimp only [upperFourRows, upN, upEnt, upperRaw, upperLow, entN]
  all_goals first
    | exact map_zero _
    | exact hx _ (by decide) _ (by decide)
    | exact C.D_root_out_any hMA (hf _ (by decide)) (by decide)

/-- The finite-chart slopes of upper cubes 3 and 4 are nonzero. The finite
lower roots in `upN` are total field quotients; interpreting them as the actual
lower solves additionally requires their lower slopes to be nonzero. -/
theorem upper_slope_ne [Infinite K] [CharZero L] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5}) (h5 : (5 : Fin 11) ∈ C.h.vars)
    (hminor : pairDet 4 3 (pderiv 7 P) ≠ 0) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    aeval (C.upN P i) (pderiv 7 P) ≠ 0 := by
  intro h0
  have h3 : aeval (C.upN P i) (pderiv 3 (pderiv 7 P)) = 0 := by
    rcases hi with rfl | rfl
    · exact partials_zero_of_tri _ _ _ (by decide)
        (tri_prefix _ _ [5, 6, 3] [2, 1, 0] (C.upperThree_tri hirr hMA hvars hs h5))
        (C.upperThree_constants hMA hs) h0 3 (by simp)
    · exact partials_zero_of_tri _ _ _ (by decide)
        (tri_prefix _ _ [5, 6, 3] [2, 1, 0] (C.upperFour_tri hirr hMA hvars hs h5))
        (C.upperFour_constants hMA hs) h0 3 (by simp)
  have hA4 : (pderiv 7 P).degreeOf 4 ≤ 1 := (degreeOf_pderiv_le_self 7 4 P).trans (hMA 4)
  have hne := C.upper_six_ne hirr hMA hvars hs h5 hi hminor (pairDet_left_free hA4)
    (fun hm ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (vars_pairDet_subset 4 3 _ hm))
  apply hne
  rw [NoE3IrreducibleSlope.pairDet_eq_hessian hA4 (by decide)]
  simp only [map_sub, map_mul, h0, h3, zero_mul, mul_zero, sub_self]

/-- `NoE3All` supplies the sole pair minor required by `upper_slope_ne`. -/
theorem upper_slope_ne_of_noE3All [Infinite K] [CharZero L] (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (h5 : (5 : Fin 11) ∈ C.h.vars) (hNo : NoE3All P) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    aeval (C.upN P i) (pderiv 7 P) ≠ 0 :=
  C.upper_slope_ne hirr hMA hvars hs h5 (hNo 4 3 (by decide) (by decide) (by decide)) hi

end Context

/-- The upper-slope conclusion in the actual residue fraction field of a prime
face divisor. This wrapper constructs all the divisor derivations. -/
theorem upper_slope_residue [CharZero K] (P : MvPolynomial (Fin 8) K)
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : H.vars ⊆ {0, 1, 2, 5}) (h5 : (5 : Fin 11) ∈ H.vars)
    (hNo : NoE3All P) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    aeval ((ofPrime H).upN P i) (pderiv 7 P) ≠ 0 := by
  letI : CharZero (resF (Ideal.span {H})) := charZero_resF _
  exact (ofPrime H).upper_slope_ne_of_noE3All hirr hMA hvars hs h5 hNo hi

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
