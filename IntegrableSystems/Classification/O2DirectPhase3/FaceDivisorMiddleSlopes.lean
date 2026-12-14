/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleRegular
public import IntegrableSystems.Classification.O2DirectPhase3.NoE3IrreducibleSlope

/-!
# Finite upper slopes on the middle face

The six independent entries outside slots 5 and 7 detect the nonzero
`(5,2)` slope minor. Differentiating a hypothetical zero slope along the
literal private rows forces its slot-2 partial to vanish, a contradiction.
No D6 divisibility, GenericAgree, or lower-root descent is needed here.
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

private theorem middleUpperTwo_constants [Infinite K] (hMA : PolyMA P)
    (hs : C.h.vars ⊆ {0, 1, 4, 7}) :
    ∀ j ∈ ([6, 4, 2] : List (Fin 8)), ∀ k ∉ ([6, 4, 2] : List (Fin 8)),
      C.D (middleUpperTwoRows j) (C.upN P 1 k) = 0 := by
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 4, 7} : Finset (Fin 11)) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hs hm)
  have hx : ∀ w : Fin 11, w ∉ ({0, 1, 4, 7} : Finset (Fin 11)) →
      ∀ v : Fin 11, v ≠ w → C.D w (C.ψ (X v)) = 0 := by
    intro w hw v hv
    rw [C.D_X (hf w hw), ite_eq_right hv]
  intro j hj k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> fin_cases k
  all_goals try exact (hk (by decide)).elim
  all_goals dsimp only [middleUpperTwoRows, upN, upEnt, upperRaw, upperLow, entN]
  all_goals first
    | exact map_zero _
    | exact hx _ (by decide) _ (by decide)
    | exact C.D_root_out_any hMA (hf _ (by decide)) (by decide)

private theorem middleUpperThree_constants [Infinite K] (hMA : PolyMA P)
    (hs : C.h.vars ⊆ {0, 1, 4, 7}) :
    ∀ j ∈ ([6, 4, 2] : List (Fin 8)), ∀ k ∉ ([6, 4, 2] : List (Fin 8)),
      C.D (middleUpperThreeRows j) (C.upN P 2 k) = 0 := by
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 4, 7} : Finset (Fin 11)) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hs hm)
  have hx : ∀ w : Fin 11, w ∉ ({0, 1, 4, 7} : Finset (Fin 11)) →
      ∀ v : Fin 11, v ≠ w → C.D w (C.ψ (X v)) = 0 := by
    intro w hw v hv
    rw [C.D_X (hf w hw), ite_eq_right hv]
  intro j hj k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> fin_cases k
  all_goals try exact (hk (by decide)).elim
  all_goals dsimp only [middleUpperThreeRows, upN, upEnt, upperRaw, upperLow, entN]
  all_goals first
    | exact map_zero _
    | exact hx _ (by decide) _ (by decide)
    | exact C.D_root_out_any hMA (hf _ (by decide)) (by decide)

/-- The finite-chart slopes of upper cubes 1 and 2 are nonzero. The finite
lower roots in `upN` are total field quotients; interpreting them as the actual
lower solves additionally requires their lower slopes to be nonzero. -/
theorem middle_upper_slope_ne [Infinite K] [CharZero L] (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 4, 7}) (h7 : (7 : Fin 11) ∈ C.h.vars)
    (hminor : pairDet 5 2 (pderiv 7 P) ≠ 0) {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    aeval (C.upN P i) (pderiv 7 P) ≠ 0 := by
  intro h0
  have h2 : aeval (C.upN P i) (pderiv 2 (pderiv 7 P)) = 0 := by
    rcases hi with rfl | rfl
    · exact partials_zero_of_tri _ _ _ (by decide)
        (tri_prefix _ _ [6, 4, 2] [3, 1, 0] (C.middleUpperTwo_tri hirr hMA hvars hs h7))
        (C.middleUpperTwo_constants hMA hs) h0 2 (by simp)
    · exact partials_zero_of_tri _ _ _ (by decide)
        (tri_prefix _ _ [6, 4, 2] [3, 1, 0] (C.middleUpperThree_tri hirr hMA hvars hs h7))
        (C.middleUpperThree_constants hMA hs) h0 2 (by simp)
  have hA5 : (pderiv 7 P).degreeOf 5 ≤ 1 := (degreeOf_pderiv_le_self 7 5 P).trans (hMA 5)
  have hne := C.middle_upper_six_ne hirr hMA hvars hs h7 hi hminor (pairDet_left_free hA5)
    (fun hm ↦ notMem_vars_pderiv_of_deg_le_one (hMA 7) (vars_pairDet_subset 5 2 _ hm))
  apply hne
  rw [NoE3IrreducibleSlope.pairDet_eq_hessian hA5 (by decide)]
  simp only [map_sub, map_mul, h0, h2, zero_mul, mul_zero, sub_self]

/-- `NoE3All` supplies the sole pair minor required by `middle_upper_slope_ne`. -/
theorem middle_upper_slope_ne_of_noE3All [Infinite K] [CharZero L] (hirr : Irreducible P)
    (hMA : PolyMA P) (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 4, 7})
    (h7 : (7 : Fin 11) ∈ C.h.vars) (hNo : NoE3All P) {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    aeval (C.upN P i) (pderiv 7 P) ≠ 0 :=
  C.middle_upper_slope_ne hirr hMA hvars hs h7 (hNo 5 2 (by decide) (by decide) (by decide)) hi

end Context

/-- The upper-slope conclusion in the actual residue fraction field of a prime
face divisor. This wrapper constructs all the divisor derivations. -/
theorem middle_upper_slope_residue [CharZero K] (P : MvPolynomial (Fin 8) K)
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : H.vars ⊆ {0, 1, 4, 7}) (h7 : (7 : Fin 11) ∈ H.vars)
    (hNo : NoE3All P) {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    aeval ((ofPrime H).upN P i) (pderiv 7 P) ≠ 0 := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  exact (ofPrime H).middle_upper_slope_ne_of_noE3All hirr hMA hvars hs h7 hNo hi

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
