/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorCross

/-!
# The moving-entry equation on a first-face divisor

This is the differential step of Lemma 7 in the independently reviewed round
`o2-face-nonconstant-descent-20261201`. If the second upper slope survives on a
first-face divisor of `D₅`, generic agreement forces `D₅(u₄) = 0`.

The second upper slope is an explicit hypothesis here. The exceptional branches
where its whole coefficient vector vanishes are not discarded. No face-type
closure or excluded O2 classification result is used.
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

theorem derivation_aeval_of_const (δ : Derivation K L L) (g : Fin 8 → L)
    (hg : ∀ k, δ (g k) = 0) (Q : MvPolynomial (Fin 8) K) :
    δ (aeval g Q) = 0 := by
  rw [derivation_aeval]
  simp only [hg, mul_zero, sum_const_zero]

theorem derivation_aeval_of_single (δ : Derivation K L L) (g : Fin 8 → L)
    (j : Fin 8) (hg : ∀ k, k ≠ j → δ (g k) = 0) (Q : MvPolynomial (Fin 8) K) :
    δ (aeval g Q) = aeval g (pderiv j Q) * δ (g j) := by
  rw [derivation_aeval]
  exact sum_eq_single j (fun k _ hk ↦ by rw [hg k hk, mul_zero])
    (fun hj ↦ (hj (mem_univ _)).elim)

namespace Context

variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

theorem D6_root_zero [Infinite K] (hMA : PolyMA P)
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4})
    (ha : C.aL P 0 ≠ 0) (hd : h ∣ splitDet P 5) : C.D 6 (C.root P 0) = 0 := by
  have hf : (6 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun h6 ↦ (by decide : (6 : Fin 11) ∉ ({0, 1, 2, 5} : Finset _))
      (firstFace_vars hs h6)
  rw [C.D_root hf ha]
  have he : lowerW (evalP P) 6 0 = rename (faceMap 0) (splitDet P 5) :=
    lowerW_eq_rename_splitDet hMA 0 5
  have hz : C.ψ (rename (faceMap 0) (splitDet P 5)) = 0 := by
    apply C.psi_eq_zero.mpr
    rw [hC]
    exact map_dvd (rename (faceMap 0)) hd
  rw [he, hz, neg_zero, zero_div]

/-- The private derivative in `x13` kills every entry of the second upper cube. -/
theorem D6_upperTwo_zero [Infinite K] (hMA : PolyMA P)
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4})
    (ha : C.aL P 0 ≠ 0) (hd : h ∣ splitDet P 5) :
    ∀ k : Fin 8, C.D 6 (C.upN P 1 k) = 0 := by
  have hf : (6 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun h6 ↦ (by decide : (6 : Fin 11) ∉ ({0, 1, 2, 5} : Finset _))
      (firstFace_vars hs h6)
  intro k
  fin_cases k <;> dsimp only [upN, upEnt, upperRaw, upperLow, entN]
  · exact (C.D_X hf _).trans (ite_eq_right (by decide))
  · exact (C.D_X hf _).trans (ite_eq_right (by decide))
  · exact (C.D_X hf _).trans (ite_eq_right (by decide))
  · exact (C.D_X hf _).trans (ite_eq_right (by decide))
  · exact C.D6_root_zero hMA hC hs ha hd
  · exact C.D_root_out_any hMA hf (by decide)
  · exact C.D_root_out_any hMA hf (by decide)
  · exact map_zero _

/-- Only slot 5 of the fourth upper cube moves under the private derivative in `x13`. -/
theorem D6_upperFour_single [Infinite K] (hMA : PolyMA P)
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4}) :
    ∀ k : Fin 8, k ≠ 5 → C.D 6 (C.upN P 3 k) = 0 := by
  have hf : (6 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun h6 ↦ (by decide : (6 : Fin 11) ∉ ({0, 1, 2, 5} : Finset _))
      (firstFace_vars hs h6)
  intro k hk
  fin_cases k
  all_goals try exact (hk rfl).elim
  all_goals dsimp only [upN, upEnt, upperRaw, upperLow, entN]
  all_goals first
    | exact C.D_root_out_any hMA hf (by decide)
    | exact map_zero _
    | exact (C.D_X hf _).trans (ite_eq_right (by decide))

/-- The actual moving-entry equation. The second upper slope remains explicit;
no nonzero-vector hypothesis is assumed for the other upper cubes. -/
theorem splitDet5_upperFour_zero_of_upperTwo_slope [Infinite K]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : C.h = rename (faceMap 0) h)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hA : aeval (C.upN P 1) (pderiv 7 P) ≠ 0) :
    aeval (C.upN P 3) (splitDet P 5) = 0 := by
  have ha := C.lower_slopes_ne_of_factor hMA hvars hC hs h4 hirr hNo (by decide) hd
  have hf : (6 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun h6 ↦ (by decide : (6 : Fin 11) ∉ ({0, 1, 2, 5} : Finset _))
      (firstFace_vars hs h6)
  have h5 : (5 : Fin 11) ∈ C.h.vars := by
    rw [hC]
    exact firstFace_active h4
  have hv : C.D 6 (C.upN P 3 5) ≠ 0 :=
    C.D_root_ne hf (ha 2) (C.W_ne hP hMA hvars h5 (by decide) (by decide))
  have hg := C.D6_upperTwo_zero hMA hC hs (ha 0) hd
  have hT : C.D 6 (C.upRoot P 1) = 0 := by
    unfold upRoot
    rw [Derivation.leibniz_div, map_neg,
      derivation_aeval_of_const _ _ hg, derivation_aeval_of_const _ _ hg]
    simp
  have he := C.upper_common_root_of_slope hMA hGA ha hA 3
  have hde := congrArg (C.D 6) he
  rw [map_add, Derivation.leibniz, hT, map_zero] at hde
  simp only [smul_eq_mul] at hde
  rw [derivation_aeval_of_single _ _ 5 (C.D6_upperFour_single hMA hC hs),
    derivation_aeval_of_single _ _ 5 (C.D6_upperFour_single hMA hC hs)] at hde
  have he' : aeval (C.upN P 3) (pderiv 5 (evalVarZero 7 P)) +
      C.upRoot P 1 * aeval (C.upN P 3) (pderiv 5 (pderiv 7 P)) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hv
    linear_combination hde
  rw [splitDet, map_sub, map_mul, map_mul]
  linear_combination aeval (C.upN P 3) (pderiv 7 P) * he' -
    aeval (C.upN P 3) (pderiv 5 (pderiv 7 P)) * he

end Context

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
