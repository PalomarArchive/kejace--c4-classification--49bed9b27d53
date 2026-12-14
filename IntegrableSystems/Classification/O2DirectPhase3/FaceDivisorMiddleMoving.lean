/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMoving

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleSlopes

/-!
# The literal middle-face moving entry

Under the original D6 middle-face divisor, raw x24 kills the first upper
cube and moves only slot 6 of the third upper cube, with nonzero velocity.
A surviving first upper slope and GenericAgree therefore force D6 on the
third upper cube to vanish. The first upper slope is retained explicitly.
This is other-face-placements draft 1, Lemma 4.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace Context
variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- The private derivative in `x24` kills every entry of the first upper cube. -/
theorem middle_D9_upperOne_zero_of_dvd_D6 [Infinite K] (hMA : PolyMA P)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (ha : C.aL P 1 ≠ 0) (hd : h ∣ splitDet P 6) :
    ∀ k : Fin 8, C.D 9 (C.upN P 0 k) = 0 := by
  have hf : (9 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun h9 ↦ (by decide : (9 : Fin 11) ∉ ({0, 1, 4, 7} : Finset _))
      (middleFace_vars hs h9)
  intro k
  fin_cases k <;> dsimp only [upN, upEnt, upperRaw, upperLow, entN]
  · exact (C.D_X hf _).trans (ite_eq_right (by decide))
  · exact (C.D_X hf _).trans (ite_eq_right (by decide))
  · exact (C.D_X hf _).trans (ite_eq_right (by decide))
  · exact (C.D_X hf _).trans (ite_eq_right (by decide))
  · exact C.D_root_out_any hMA hf (by decide)
  · exact C.middle_D_nine_root_one hMA hC hs ha hd
  · exact C.D_root_out_any hMA hf (by decide)
  · exact map_zero _

/-- Only slot 6 of the third upper cube moves under the private derivative in `x24`. -/
theorem middle_D9_upperThree_single [Infinite K] (hMA : PolyMA P)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5}) :
    ∀ k : Fin 8, k ≠ 6 → C.D 9 (C.upN P 2 k) = 0 := by
  have hf : (9 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun h9 ↦ (by decide : (9 : Fin 11) ∉ ({0, 1, 4, 7} : Finset _))
      (middleFace_vars hs h9)
  intro k hk
  fin_cases k
  all_goals try exact (hk rfl).elim
  all_goals dsimp only [upN, upEnt, upperRaw, upperLow, entN]
  all_goals first
    | exact C.D_root_out_any hMA hf (by decide)
    | exact map_zero _
    | exact (C.D_X hf _).trans (ite_eq_right (by decide))

/-- The actual moving-entry equation. The first upper slope remains explicit;
no nonzero-vector hypothesis is assumed for the other upper cubes. -/
theorem middle_splitDet6_upperThree_zero_of_upperOne_slope [Infinite K]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : C.h = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 6)
    (hA : aeval (C.upN P 0) (pderiv 7 P) ≠ 0) :
    aeval (C.upN P 2) (splitDet P 6) = 0 := by
  have ha := C.middle_lower_slopes_ne_of_factor hMA hvars hC hs h5 hirr hNo (by decide) hd
  have hf : (9 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun h9 ↦ (by decide : (9 : Fin 11) ∉ ({0, 1, 4, 7} : Finset _))
      (middleFace_vars hs h9)
  have h7 : (7 : Fin 11) ∈ C.h.vars := by
    rw [hC]
    exact middleFace_active h5
  have hv : C.D 9 (C.upN P 2 6) ≠ 0 :=
    C.D_root_ne hf (ha 3) (C.W_ne hP hMA hvars h7 (by decide) (by decide))
  have hg := C.middle_D9_upperOne_zero_of_dvd_D6 hMA hC hs (ha 1) hd
  have hT : C.D 9 (C.upRoot P 0) = 0 := by
    unfold upRoot
    rw [Derivation.leibniz_div, map_neg,
      derivation_aeval_of_const _ _ hg, derivation_aeval_of_const _ _ hg]
    simp
  have he := C.upper_common_root_of_slope hMA hGA ha hA 2
  have hde := congrArg (C.D 9) he
  rw [map_add, Derivation.leibniz, hT, map_zero] at hde
  simp only [smul_eq_mul] at hde
  rw [derivation_aeval_of_single _ _ 6 (C.middle_D9_upperThree_single hMA hC hs),
    derivation_aeval_of_single _ _ 6 (C.middle_D9_upperThree_single hMA hC hs)] at hde
  have he' : aeval (C.upN P 2) (pderiv 6 (evalVarZero 7 P)) +
      C.upRoot P 0 * aeval (C.upN P 2) (pderiv 6 (pderiv 7 P)) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hv
    linear_combination hde
  rw [splitDet, map_sub, map_mul, map_mul]
  linear_combination aeval (C.upN P 2) (pderiv 7 P) * he' -
    aeval (C.upN P 2) (pderiv 6 (pderiv 7 P)) * he

end Context
end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
