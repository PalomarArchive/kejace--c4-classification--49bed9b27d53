/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleUpperFour
public import IntegrableSystems.Classification.O2DirectPhase3.CubeRootDerivative

/-!
# Pulling an upper split-determinant ratio back to a lower cube

The x24 derivative kills the common upper root on the D6 branch. On
upper cube four, it moves only slots two and six. The resulting identity
expresses D2/D6 there using the lower cube 234. This is the literal pullback
used in the literal middle-face branch; variable elimination is proved separately.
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

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- The cross identity before division by either surviving denominator. -/
theorem middle_upperFour_ratio_cross_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) :
    let H := rename (faceMap 1) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
    let C := ofPrime H
    aeval (C.upN P 3) (splitDet P 2) * C.aL P 3 ^ 2 =
      aeval (C.upN P 3) (splitDet P 6) * C.ψ (lowerW (evalP P) 9 3) := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  have hf9 : (9 : Fin 11) ∉ C.h.vars := fun hm ↦
    (by decide : (9 : Fin 11) ∉ ({0, 1, 4, 7} : Finset _)) (middleFace_vars hs hm)
  have haL := C.middle_lower_slopes_ne_of_factor hMA hvars rfl hs h5 hirr hNo
    (by decide) hd
  have ha0 := middle_upperFour_slope_ne_residue P h hP hMA hvars hGA hs h5 hirr hNo hAll
    hd hD2 hnot15
  have ha1 := middle_upperOne_slope_ne_residue H hP hMA hvars hGA rfl hs h5 hirr hNo
    hAll hd hD2
  have hT1 : C.D 9 (C.upRoot P 0) = 0 := by
    apply CubeRootDerivative.zero_of_terms
    intro k
    exact mul_eq_zero.mpr
      (Or.inr (C.middle_D9_upperOne_zero_of_dvd_D6 hMA rfl hs (haL 1) hd k))
  have he := C.upper_root_eq_of_slope hMA hGA haL ha0 ha1
  have hT0 : C.D 9 (C.upRoot P 3) = 0 := by rw [he]; exact hT1
  have hrow (k : Fin 8) : C.D 9 (C.upN P 3 k) =
      if k = 2 then 1 else if k = 6 then C.D 9 (C.root P 3) else 0 := by
    fin_cases k
    · exact (C.D_X hf9 4).trans (by simp)
    · exact (C.D_X hf9 7).trans (by simp)
    · exact (C.D_X hf9 9).trans (by simp)
    · exact (C.D_X hf9 10).trans (by simp)
    · exact C.middle_D_nine_root_one hMA rfl hs (haL 1) hd
    · exact C.D_root_out_any hMA hf9 (by decide)
    · rfl
    · exact map_zero _
  have hdif := CubeRootDerivative.formula (C.D 9) (C.upN P 3) P
  change C.D 9 (C.upRoot P 3) = _ at hdif
  rw [hT0] at hdif
  have hsum : (∑ k : Fin 8, aeval (C.upN P 3) (splitDet P k) *
      C.D 9 (C.upN P 3 k)) = 0 := by
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hdif.symm).resolve_right (pow_ne_zero 2 ha0))
  have htwo : aeval (C.upN P 3) (splitDet P 2) +
      aeval (C.upN P 3) (splitDet P 6) * C.D 9 (C.root P 3) = 0 := by
    simpa [Fin.sum_univ_succ, hrow] using hsum
  rw [C.D_root hf9 (haL 3)] at htwo
  field_simp [haL 3] at htwo
  linear_combination htwo

/-- The actual upper ratio equals the lower derivative fraction. Both
denominators are supplied as nonzero facts, not inferred from total division. -/
theorem middle_upperFour_ratio_pullback_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) :
    let H := rename (faceMap 1) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
    let C := ofPrime H
    aeval (C.upN P 3) (splitDet P 6) ≠ 0 ∧ C.aL P 3 ≠ 0 ∧
      aeval (C.upN P 3) (splitDet P 2) / aeval (C.upN P 3) (splitDet P 6) =
        C.ψ (lowerW (evalP P) 9 3) / C.aL P 3 ^ 2 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  intro C
  have hD6 := middle_upperFour_splitDet_ne_residue P h hP hMA hvars hGA hs h5 hirr hNo hAll
    hd hD2 hnot15 (by decide : (6 : Fin 8) ≠ 7)
  change aeval (C.upN P 3) (splitDet P 6) ≠ 0 at hD6
  have ha := C.middle_lower_slopes_ne_of_factor hMA hvars rfl hs h5 hirr hNo (by decide) hd 3
  refine ⟨hD6, ha, (div_eq_div_iff hD6 (pow_ne_zero 2 ha)).mpr ?_⟩
  have hc : aeval (C.upN P 3) (splitDet P 2) * C.aL P 3 ^ 2 =
      aeval (C.upN P 3) (splitDet P 6) * C.ψ (lowerW (evalP P) 9 3) :=
    middle_upperFour_ratio_cross_residue P h hP hMA hvars hGA hs h5 hirr hNo hAll hd hD2 hnot15
  exact hc.trans (mul_comm _ _)

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
