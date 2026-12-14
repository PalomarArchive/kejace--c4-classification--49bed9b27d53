/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorUpperOne

/-!
# Pulling an upper split-determinant ratio back to a lower cube

The x13 derivative kills the common upper root on the main branch. On
upper cube one, it moves only slots two and six. The resulting identity
expresses D2/D6 there using the lower cube 134. This is the first identity
of private-graph Theorem A; the later variable elimination remains separate.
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
theorem upperOne_ratio_cross_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    aeval (C.upN P 0) (splitDet P 2) * C.aL P 2 ^ 2 =
      aeval (C.upN P 0) (splitDet P 6) * C.ψ (lowerW (evalP P) 6 2) := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  have hf6 : (6 : Fin 11) ∉ C.h.vars := fun hm ↦
    (by decide : (6 : Fin 11) ∉ ({0, 1, 2, 5} : Finset _)) (firstFace_vars hs hm)
  have haL := C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd
  have ha0 := upperOne_slope_ne_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll
    hd hD3 hnot24
  have ha1 := upperTwo_slope_ne_residue P h hP hMA hvars hs h4 hirr hNo
    (by decide) hd hD3 hnot24
  have hT1 : C.D 6 (C.upRoot P 1) = 0 := by
    apply CubeRootDerivative.zero_of_terms
    intro k
    exact mul_eq_zero.mpr (Or.inr (C.D6_upperTwo_zero hMA rfl hs (haL 0) hd k))
  have he := C.upper_root_eq_of_slope hMA hGA haL ha0 ha1
  have hT0 : C.D 6 (C.upRoot P 0) = 0 := by rw [he]; exact hT1
  have hrow (k : Fin 8) : C.D 6 (C.upN P 0 k) =
      if k = 2 then 1 else if k = 6 then C.D 6 (C.root P 2) else 0 := by
    fin_cases k
    · exact (C.D_X hf6 1).trans (by simp)
    · exact (C.D_X hf6 5).trans (by simp)
    · exact (C.D_X hf6 6).trans (by simp)
    · exact (C.D_X hf6 7).trans (by simp)
    · exact C.D6_root_zero hMA rfl hs (haL 0) hd
    · exact C.D_root_out_any hMA hf6 (by decide)
    · rfl
    · exact map_zero _
  have hdif := CubeRootDerivative.formula (C.D 6) (C.upN P 0) P
  change C.D 6 (C.upRoot P 0) = _ at hdif
  rw [hT0] at hdif
  have hsum : (∑ k : Fin 8, aeval (C.upN P 0) (splitDet P k) *
      C.D 6 (C.upN P 0 k)) = 0 := by
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hdif.symm).resolve_right (pow_ne_zero 2 ha0))
  have htwo : aeval (C.upN P 0) (splitDet P 2) +
      aeval (C.upN P 0) (splitDet P 6) * C.D 6 (C.root P 2) = 0 := by
    simpa [Fin.sum_univ_succ, hrow] using hsum
  rw [C.D_root hf6 (haL 2)] at htwo
  field_simp [haL 2] at htwo
  linear_combination htwo

/-- The actual upper ratio equals the lower derivative fraction. Both
denominators are supplied as nonzero facts, not inferred from total division. -/
theorem upperOne_ratio_pullback_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    aeval (C.upN P 0) (splitDet P 6) ≠ 0 ∧ C.aL P 2 ≠ 0 ∧
      aeval (C.upN P 0) (splitDet P 2) / aeval (C.upN P 0) (splitDet P 6) =
        C.ψ (lowerW (evalP P) 6 2) / C.aL P 2 ^ 2 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  intro C
  have hD6 := upperOne_splitDet_ne_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll
    hd hD3 hnot24 (by decide : (6 : Fin 8) ≠ 7)
  change aeval (C.upN P 0) (splitDet P 6) ≠ 0 at hD6
  have ha := C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd 2
  refine ⟨hD6, ha, (div_eq_div_iff hD6 (pow_ne_zero 2 ha)).mpr ?_⟩
  have hc : aeval (C.upN P 0) (splitDet P 2) * C.aL P 2 ^ 2 =
      aeval (C.upN P 0) (splitDet P 6) * C.ψ (lowerW (evalP P) 6 2) :=
    upperOne_ratio_cross_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll hd hD3 hnot24
  exact hc.trans (mul_comm _ _)

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
