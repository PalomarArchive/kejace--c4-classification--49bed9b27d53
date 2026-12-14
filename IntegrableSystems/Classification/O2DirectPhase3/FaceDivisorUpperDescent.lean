/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.UpperPrivateGraph

/-!
# The actual common upper output lies in the common two-input field

The checked private graph gives two lower roots with the same quotient.
Its transferred factor kills the fifth split determinant on upper cube
three; the moving-entry calculation kills it on upper cube four. Affine
ratio descent removes the fifth input on each cube. Generic agreement
then places their common root in the intersection of the two private
fields, namely K(x34,y234).

This theorem uses NoE3All to ensure finite upper slopes. It does not yet
assert separate affine degree bounds for the new two-input quotient, nor
the face-type propagation theorem.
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

variable {K : Type*} [Field K]

namespace Context

variable {L : Type*} [Field L] [Algebra K L] (C : Context K L)

/-- The same private graph annihilates the third upper determinant. -/
theorem splitDet5_upperThree_zero_of_graph
    {P : MvPolynomial (Fin 8) K} {a b : MvPolynomial (Fin 2) K}
    (hb : aeval C.lowerZeroPair b ≠ 0)
    (hr : C.root P 0 = aeval C.lowerZeroPair a / aeval C.lowerZeroPair b)
    (hdg : rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ splitDet P 5) :
    aeval (C.upN P 2) (splitDet P 5) = 0 := by
  have hz : aeval (C.upN P 2) (rename ![0, 2, 4] (RationalGraphThree.graph a b)) = 0 := by
    rw [aeval_rename]
    have ht : C.upN P 2 ∘ ![0, 2, 4] =
        (![C.ψ (X 3), C.ψ (X 8), C.root P 0] : Fin 3 → L) := by
      funext i
      fin_cases i <;> rfl
    rw [ht, RationalGraphThree.graph]
    simp only [map_sub, map_mul, aeval_X, Matrix.cons_val_two, aeval_rename]
    have ht2 : (![C.ψ (X 3), C.ψ (X 8), C.root P 0] : Fin 3 → L) ∘
        Fin.castSucc = C.lowerZeroPair := by
      funext i
      fin_cases i <;> rfl
    rw [ht2]
    change aeval C.lowerZeroPair b * C.root P 0 - aeval C.lowerZeroPair a = 0
    rw [hr]
    field_simp [hb]
    ring
  obtain ⟨q, hq⟩ := hdg
  rw [hq, map_mul, hz, zero_mul]

end Context

variable [CharZero K] [IsAlgClosed K]

/-- The common upper root is a rational function of x34 and y234, derived
from the actual face divisor and cube hypotheses, with no supplied
rational-expression or field-membership premise. -/
theorem common_upper_output_mem_residue (P h : MvPolynomial (Fin 8) K)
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
    C.upRoot P 3 ∈ IntermediateField.adjoin K (Set.range (C.upperCommonPair P)) := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  obtain ⟨a, b, _hb, _hcop, _ha', _hb', hb0, _hb1, hr0, hr1,
    _hi, _hdeg, _hact, _hdeg2, hdg⟩ :=
    paired_private_roots_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  obtain ⟨haL, hA⟩ := C.finite_face_chart hP hMA hvars rfl hs h4 hirr hNo hAll
    (by decide) hd
  have ha2 := hA 2 (Or.inl rfl)
  have ha3 := hA 3 (Or.inr rfl)
  have he := C.upper_root_eq_of_slope hMA hGA haL ha2 ha3
  have hz2 := C.splitDet5_upperThree_zero_of_graph hb0 hr0 hdg
  have hz3 := splitDet5_upperFour_zero_residue P h hP hMA hvars hGA hs h4 hirr
    hNo hd hD3 hnot24
  have hm2 : C.upRoot P 2 ∈ IntermediateField.adjoin K
      (Set.range (Sum.elim C.upperThreePrivate (C.upperCommonPair P))) := by
    apply AffineRatioDescent.cube_root_mem_of_splitDet_zero _ _ hMA 5 ?_ ha2 hz2
    rw [C.upN_three_eq_graphPoint hr0]
    exact UpperPrivateGraph.point_mem_except_five _ _ _ a b
  have hm3 : C.upRoot P 3 ∈ IntermediateField.adjoin K
      (Set.range (Sum.elim C.upperFourPrivate (C.upperCommonPair P))) := by
    apply AffineRatioDescent.cube_root_mem_of_splitDet_zero _ _ hMA 5 ?_ ha3 hz3
    rw [C.upN_four_eq_graphPoint hr1]
    exact UpperPrivateGraph.point_mem_except_five _ _ _ a b
  apply IndependentFieldIntersection.mem_common_of_mem_both
    C.upperFourPrivate C.upperThreePrivate (C.upperCommonPair P)
    (upper_private_common_independent H (firstFace_active h4) hP hMA hvars) hm3
  exact he ▸ hm2

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
