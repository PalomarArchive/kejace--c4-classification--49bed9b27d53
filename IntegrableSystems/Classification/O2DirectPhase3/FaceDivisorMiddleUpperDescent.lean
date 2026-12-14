/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleUpperGraph
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleGraphTransfer
public import IntegrableSystems.Classification.O2DirectPhase3.IndependentFieldIntersection

/-!
# The literal common upper field on the regular middle face

Both middle upper cubes lie on the same reduced graph. Their vanishing
sixth determinants remove the remaining input, and the two independent
private triples intersect only in the common pair `(x23,y123)`.
The actual common upper output therefore belongs to that rational field.
The first upper slope remains explicit to preserve the singular branch.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace Context
variable (C : Context K L)

/-- The transferred graph annihilates D6 on the other actual middle upper cube. -/
theorem middle_splitDet6_upperTwo_zero_of_graph
    {P : MvPolynomial (Fin 8) K} {a b : MvPolynomial (Fin 2) K}
    (hb : aeval C.middleLowerOnePair b ≠ 0)
    (hr : C.root P 1 = aeval C.middleLowerOnePair a / aeval C.middleLowerOnePair b)
    (hdg : rename ![0, 1, 5] (RationalGraphThree.graph a b) ∣ splitDet P 6) :
    aeval (C.upN P 1) (splitDet P 6) = 0 := by
  have hz : aeval (C.upN P 1) (rename ![0, 1, 5] (RationalGraphThree.graph a b)) = 0 := by
    rw [aeval_rename]
    have ht : C.upN P 1 ∘ ![0, 1, 5] =
        (![C.ψ (X 2), C.ψ (X 5), C.root P 1] : Fin 3 → L) := by
      funext i
      fin_cases i <;> rfl
    rw [ht, RationalGraphThree.graph]
    simp only [map_sub, map_mul, aeval_X, Matrix.cons_val_two, aeval_rename]
    have ht2 : (![C.ψ (X 2), C.ψ (X 5), C.root P 1] : Fin 3 → L) ∘
        Fin.castSucc = C.middleLowerOnePair := by
      funext i
      fin_cases i <;> rfl
    rw [ht2]
    change aeval C.middleLowerOnePair b * C.root P 1 - aeval C.middleLowerOnePair a = 0
    rw [hr]
    field_simp [hb]
    ring
  obtain ⟨q, hq⟩ := hdg
  rw [hq, map_mul, hz, zero_mul]

end Context

/-- The common upper value on an actual regular middle face depends only on raw8 and lower0.
All graph, field-intersection, lower-pivot and middle-upper-pivot inputs are derived internally. -/
theorem middle_common_upper_output_mem_residue [IsAlgClosed K] [CharZero K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : H = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6)
    (hA0 : aeval ((ofPrime H).upN P 0) (pderiv 7 P) ≠ 0) :
    (ofPrime H).upRoot P 2 ∈
      IntermediateField.adjoin K (Set.range ((ofPrime H).middleUpperCommonPair P)) := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  obtain ⟨_, _, a, b, hb, hcop, _, _, ⟨hb1, hr1⟩, ⟨hb2, hr2⟩, _⟩ :=
    middle_paired_roots_of_upperOne_slope_residue H hP hMA hvars hGA hC hs h5 hirr hNo hd hA0
  obtain ⟨haL, hAu⟩ := C.middle_finite_face_chart hP hMA hvars hC
    hs h5 hirr hNo hAll (by decide) hd
  have ha1 := hAu 1 (Or.inl rfl)
  have ha2 := hAu 2 (Or.inr rfl)
  have he := C.upper_root_eq_of_slope hMA hGA haL ha1 ha2
  have hz2 := C.middle_splitDet6_upperThree_zero_of_upperOne_slope hP hMA hvars hGA hC
    hs h5 hirr hNo hd hA0
  have hdg := C.middle_lowerTwo_graph_dvd hP hMA hvars hC hs h5 (haL 2) hd hz2 hb hcop hr2
  have hz1 := C.middle_splitDet6_upperTwo_zero_of_graph hb1 hr1 hdg
  have hm1 : C.upRoot P 1 ∈ IntermediateField.adjoin K
      (Set.range (Sum.elim C.middleUpperTwoPrivate (C.middleUpperCommonPair P))) := by
    apply AffineRatioDescent.cube_root_mem_of_splitDet_zero _ _ hMA 6 ?_ ha1 hz1
    rw [C.upN_two_eq_middleGraphPoint hr1]
    exact MiddleUpperPrivateGraph.point_mem_except_six _ _ _ a b
  have hm2 : C.upRoot P 2 ∈ IntermediateField.adjoin K
      (Set.range (Sum.elim C.middleUpperThreePrivate (C.middleUpperCommonPair P))) := by
    apply AffineRatioDescent.cube_root_mem_of_splitDet_zero _ _ hMA 6 ?_ ha2 hz2
    rw [C.upN_three_eq_middleGraphPoint hr2]
    exact MiddleUpperPrivateGraph.point_mem_except_six _ _ _ a b
  have h7 : (7 : Fin 11) ∈ H.vars := by rw [hC]; exact middleFace_active h5
  exact IndependentFieldIntersection.mem_common_of_mem_both
    C.middleUpperTwoPrivate C.middleUpperThreePrivate (C.middleUpperCommonPair P)
    (middle_upper_private_common_independent H h7 hP hMA hvars) (he ▸ hm1) hm2

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
