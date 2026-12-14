/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorUpperPairField
public import IntegrableSystems.Classification.O2DirectPhase3.UpperPairPolynomials

/-!
# A reduced separately affine pair for the actual common upper output

The actual field-membership theorem and the original upper cube's degree
bounds give a separately affine pair over K. Coefficient specialization
precedes gcd reduction, avoiding any claim that multivariate coprimality
is a Bezout identity or is preserved under arbitrary specialization.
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

namespace Context

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (C : Context K L)

/-- The original upper cube supplies a bounded quotient over the
temporary coefficient field once the private graph value belongs to it. -/
theorem upperRoot_exists_affine_pair {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hr : C.root P 1 ∈ C.upperPairCoefficientField P)
    (ha : aeval (C.upN P 3) (pderiv 7 P) ≠ 0) :
    ∃ a b : MvPolynomial (Fin 2) (C.upperPairCoefficientField P),
      b ≠ 0 ∧ aeval (C.upperCommonPair P) b ≠ 0 ∧
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      C.upRoot P 3 = aeval (C.upperCommonPair P) a / aeval (C.upperCommonPair P) b := by
  let c : Fin 5 → C.upperPairCoefficientField P :=
    ![⟨C.upperPairCoefficientCoordinates P 0, C.mem_upperPairCoefficientField_coord P 0⟩,
      ⟨C.upperPairCoefficientCoordinates P 1, C.mem_upperPairCoefficientField_coord P 1⟩,
      ⟨C.upperPairCoefficientCoordinates P 2, C.mem_upperPairCoefficientField_coord P 2⟩,
      ⟨C.root P 1, hr⟩,
      ⟨C.upperPairCoefficientCoordinates P 3, C.mem_upperPairCoefficientField_coord P 3⟩]
  have he : UpperPairPolynomials.point c (C.upperCommonPair P) = C.upN P 3 := by
    funext i
    fin_cases i <;> rfl
  simpa only [he, upRoot] using UpperPairPolynomials.exists_affine_pair c (C.upperCommonPair P)
    hMA (by rwa [he])

end Context

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- The common upper root has a reduced separately affine pair over K,
with all polynomial and evaluated denominator conditions discharged. -/
theorem common_upper_output_reduced_affine_residue (P h : MvPolynomial (Fin 8) K)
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
    ∃ a b : MvPolynomial (Fin 2) K,
      b ≠ 0 ∧ aeval (C.upperCommonPair P) b ≠ 0 ∧ IsRelPrime a b ∧
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      C.upRoot P 3 = aeval (C.upperCommonPair P) a / aeval (C.upperCommonPair P) b := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  have hm := common_upper_output_mem_residue P h hP hMA hvars hGA hs h4 hirr hNo
    hAll hd hD3 hnot24
  change C.upRoot P 3 ∈ IntermediateField.adjoin K (Set.range (C.upperCommonPair P)) at hm
  obtain ⟨u, v, hv, huv⟩ : ∃ u v : MvPolynomial (Fin 2) K,
      aeval (C.upperCommonPair P) v ≠ 0 ∧
      C.upRoot P 3 = aeval (C.upperCommonPair P) u / aeval (C.upperCommonPair P) v := by
    by_cases hz : C.upRoot P 3 = 0
    · exact ⟨0, 1, by simp, by simpa using hz⟩
    obtain ⟨u, v, he⟩ := (IntermediateField.mem_adjoin_range_iff K _ _).mp hm
    refine ⟨u, v, ?_, he⟩
    intro hv
    exact hz (by simpa only [hv, div_zero] using he)
  obtain ⟨p, q, _, _, _, _, _, _, _, hr1, _⟩ :=
    paired_private_roots_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  have ha := (C.finite_face_chart hP hMA hvars rfl hs h4 hirr hNo hAll
    (by decide) hd).2 3 (Or.inr rfl)
  obtain ⟨a, b, _, hb, ha', hb', hab⟩ := C.upperRoot_exists_affine_pair hMA
    (C.lowerOne_mem_upperPairCoefficientField hr1) ha
  have ht := C.upperCommonPair_algebraicIndependent hP hMA hvars
    (firstFace_vars hs) (firstFace_active h4)
  obtain ⟨a₀, b₀, hb₀, _, ha₀, hb₀deg, he₀⟩ :=
    FieldSpecialization.exists_bounded_base_quotient (C.upperCommonPair P) ht
      (C.upRoot P 3) u v hv huv a b hb hab (fun _ ↦ 1) (fun _ ↦ 1) ha' hb'
  have htK : AlgebraicIndependent K (C.upperCommonPair P) :=
    ht.restrictScalars (algebraMap K (C.upperPairCoefficientField P)).injective
  obtain ⟨a₁, b₁, hb₁, hb₁L, hcop, _, hquot, ha₁, hb₁deg⟩ :=
    ReducedPolynomialPair.exists_reduced_separatelyAffine_pair_eval_div
      (aeval (C.upperCommonPair P)).toRingHom htK hb₀ ha₀ hb₀deg
  exact ⟨a₁, b₁, hb₁, hb₁L, hcop, ha₁, hb₁deg, he₀.trans hquot⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
