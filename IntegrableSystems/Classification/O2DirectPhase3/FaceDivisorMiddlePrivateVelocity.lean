/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleRatioPullback
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorPrivateVelocity

/-!
# Private velocities on the reduced middle face

If the original factor uses slot one, the implicit x1 derivative moves
only raw7 in upper cube four. The common upper output therefore moves.
Since it belongs to K(raw8,root0), comparison of derivations forces both
private lower velocities to be nonzero. These are the two nonzero velocities
used in the middle-face derivative elimination.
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

/-- An active first face coordinate forces both private lower velocities
to survive. These are actual residue-field derivatives. -/
theorem middle_private_velocities_ne_of_face_one_active (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) (h1 : (1 : Fin 8) ∈ h.vars) :
    let H := rename (faceMap 1) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
    let C := ofPrime H
    C.D 5 (C.root P 1) ≠ 0 ∧ C.D 6 (C.root P 2) ≠ 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  have hhs : C.h.vars ⊆ {0, 1, 4, 7} := middleFace_vars hs
  have h7 := middleFace_active h5
  have hp := psi_pderiv_ne_zero H h7
  have hf (w : Fin 11) (hw : w ∉ ({0, 1, 4, 7} : Finset _)) : w ∉ C.h.vars :=
    fun hm ↦ hw (hhs hm)
  let τ := coordinateDeriv H 7 1
  have htX (j : Fin 11) (hj7 : j ≠ 7) (hj1 : j ≠ 1) : τ (C.ψ (X j)) = 0 :=
    (coordinateDeriv_X H 7 1 hp hj7).trans (ite_eq_right hj1)
  have h1H : (1 : Fin 11) ∈ H.vars := by
    rw [vars_rename_inj (faceMap_injective 1)]
    exact mem_image.mpr ⟨1, h1, rfl⟩
  have ht7 : τ (C.ψ (X 7)) ≠ 0 := by
    rw [coordinateDeriv_pivot H 7 1 hp (by decide)]
    exact div_ne_zero (neg_ne_zero.mpr (psi_pderiv_ne_zero H h1H)) hp
  have hA0 := middle_upperOne_slope_ne_residue H hP hMA hvars hGA rfl
    hs h5 hirr hNo hAll hd hD2
  obtain ⟨_, _, a, b, _, _, _, _, ⟨_, he1⟩, ⟨_, he2⟩, _⟩ :=
    middle_paired_roots_of_upperOne_slope_residue H hP hMA hvars hGA rfl hs h5 hirr hNo hd hA0
  have ht1 : τ (C.root P 1) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin τ (s := Set.range C.middleLowerOnePair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact htX 2 (by decide) (by decide)
      · exact htX 5 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, he1⟩
  have ht2 : τ (C.root P 2) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin τ (s := Set.range C.middleLowerTwoPair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact htX 3 (by decide) (by decide)
      · exact htX 6 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, he2⟩
  have htup (k : Fin 8) (hk : k ≠ 1) : τ (C.upN P 3 k) = 0 := by
    fin_cases k
    · exact htX 4 (by decide) (by decide)
    · exact (hk rfl).elim
    · exact htX 9 (by decide) (by decide)
    · exact htX 10 (by decide) (by decide)
    · exact ht1
    · exact ht2
    · exact coordinateDeriv_root_out H 7 1 hp hMA (by decide) (by decide)
    · exact map_zero _
  obtain ⟨haL, hA⟩ := C.middle_finite_face_chart hP hMA hvars rfl hs h5 hirr hNo hAll
    (by decide) hd
  have ha3 := middle_upperFour_slope_ne_residue P h hP hMA hvars hGA hs h5 hirr hNo hAll
    hd hD2 hnot15
  have hD1 := middle_upperFour_splitDet_ne_residue P h hP hMA hvars hGA hs h5 hirr hNo hAll
    hd hD2 hnot15 (by decide : (1 : Fin 8) ≠ 7)
  have hT3 : τ (C.upRoot P 3) ≠ 0 :=
    CubeRootDerivative.ne_of_single τ _ P 1 htup ht7 hD1 ha3
  have he := C.upper_root_eq_of_slope hMA hGA haL ha3 (hA 2 (Or.inr rfl))
  have hT : τ (C.upRoot P 2) ≠ 0 := by rwa [he] at hT3
  have hm := middle_common_upper_output_mem_residue H hP hMA hvars hGA rfl hs h5 hirr hNo
    hAll hd hA0
  have hv5 : C.D 5 (C.upRoot P 2) ≠ 0 := by
    have hc := derivation_compare_on_pair τ (C.D 5) (C.middleUpperCommonPair P) hm
      (htX 8 (by decide) (by decide))
      ((C.D_X (hf 5 (by decide)) 8).trans (ite_eq_right (by decide)))
      (C.D_root_ne (hf 5 (by decide)) (haL 0)
        (C.W_ne hP hMA hvars h7 (by decide) (by decide)))
    intro hz
    apply hT
    rw [hc, hz, mul_zero]
  have hv6 : C.D 6 (C.upRoot P 2) ≠ 0 := by
    have hc := derivation_compare_on_pair τ (C.D 6) (C.middleUpperCommonPair P) hm
      (htX 8 (by decide) (by decide))
      ((C.D_X (hf 6 (by decide)) 8).trans (ite_eq_right (by decide)))
      (C.D_root_ne (hf 6 (by decide)) (haL 0)
        (C.W_ne hP hMA hvars h7 (by decide) (by decide)))
    intro hz
    apply hT
    rw [hc, hz, mul_zero]
  constructor
  · intro hz
    apply hv5
    rw [← he]
    apply CubeRootDerivative.zero_of_terms
    intro k
    apply mul_eq_zero.mpr
    apply Or.inr
    fin_cases k
    · exact (C.D_X (hf 5 (by decide)) 4).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 5 (by decide)) 7).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 5 (by decide)) 9).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 5 (by decide)) 10).trans (ite_eq_right (by decide))
    · exact hz
    · exact C.D_root_out_any hMA (hf 5 (by decide)) (by decide)
    · exact C.D_root_out_any hMA (hf 5 (by decide)) (by decide)
    · exact map_zero _
  · intro hz
    apply hv6
    rw [← he]
    apply CubeRootDerivative.zero_of_terms
    intro k
    apply mul_eq_zero.mpr
    apply Or.inr
    fin_cases k
    · exact (C.D_X (hf 6 (by decide)) 4).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 6 (by decide)) 7).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 6 (by decide)) 9).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 6 (by decide)) 10).trans (ite_eq_right (by decide))
    · exact C.D_root_out_any hMA (hf 6 (by decide)) (by decide)
    · exact hz
    · exact C.D_root_out_any hMA (hf 6 (by decide)) (by decide)
    · exact map_zero _

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
