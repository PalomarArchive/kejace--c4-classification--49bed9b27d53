/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorRatioPullback

/-!
# Private velocities on the three-slot main branch

If the original factor uses slot two, the implicit x2 derivative moves
only x12 in upper cube one. The common upper output therefore moves.
Since it belongs to K(x34,y234), comparison of derivations forces both
private lower velocities to be nonzero. This is the direction of the
activity dichotomy needed for private-graph Theorem A.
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

/-- Two derivations killing the first generator are proportional on its
two-generator rational field if the second derivation moves the other generator. -/
theorem derivation_compare_on_pair {K L : Type*} [Field K] [Field L] [Algebra K L]
    (δ ε : Derivation K L L) (z : Fin 2 → L) {T : L}
    (hT : T ∈ IntermediateField.adjoin K (Set.range z))
    (hd : δ (z 0) = 0) (he : ε (z 0) = 0) (hv : ε (z 1) ≠ 0) :
    δ T = (δ (z 1) / ε (z 1)) * ε T := by
  let θ := δ - (δ (z 1) / ε (z 1)) • ε
  have hz : θ T = 0 := by
    apply DerivationAdjoin.zero_on_adjoin θ (s := Set.range z) _ hT
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change δ (z 0) - (δ (z 1) / ε (z 1)) * ε (z 0) = 0
      rw [hd, he, mul_zero, sub_self]
    · change δ (z 1) - (δ (z 1) / ε (z 1)) * ε (z 1) = 0
      rw [div_mul_cancel₀ _ hv, sub_self]
  exact sub_eq_zero.mp hz

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- An active second face coordinate forces both private lower velocities
to survive. These are actual residue-field derivatives. -/
theorem private_velocities_ne_of_face_two_active (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (h2 : (2 : Fin 8) ∈ h.vars) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    C.D 8 (C.root P 0) ≠ 0 ∧ C.D 9 (C.root P 1) ≠ 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  have hhs : C.h.vars ⊆ {0, 1, 2, 5} := firstFace_vars hs
  have h5 := firstFace_active h4
  have hp := psi_pderiv_ne_zero H h5
  have hf (w : Fin 11) (hw : w ∉ ({0, 1, 2, 5} : Finset _)) : w ∉ C.h.vars :=
    fun hm ↦ hw (hhs hm)
  let τ := coordinateDeriv H 5 2
  have htX (j : Fin 11) (hj5 : j ≠ 5) (hj2 : j ≠ 2) : τ (C.ψ (X j)) = 0 :=
    (coordinateDeriv_X H 5 2 hp hj5).trans (ite_eq_right hj2)
  have h2H : (2 : Fin 11) ∈ H.vars := by
    rw [vars_rename_inj (faceMap_injective 0)]
    exact mem_image.mpr ⟨2, h2, rfl⟩
  have ht5 : τ (C.ψ (X 5)) ≠ 0 := by
    rw [coordinateDeriv_pivot H 5 2 hp (by decide)]
    exact div_ne_zero (neg_ne_zero.mpr (psi_pderiv_ne_zero H h2H)) hp
  obtain ⟨a, b, _, _, _, _, _, _, hr0, hr1, _⟩ :=
    paired_private_roots_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  have ht0 : τ (C.root P 0) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin τ (s := Set.range C.lowerZeroPair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact htX 3 (by decide) (by decide)
      · exact htX 8 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, hr0⟩
  have ht1 : τ (C.root P 1) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin τ (s := Set.range C.lowerOnePair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact htX 4 (by decide) (by decide)
      · exact htX 9 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, hr1⟩
  have htup (k : Fin 8) (hk : k ≠ 1) : τ (C.upN P 0 k) = 0 := by
    fin_cases k
    · exact htX 1 (by decide) (by decide)
    · exact (hk rfl).elim
    · exact htX 6 (by decide) (by decide)
    · exact htX 7 (by decide) (by decide)
    · exact ht0
    · exact ht1
    · exact coordinateDeriv_root_out H 5 2 hp hMA (by decide) (by decide)
    · exact map_zero _
  obtain ⟨haL, hA⟩ := C.finite_face_chart hP hMA hvars rfl hs h4 hirr hNo hAll
    (by decide) hd
  have ha0 := upperOne_slope_ne_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll
    hd hD3 hnot24
  have hD1 := upperOne_splitDet_ne_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll
    hd hD3 hnot24 (by decide : (1 : Fin 8) ≠ 7)
  have hT0 : τ (C.upRoot P 0) ≠ 0 :=
    CubeRootDerivative.ne_of_single τ _ P 1 htup ht5 hD1 ha0
  have he := C.upper_root_eq_of_slope hMA hGA haL ha0 (hA 3 (Or.inr rfl))
  have hT : τ (C.upRoot P 3) ≠ 0 := by rwa [he] at hT0
  have hm := common_upper_output_mem_residue P h hP hMA hvars hGA hs h4 hirr hNo
    hAll hd hD3 hnot24
  have hv8 : C.D 8 (C.upRoot P 3) ≠ 0 := by
    have hc := derivation_compare_on_pair τ (C.D 8) (C.upperCommonPair P) hm
      (htX 10 (by decide) (by decide))
      ((C.D_X (hf 8 (by decide)) 10).trans (ite_eq_right (by decide)))
      (C.D_root_ne (hf 8 (by decide)) (haL 3)
        (C.W_ne hP hMA hvars h5 (by decide) (by decide)))
    intro hz
    apply hT
    rw [hc, hz, mul_zero]
  have hv9 : C.D 9 (C.upRoot P 3) ≠ 0 := by
    have hc := derivation_compare_on_pair τ (C.D 9) (C.upperCommonPair P) hm
      (htX 10 (by decide) (by decide))
      ((C.D_X (hf 9 (by decide)) 10).trans (ite_eq_right (by decide)))
      (C.D_root_ne (hf 9 (by decide)) (haL 3)
        (C.W_ne hP hMA hvars h5 (by decide) (by decide)))
    intro hz
    apply hT
    rw [hc, hz, mul_zero]
  constructor
  · intro hz
    apply hv8
    rw [← he]
    apply CubeRootDerivative.zero_of_terms
    intro k
    apply mul_eq_zero.mpr
    apply Or.inr
    fin_cases k
    · exact (C.D_X (hf 8 (by decide)) 1).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 8 (by decide)) 5).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 8 (by decide)) 6).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 8 (by decide)) 7).trans (ite_eq_right (by decide))
    · exact hz
    · exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
    · exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
    · exact map_zero _
  · intro hz
    apply hv9
    rw [← he]
    apply CubeRootDerivative.zero_of_terms
    intro k
    apply mul_eq_zero.mpr
    apply Or.inr
    fin_cases k
    · exact (C.D_X (hf 9 (by decide)) 1).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 9 (by decide)) 5).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 9 (by decide)) 6).trans (ite_eq_right (by decide))
    · exact (C.D_X (hf 9 (by decide)) 7).trans (ite_eq_right (by decide))
    · exact C.D_root_out_any hMA (hf 9 (by decide)) (by decide)
    · exact hz
    · exact C.D_root_out_any hMA (hf 9 (by decide)) (by decide)
    · exact map_zero _

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
