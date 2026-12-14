/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleEscape

/-!
# Original middle-face derivative reduction

Once the original face factor uses only slots0 and5, the free raw1
velocity kills the fourth upper cube. Comparing this velocity on the
common field K(raw8,root0) with raw5 forces the first private root to
omit its second input. The same original h therefore divides D4.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- An actual endpoint-supported middle divisor also divides D4. -/
theorem middle_dvd_D4_of_support_zero_five (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs05 : h.vars ⊆ {0, 5}) (h0 : (0 : Fin 8) ∈ h.vars) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2) : h ∣ splitDet P 4 := by
  let H := rename (faceMap 1) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  have hs : h.vars ⊆ {0, 1, 3, 5} := hs05.trans (by decide)
  have hnot15 : ¬ h.vars ⊆ {1, 5} := fun hm ↦
    (by decide : (0 : Fin 8) ∉ ({1, 5} : Finset _)) (hm h0)
  have hhs : C.h.vars ⊆ {0, 7} := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (vars_rename (faceMap 1) h hi)
    have hm := hs05 hj
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> decide
  have hf (w : Fin 11) (hw : w ∉ ({0, 7} : Finset _)) : w ∉ C.h.vars :=
    fun hm ↦ hw (hhs hm)
  have hx (w : Fin 11) (hw : w ∉ ({0, 7} : Finset _))
      (j : Fin 11) (hj : j ≠ w) : C.D w (C.ψ (X j)) = 0 :=
    (C.D_X (hf w hw) j).trans (ite_eq_right hj)
  obtain ⟨haL, hA⟩ := C.middle_finite_face_chart hP hMA hvars rfl hs h5 hirr hNo hAll
    (by decide) hd
  have ha3 := middle_upperFour_slope_ne_residue P h hP hMA hvars hGA hs h5 hirr hNo hAll
    hd hD2 hnot15
  have he := C.upper_root_eq_of_slope hMA hGA haL ha3 (hA 2 (Or.inr rfl))
  have hA0 := middle_upperOne_slope_ne_residue H hP hMA hvars hGA rfl
    hs h5 hirr hNo hAll hd hD2
  obtain ⟨_, _, a, b, _, _, _, _, ⟨_, hr1⟩, ⟨_, hr2⟩, _⟩ :=
    middle_paired_roots_of_upperOne_slope_residue H hP hMA hvars hGA rfl hs h5 hirr hNo hd hA0
  have hv1 : C.D 1 (C.root P 1) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin (C.D 1) (s := Set.range C.middleLowerOnePair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hx 1 (by decide) 2 (by decide)
      · exact hx 1 (by decide) 5 (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, hr1⟩
  have hv2 : C.D 1 (C.root P 2) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin (C.D 1) (s := Set.range C.middleLowerTwoPair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hx 1 (by decide) 3 (by decide)
      · exact hx 1 (by decide) 6 (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, hr2⟩
  have hT1 : C.D 1 (C.upRoot P 2) = 0 := by
    rw [← he]
    apply CubeRootDerivative.zero_of_terms
    intro k
    apply mul_eq_zero.mpr
    apply Or.inr
    fin_cases k
    · exact hx 1 (by decide) 4 (by decide)
    · exact hx 1 (by decide) 7 (by decide)
    · exact hx 1 (by decide) 9 (by decide)
    · exact hx 1 (by decide) 10 (by decide)
    · exact hv1
    · exact hv2
    · exact C.D_root_out_any hMA (hf 1 (by decide)) (by decide)
    · exact map_zero _
  have hm := middle_common_upper_output_mem_residue H hP hMA hvars hGA rfl hs h5 hirr hNo
    hAll hd hA0
  have hc := derivation_compare_on_pair (C.D 5) (C.D 1) (C.middleUpperCommonPair P) hm
    (hx 5 (by decide) 8 (by decide)) (hx 1 (by decide) 8 (by decide))
    (C.D_root_ne (hf 1 (by decide)) (haL 0)
      (C.W_ne hP hMA hvars (middleFace_active h5) (by decide) (by decide)))
  have hT5 : C.D 5 (C.upRoot P 2) = 0 := by rw [hc, hT1, mul_zero]
  have hsingle (k : Fin 8) (hk : k ≠ 4) : C.D 5 (C.upN P 3 k) = 0 := by
    fin_cases k
    · exact hx 5 (by decide) 4 (by decide)
    · exact hx 5 (by decide) 7 (by decide)
    · exact hx 5 (by decide) 9 (by decide)
    · exact hx 5 (by decide) 10 (by decide)
    · exact (hk rfl).elim
    · exact C.D_root_out_any hMA (hf 5 (by decide)) (by decide)
    · exact C.D_root_out_any hMA (hf 5 (by decide)) (by decide)
    · exact map_zero _
  have hD4 := middle_upperFour_splitDet_ne_residue P h hP hMA hvars hGA hs h5 hirr hNo
    hAll hd hD2 hnot15 (by decide : (4 : Fin 8) ≠ 7)
  have hv5 : C.D 5 (C.root P 1) = 0 := by
    by_contra hn
    have hne := CubeRootDerivative.ne_of_single (C.D 5) (C.upN P 3) P 4 hsingle hn hD4 ha3
    change C.D 5 (C.upRoot P 3) ≠ 0 at hne
    exact hne (he.symm ▸ hT5)
  exact (C.middle_D_root_eq_zero_iff hMA rfl hs (Or.inl rfl)
    (j := 4) (hf 5 (by decide)) (haL 1)).mp hv5

/-- Under non-E2, every original nonedge middle divisor also divides D4. -/
theorem middle_dvd_D4_of_not_escape (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) (hE2 : ¬ EscapeE2 P) : h ∣ splitDet P 4 := by
  have hv := middle_face_support_eq_zero_five P h hP hMA hvars hGA hs h5 hirr hNo hAll
    hd hD2 hnot15 hE2
  exact middle_dvd_D4_of_support_zero_five P h hP hMA hvars hGA
    (by rw [hv]) (by rw [hv]; decide) h5 hirr hNo hAll hd hD2

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
