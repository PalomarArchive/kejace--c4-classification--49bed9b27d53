/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleSupportReduction

/-!
# The fourth upper cube after middle-face support reduction

The actual support reduction and the private pair supply a triangular
chart on the fourth upper cube. The implicit raw0 direction moves raw7.
All seven inputs remain independent, with no parametrization assumption.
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

/-- Every nonzero polynomial omitting slot seven survives on the fourth
upper cube of the actual middle nonedge residue field. -/
theorem middle_upperFour_seven_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5})
    {Q : MvPolynomial (Fin 8) K} (hQ : Q ≠ 0) (hQ7 : (7 : Fin 8) ∉ Q.vars) :
    let H := rename (faceMap 1) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
    aeval ((ofPrime H).upN P 3) Q ≠ 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  obtain ⟨hs', h0, _⟩ :=
    middle_face_support_reduced P h hP hMA hvars hGA hs h5 hirr hNo hAll hd hD2 hnot15
  have hhs : C.h.vars ⊆ {0, 1, 7} := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (vars_rename (faceMap 1) h hi)
    have hm := hs' hj
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h7 := middleFace_active h5
  have h0H : (0 : Fin 11) ∈ H.vars := by
    rw [vars_rename_inj (faceMap_injective 1)]
    exact mem_image.mpr ⟨0, h0, rfl⟩
  have hp := psi_pderiv_ne_zero H h7
  have hf (w : Fin 11) (hw : w ∉ ({0, 1, 7} : Finset _)) : w ∉ C.h.vars :=
    fun hm ↦ hw (hhs hm)
  have hx (w : Fin 11) (hw : w ∉ ({0, 1, 7} : Finset _))
      (v : Fin 11) (hv : v ≠ w) : C.D w (C.ψ (X v)) = 0 := by
    rw [C.D_X (hf w hw), ite_eq_right hv]
  have haL := C.middle_lower_slopes_ne_of_factor hMA hvars rfl hs h5 hirr hNo
    (by decide) hd
  have hr1 : C.D 2 (C.root P 1) ≠ 0 := by
    intro hz
    exact hD2 ((C.middle_D_root_eq_zero_iff hMA rfl hs (Or.inl rfl)
      (j := 2) (hf 2 (by decide)) (haL 1)).mp hz)
  have hr2 : C.D 3 (C.root P 2) ≠ 0 := by
    intro hz
    exact hD2 ((C.middle_D_root_eq_zero_iff hMA rfl hs (Or.inr rfl)
      (j := 2) (hf 3 (by decide)) (haL 2)).mp hz)
  let τ := coordinateDeriv H 7 0
  have htX (j : Fin 11) (hj7 : j ≠ 7) (hj0 : j ≠ 0) : τ (C.ψ (X j)) = 0 :=
    (coordinateDeriv_X H 7 0 hp hj7).trans (ite_eq_right hj0)
  have ht7 : τ (C.ψ (X 7)) ≠ 0 := by
    rw [coordinateDeriv_pivot H 7 0 hp (by decide)]
    exact div_ne_zero (neg_ne_zero.mpr (psi_pderiv_ne_zero H h0H)) hp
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
  let δ : Fin 8 → Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})) :=
    ![C.D 4, τ, C.D 9, C.D 10, C.D 2, C.D 3, C.D 8, 0]
  have htri : TriOK δ (C.upN P 3) [6, 1, 4, 5, 2, 3, 0] := by
    refine ⟨C.D_root_ne (hf 8 (by decide)) (haL 3)
      (C.W_ne hP hMA hvars h7 (by decide) (by decide)), ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hx 8 (by decide) 7 (by decide)
      · exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
      · exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
      · exact hx 8 (by decide) 9 (by decide)
      · exact hx 8 (by decide) 10 (by decide)
      · exact hx 8 (by decide) 4 (by decide)
    refine ⟨ht7, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · exact ht1
      · exact ht2
      · exact htX 9 (by decide) (by decide)
      · exact htX 10 (by decide) (by decide)
      · exact htX 4 (by decide) (by decide)
    refine ⟨hr1, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact C.D_root_out_any hMA (hf 2 (by decide)) (by decide)
      · exact hx 2 (by decide) 9 (by decide)
      · exact hx 2 (by decide) 10 (by decide)
      · exact hx 2 (by decide) 4 (by decide)
    refine ⟨hr2, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact hx 3 (by decide) 9 (by decide)
      · exact hx 3 (by decide) 10 (by decide)
      · exact hx 3 (by decide) 4 (by decide)
    refine ⟨by
      change C.D 9 (C.ψ (X 9)) ≠ 0
      simp [C.D_X (hf 9 (by decide))], ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact hx 9 (by decide) 10 (by decide)
      · exact hx 9 (by decide) 4 (by decide)
    refine ⟨by
      change C.D 10 (C.ψ (X 10)) ≠ 0
      simp [C.D_X (hf 10 (by decide))], ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl
      exact hx 10 (by decide) 4 (by decide)
    exact ⟨by
      change C.D 4 (C.ψ (X 4)) ≠ 0
      simp [C.D_X (hf 4 (by decide))], by simp, trivial⟩
  have hv : Q.vars ⊆ ([6, 1, 4, 5, 2, 3, 0] : List (Fin 8)).toFinset := by
    intro k hk
    have hk7 : k ≠ 7 := fun e ↦ hQ7 (e ▸ hk)
    fin_cases k <;> simp_all
  exact aeval_ne_zero_of_tri δ _ _ (by decide) htri hQ hv

/-- All seven split determinants survive on the fourth upper cube. -/
theorem middle_upperFour_splitDet_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) {k : Fin 8} (hk : k ≠ 7) :
    let H := rename (faceMap 1) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
    aeval ((ofPrime H).upN P 3) (splitDet P k) ≠ 0 :=
  middle_upperFour_seven_ne_residue P h hP hMA hvars hGA hs h5 hirr hNo hAll hd hD2 hnot15
    (splitDet_ne_zero_of_irrFull hP hMA hvars hk) (notMem_vars_splitDet_seven hMA k)

/-- The fourth upper cube has a surviving affine slope on this branch. -/
theorem middle_upperFour_slope_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) :
    let H := rename (faceMap 1) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
    aeval ((ofPrime H).upN P 3) (pderiv 7 P) ≠ 0 :=
  middle_upperFour_seven_ne_residue P h hP hMA hvars hGA hs h5 hirr hNo hAll hd hD2 hnot15
    (pderiv_ne_zero_of_mem_vars (by rw [hvars]; exact mem_univ _))
    (notMem_vars_pderiv_of_deg_le_one (hMA 7))

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
