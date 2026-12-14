/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorSuccessor

/-!
# The first upper cube after main-face support reduction

The private roots and the omission of X1 provide a triangular chart on
the seven inputs of upper cube one. The remaining implicit direction
moves x12 through the active x coordinate of the actual divisor. This
formalizes the chart in private-graph Lemma 5(b), without assuming a
rational parametrization of that divisor.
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

/-- Every nonzero polynomial omitting slot seven survives on the first
upper cube of the actual main-branch residue field. -/
theorem upperOne_seven_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4})
    {Q : MvPolynomial (Fin 8) K} (hQ : Q ≠ 0) (hQ7 : (7 : Fin 8) ∉ Q.vars) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    aeval ((ofPrime H).upN P 0) Q ≠ 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  obtain ⟨hs', h0, _⟩ :=
    main_face_support_reduced P h hP hMA hvars hGA hs h4 hirr hNo hAll hd hD3 hnot24
  have hhs : C.h.vars ⊆ {0, 2, 5} := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (vars_rename (faceMap 0) h hi)
    have hm := hs' hj
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have h5 := firstFace_active h4
  have h0H : (0 : Fin 11) ∈ H.vars := by
    rw [vars_rename_inj (faceMap_injective 0)]
    exact mem_image.mpr ⟨0, h0, rfl⟩
  have hp := psi_pderiv_ne_zero H h5
  have hf (w : Fin 11) (hw : w ∉ ({0, 2, 5} : Finset _)) : w ∉ C.h.vars :=
    fun hm ↦ hw (hhs hm)
  have hx (w : Fin 11) (hw : w ∉ ({0, 2, 5} : Finset _))
      (v : Fin 11) (hv : v ≠ w) : C.D w (C.ψ (X v)) = 0 := by
    rw [C.D_X (hf w hw), ite_eq_right hv]
  have haL := C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd
  have hc1 : C.h = rename (faceMap 1) h := firstFace_rename_eq hs
  have hW03 : C.ψ (lowerW (evalP P) 3 0) ≠ 0 := by
    change C.ψ (lowerW (evalP P) (faceMap 0 3) 0) ≠ 0
    rw [lowerW_eq_rename_splitDet hMA 0 3, Ne, C.psi_eq_zero]
    exact fun hz ↦ hD3 (dvd_of_rename_dvd_rename (faceMap_injective 0) hz)
  have hW14 : C.ψ (lowerW (evalP P) 4 1) ≠ 0 := by
    change C.ψ (lowerW (evalP P) (faceMap 1 3) 1) ≠ 0
    rw [lowerW_eq_rename_splitDet hMA 1 3, Ne, C.psi_eq_zero, hc1]
    exact fun hz ↦ hD3 (dvd_of_rename_dvd_rename (faceMap_injective 1) hz)
  let τ := coordinateDeriv H 5 0
  have htX (j : Fin 11) (hj5 : j ≠ 5) (hj0 : j ≠ 0) : τ (C.ψ (X j)) = 0 :=
    (coordinateDeriv_X H 5 0 hp hj5).trans (ite_eq_right hj0)
  have ht5 : τ (C.ψ (X 5)) ≠ 0 := by
    rw [coordinateDeriv_pivot H 5 0 hp (by decide)]
    exact div_ne_zero (neg_ne_zero.mpr (psi_pderiv_ne_zero H h0H)) hp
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
  let δ : Fin 8 → Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})) :=
    ![C.D 1, τ, C.D 6, C.D 7, C.D 3, C.D 4, C.D 10, 0]
  have htri : TriOK δ (C.upN P 0) [6, 1, 5, 4, 3, 2, 0] := by
    refine ⟨C.D_root_ne (hf 10 (by decide)) (haL 2)
      (C.W_ne hP hMA hvars h5 (by decide) (by decide)), ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hx 10 (by decide) 5 (by decide)
      · exact C.D_root_out_any hMA (hf 10 (by decide)) (by decide)
      · exact C.D_root_out_any hMA (hf 10 (by decide)) (by decide)
      · exact hx 10 (by decide) 7 (by decide)
      · exact hx 10 (by decide) 6 (by decide)
      · exact hx 10 (by decide) 1 (by decide)
    refine ⟨ht5, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · exact ht1
      · exact ht0
      · exact htX 7 (by decide) (by decide)
      · exact htX 6 (by decide) (by decide)
      · exact htX 1 (by decide) (by decide)
    refine ⟨C.D_root_ne (hf 4 (by decide)) (haL 1) hW14, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact C.D_root_out_any hMA (hf 4 (by decide)) (by decide)
      · exact hx 4 (by decide) 7 (by decide)
      · exact hx 4 (by decide) 6 (by decide)
      · exact hx 4 (by decide) 1 (by decide)
    refine ⟨C.D_root_ne (hf 3 (by decide)) (haL 0) hW03, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact hx 3 (by decide) 7 (by decide)
      · exact hx 3 (by decide) 6 (by decide)
      · exact hx 3 (by decide) 1 (by decide)
    refine ⟨by
      change C.D 7 (C.ψ (X 7)) ≠ 0
      simp [C.D_X (hf 7 (by decide))], ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact hx 7 (by decide) 6 (by decide)
      · exact hx 7 (by decide) 1 (by decide)
    refine ⟨by
      change C.D 6 (C.ψ (X 6)) ≠ 0
      simp [C.D_X (hf 6 (by decide))], ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl
      exact hx 6 (by decide) 1 (by decide)
    exact ⟨by
      change C.D 1 (C.ψ (X 1)) ≠ 0
      simp [C.D_X (hf 1 (by decide))], by simp, trivial⟩
  have hv : Q.vars ⊆ ([6, 1, 5, 4, 3, 2, 0] : List (Fin 8)).toFinset := by
    intro k hk
    have hk7 : k ≠ 7 := fun e ↦ hQ7 (e ▸ hk)
    fin_cases k <;> simp_all
  exact aeval_ne_zero_of_tri δ _ _ (by decide) htri hQ hv

/-- All seven split determinants survive on the first upper cube. -/
theorem upperOne_splitDet_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) {k : Fin 8} (hk : k ≠ 7) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    aeval ((ofPrime H).upN P 0) (splitDet P k) ≠ 0 :=
  upperOne_seven_ne_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll hd hD3 hnot24
    (splitDet_ne_zero_of_irrFull hP hMA hvars hk) (notMem_vars_splitDet_seven hMA k)

/-- The first upper cube has a surviving affine slope on this branch. -/
theorem upperOne_slope_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    aeval ((ofPrime H).upN P 0) (pderiv 7 P) ≠ 0 :=
  upperOne_seven_ne_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll hd hD3 hnot24
    (pderiv_ne_zero_of_mem_vars (by rw [hvars]; exact mem_univ _))
    (notMem_vars_pderiv_of_deg_le_one (hMA 7))

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
