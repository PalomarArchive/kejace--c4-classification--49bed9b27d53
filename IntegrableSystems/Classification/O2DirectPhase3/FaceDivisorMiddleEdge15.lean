/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleDominance
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleMoving

/-!
# The literal edge15 chart and all-support middle-face reduction

The fixed first-upper triple is raw `(x1,x12,x14)`, in slots `(0,1,3)`.
The four remaining entries have a triangular Jacobian over this triple.
The generic slice-kernel theorem then protects the first upper coefficient
vector even when the original divisor uses only slots `{1,5}`.
This completes the chart portion of other-face-placements draft1 Lemma3;
it does not close either resulting regular or singular residual branch.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Original slots of the edge with the extra free coordinate X4. -/
def middleEdgeTriple : Fin 3 → Fin 8 := ![1, 4, 5]
/-- Slots occupied by the same raw triple in the first upper cube. -/
def middleUpperTriple : Fin 3 → Fin 8 := ![0, 1, 3]

namespace Context
variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- The four free rows; entries outside the slice are unused. -/
def middleUpperOneFreeRows : Fin 8 → Derivation K L L :=
  ![0, 0, C.D 6, 0, C.D 8, C.D 2, C.D 3, 0]

/-- Four private directions are independent without a regularity hypothesis
on the first upper coefficient vector. -/
theorem middle_upperOne_four_tri [Infinite K]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hA : ¬ h ∣ pderiv 7 P) (hD2 : ¬ h ∣ splitDet P 2) :
    TriOK C.middleUpperOneFreeRows (C.upN P 0) [4, 5, 6, 2] := by
  have hhs : C.h.vars ⊆ {0, 1, 4, 7} := by rw [hC]; exact middleFace_vars hs
  have h7 : (7 : Fin 11) ∈ C.h.vars := by rw [hC]; exact middleFace_active h5
  have hf (w : Fin 11) (hw : w ∉ ({0, 1, 4, 7} : Finset _)) : w ∉ C.h.vars :=
    fun hm ↦ hw (hhs hm)
  have hx (w : Fin 11) (hw : w ∉ ({0, 1, 4, 7} : Finset _))
      (j : Fin 11) (hj : j ≠ w) : C.D w (C.ψ (X j)) = 0 := by
    rw [C.D_X (hf w hw), ite_eq_right hj]
  have haL := C.middle_lower_slopes_ne hMA hvars hC hs h5 hA
  have hr1 : C.D 2 (C.root P 1) ≠ 0 := by
    intro hz
    exact hD2 ((C.middle_D_root_eq_zero_iff hMA hC hs (Or.inl rfl)
      (j := 2) (hf 2 (by decide)) (haL 1)).mp hz)
  have hr2 : C.D 3 (C.root P 2) ≠ 0 := by
    intro hz
    exact hD2 ((C.middle_D_root_eq_zero_iff hMA hC hs (Or.inr rfl)
      (j := 2) (hf 3 (by decide)) (haL 2)).mp hz)
  refine ⟨C.D_root_ne (hf 8 (by decide)) (haL 0)
    (C.W_ne hP hMA hvars h7 (by decide) (by decide)), ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
    · exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
    · exact hx 8 (by decide) 6 (by decide)
  refine ⟨hr1, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact C.D_root_out_any hMA (hf 2 (by decide)) (by decide)
    · exact hx 2 (by decide) 6 (by decide)
  refine ⟨hr2, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    exact hx 3 (by decide) 6 (by decide)
  exact ⟨by
    change C.D 6 (C.ψ (X 6)) ≠ 0
    simp [C.D_X (hf 6 (by decide))], by simp, trivial⟩

/-- The fixed upper triple has exactly the original edge equation as kernel. -/
theorem middle_upperOne_edge15_kernel {η q : MvPolynomial (Fin 3) K}
    (hC : C.h = rename (faceMap 1) h) (hh : rename middleEdgeTriple η = h)
    (hq : aeval (C.upN P 0 ∘ middleUpperTriple) q = 0) : η ∣ q := by
  have he : aeval (C.upN P 0 ∘ middleUpperTriple) =
      C.ψ.comp ((rename (faceMap 1)).comp (rename middleEdgeTriple)) := by
    ext i
    fin_cases i <;> simp [middleUpperTriple, middleEdgeTriple, upN, entN, upEnt,
      upperRaw, upperLow, faceMap]
  rw [he, AlgHom.comp_apply, AlgHom.comp_apply, C.psi_eq_zero, hC, ← hh] at hq
  exact dvd_of_rename_dvd_rename (by decide : Injective middleEdgeTriple)
    (dvd_of_rename_dvd_rename (faceMap_injective 1) hq)

/-- A polynomial vanishing in the first upper chart has the original fixed-triple factor. -/
theorem middle_upperOne_edge15_dvd [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hA : ¬ h ∣ pderiv 7 P) (hD2 : ¬ h ∣ splitDet P 2)
    {η : MvPolynomial (Fin 3) K} (hh : rename middleEdgeTriple η = h)
    {Q : MvPolynomial (Fin 8) K} (hQ7 : (7 : Fin 8) ∉ Q.vars)
    (hz : aeval (C.upN P 0) Q = 0) : rename middleUpperTriple η ∣ Q := by
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 4, 7} : Finset (Fin 11)) → w ∉ C.h.vars := by
    rw [hC]
    exact fun _ hw hm ↦ hw (middleFace_vars hs hm)
  refine rename_dvd_of_slice C.middleUpperOneFreeRows (C.upN P 0)
    (by decide : Injective middleUpperTriple) (fun _ hq ↦ C.middle_upperOne_edge15_kernel hC hh hq)
    [4, 5, 6, 2] ?_ (by decide)
    (C.middle_upperOne_four_tri hP hMA hvars hC hs h5 hA hD2) ?_ hz
  · intro i hi j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals fin_cases j
    all_goals dsimp only [middleUpperOneFreeRows, middleUpperTriple, upN, entN, upEnt, upperRaw]
    all_goals exact (C.D_X (hf _ (by decide)) _).trans (ite_eq_right (by decide))
  · intro k hk
    have hk7 : k ≠ 7 := fun he ↦ hQ7 (he ▸ hk)
    fin_cases k <;> simp_all [middleUpperTriple, Fin.exists_fin_succ]

/-- The first upper coefficient vector survives on the distinguished middle edge. -/
theorem middle_upperOne_edge15_coeff_vec_ne [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 1) h) (hs15 : h.vars ⊆ {1, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hirr : Irreducible h)
    (hA : ¬ h ∣ pderiv 7 P) (hD2 : ¬ h ∣ splitDet P 2) :
    ¬(aeval (C.upN P 0) (evalVarZero 7 P) = 0 ∧
      aeval (C.upN P 0) (pderiv 7 P) = 0) := by
  obtain ⟨η, hη⟩ := exists_rename_eq_of_vars_subset_range h middleEdgeTriple
    (by decide : Injective middleEdgeTriple) (fun x hx ↦ by
      rcases (show x = 1 ∨ x = 5 by simpa using hs15 hx) with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩)
  rintro ⟨hB0, hA0⟩
  have hdA := C.middle_upperOne_edge15_dvd hP hMA hvars hC (hs15.trans (by decide))
    h5 hA hD2 hη (notMem_vars_pderiv_of_deg_le_one (hMA 7)) hA0
  have hdB := C.middle_upperOne_edge15_dvd hP hMA hvars hC (hs15.trans (by decide))
    h5 hA hD2 hη (notMem_vars_evalVarZero 7 P) hB0
  have hu := isUnit_of_dvd_pderiv7_and_evalVarZero7 hP hMA
    (by rw [hvars]; exact mem_univ 7) hdA hdB
  have huη : IsUnit η := by
    have hr := hu.map (killCompl (R := K) (by decide : Injective middleUpperTriple))
    simpa only [killCompl_rename_app] using hr
  exact hirr.not_isUnit (hη ▸ huη.map (rename middleEdgeTriple))

/-- Agreement with the unconditional middle chart gives a nonzero first upper slope. -/
theorem middle_upperOne_edge15_slope_and_root [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : C.h = rename (faceMap 1) h)
    (hs15 : h.vars ⊆ {1, 5}) (h5 : (5 : Fin 8) ∈ h.vars) (hirr : Irreducible h)
    (hNo : NoE3Factor P) (hAll : NoE3All P) (hd : h ∣ splitDet P 6)
    (hD2 : ¬ h ∣ splitDet P 2) :
    aeval (C.upN P 0) (pderiv 7 P) ≠ 0 ∧ C.upRoot P 0 = C.upRoot P 2 := by
  obtain ⟨haL, hAu⟩ := C.middle_finite_face_chart hP hMA hvars hC
    (hs15.trans (by decide)) h5 hirr hNo hAll (by decide : (6 : Fin 8) ≠ 7) hd
  exact C.upper_slope_ne_of_vec_ne hMA hGA haL (hAu 2 (Or.inr rfl))
    (C.middle_upperOne_edge15_coeff_vec_ne hP hMA hvars hC hs15 h5 hirr
      (hNo 6 (by decide) h hirr hd) hD2)

end Context

/-- Every active middle-face support has a finite first upper solve if h does not divide D2. -/
theorem middle_upperOne_slope_ne_residue [CharZero K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : H = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2) :
    aeval ((ofPrime H).upN P 0) (pderiv 7 P) ≠ 0 := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  by_cases hs15 : h.vars ⊆ {1, 5}
  · exact ((ofPrime H).middle_upperOne_edge15_slope_and_root hP hMA hvars hGA hC
      hs15 h5 hirr hNo hAll hd hD2).1
  · exact middle_upperOne_seven_ne_residue H hP hMA hvars hC hs h5
      (hNo 6 (by decide) h hirr hd) hD2 hs15
      (pderiv_ne_zero_of_mem_vars (by rw [hvars]; exact mem_univ _))
      (notMem_vars_pderiv_of_deg_le_one (hMA 7))

/-- A singular first upper pencil on any active middle support forces the original h|D2. -/
theorem middle_singular_implies_dvd_D2_residue [CharZero K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : H = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6)
    (hz : aeval ((ofPrime H).upN P 0) (pderiv 7 P) = 0) : h ∣ splitDet P 2 := by
  by_contra hn
  exact middle_upperOne_slope_ne_residue H hP hMA hvars hGA hC hs h5 hirr hNo hAll hd hn hz

/-- On the non-D2 branch, actual D6 vanishes on upper cube 2 with no supplied upper guard. -/
theorem middle_splitDet6_upperThree_zero_residue [CharZero K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : H = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2) :
    aeval ((ofPrime H).upN P 2) (splitDet P 6) = 0 :=
  (ofPrime H).middle_splitDet6_upperThree_zero_of_upperOne_slope hP hMA hvars hGA hC
    hs h5 hirr hNo hd
    (middle_upperOne_slope_ne_residue H hP hMA hvars hGA hC hs h5 hirr hNo hAll hd hD2)

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
