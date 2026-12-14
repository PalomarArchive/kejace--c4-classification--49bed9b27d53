/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleChart
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorCoordinates

/-!
# The first upper cube on a nonedge middle divisor

An active coordinate in raw slot 0 or 4 supplies the implicit pivot. The
remaining seven upper inputs have a triangular Jacobian, provided the
original face factor does not divide D2. This is the literal-coordinate
proof of other-face-placements draft 1, Lemma 3(a). No rational
parametrization or root descent is assumed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Every nonzero polynomial in the first upper inputs survives on the
actual nonedge middle divisor when the original D2 does not vanish. -/
theorem middle_upperOne_seven_ne_residue
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : H = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hA : ¬ h ∣ pderiv 7 P)
    (hD2 : ¬ h ∣ splitDet P 2) (hnot15 : ¬ h.vars ⊆ {1, 5})
    {Q : MvPolynomial (Fin 8) K} (hQ : Q ≠ 0) (hQ7 : (7 : Fin 8) ∉ Q.vars) :
    aeval ((ofPrime H).upN P 0) Q ≠ 0 := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  have hhs : C.h.vars ⊆ {0, 1, 4, 7} := by
    rw [show C.h = H from rfl, hC]
    exact middleFace_vars hs
  have h7 : (7 : Fin 11) ∈ C.h.vars := by
    rw [show C.h = H from rfl, hC]
    exact middleFace_active h5
  have hleft : (0 : Fin 8) ∈ h.vars ∨ (3 : Fin 8) ∈ h.vars := by
    by_contra hn
    push Not at hn
    apply hnot15
    intro j hj
    have hm := hs hj
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact (hn.1 hj).elim
    · simp
    · exact (hn.2 hj).elim
    · simp
  obtain ⟨v, hv, hvp⟩ : ∃ v : Fin 11, v ∈ H.vars ∧ (v = 0 ∨ v = 4) := by
    rw [hC, vars_rename_inj (faceMap_injective 1)]
    rcases hleft with hl | hl
    · exact ⟨0, mem_image.mpr ⟨0, hl, rfl⟩, Or.inl rfl⟩
    · exact ⟨4, mem_image.mpr ⟨3, hl, rfl⟩, Or.inr rfl⟩
  have hv1 : (1 : Fin 11) ≠ v := by rcases hvp with rfl | rfl <;> decide
  have hv7 : (7 : Fin 11) ≠ v := by rcases hvp with rfl | rfl <;> decide
  have hp := psi_pderiv_ne_zero H hv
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
  let τ1 := coordinateDeriv H v 1
  let τ7 := coordinateDeriv H v 7
  have ht1 : τ1 (C.ψ (X 1)) = 1 :=
    (coordinateDeriv_X H v 1 hp hv1).trans (ite_eq_left rfl)
  have ht17 : τ1 (C.ψ (X 7)) = 0 :=
    (coordinateDeriv_X H v 1 hp hv7).trans (ite_eq_right (by decide))
  have ht7 : τ7 (C.ψ (X 7)) = 1 :=
    (coordinateDeriv_X H v 7 hp hv7).trans (ite_eq_left rfl)
  let δ : Fin 8 → Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})) :=
    ![τ1, C.D 5, C.D 6, τ7, C.D 8, C.D 2, C.D 3, 0]
  have htri : TriOK δ (C.upN P 0) [4, 5, 6, 1, 2, 0, 3] := by
    refine ⟨C.D_root_ne (hf 8 (by decide)) (haL 0)
      (C.W_ne hP hMA hvars h7 (by decide) (by decide)), ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
      · exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
      · exact hx 8 (by decide) 5 (by decide)
      · exact hx 8 (by decide) 6 (by decide)
      · exact hx 8 (by decide) 1 (by decide)
      · exact hx 8 (by decide) 7 (by decide)
    refine ⟨hr1, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · exact C.D_root_out_any hMA (hf 2 (by decide)) (by decide)
      · exact hx 2 (by decide) 5 (by decide)
      · exact hx 2 (by decide) 6 (by decide)
      · exact hx 2 (by decide) 1 (by decide)
      · exact hx 2 (by decide) 7 (by decide)
    refine ⟨hr2, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact hx 3 (by decide) 5 (by decide)
      · exact hx 3 (by decide) 6 (by decide)
      · exact hx 3 (by decide) 1 (by decide)
      · exact hx 3 (by decide) 7 (by decide)
    refine ⟨by
      change C.D 5 (C.ψ (X 5)) ≠ 0
      simp [C.D_X (hf 5 (by decide))], ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact hx 5 (by decide) 6 (by decide)
      · exact hx 5 (by decide) 1 (by decide)
      · exact hx 5 (by decide) 7 (by decide)
    refine ⟨by
      change C.D 6 (C.ψ (X 6)) ≠ 0
      simp [C.D_X (hf 6 (by decide))], ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact hx 6 (by decide) 1 (by decide)
      · exact hx 6 (by decide) 7 (by decide)
    refine ⟨by change τ1 (C.ψ (X 1)) ≠ 0; rw [ht1]; exact one_ne_zero, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      subst j
      exact ht17
    exact ⟨by change τ7 (C.ψ (X 7)) ≠ 0; rw [ht7]; exact one_ne_zero, by simp, trivial⟩
  have hvQ : Q.vars ⊆ ([4, 5, 6, 1, 2, 0, 3] : List (Fin 8)).toFinset := by
    intro j hj
    have hj7 : j ≠ 7 := fun he ↦ hQ7 (he ▸ hj)
    fin_cases j <;> simp_all
  exact aeval_ne_zero_of_tri δ _ _ (by decide) htri hQ hvQ

/-- In the nonedge middle chart, a zero first upper slope forces the original h|D2. -/
theorem middle_dvd_D2_of_upperOne_slope_zero_residue
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : H = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hA : ¬ h ∣ pderiv 7 P)
    (hnot15 : ¬ h.vars ⊆ {1, 5})
    (hz : aeval ((ofPrime H).upN P 0) (pderiv 7 P) = 0) : h ∣ splitDet P 2 := by
  by_contra hn
  exact middle_upperOne_seven_ne_residue H hP hMA hvars hC hs h5 hA hn hnot15
    (pderiv_ne_zero_of_mem_vars (by rw [hvars]; exact mem_univ _))
    (notMem_vars_pderiv_of_deg_le_one (hMA 7)) hz

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
