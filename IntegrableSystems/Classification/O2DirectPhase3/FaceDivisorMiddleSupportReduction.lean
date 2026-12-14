/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleUpperDescent

/-!
# Original middle-face support reduction

On the nonedge non-D2 branch, the common upper output and both private
roots are constant under the implicit raw4 derivative with pivot raw7.
Only slot3 moves in the dominant first upper cube. Its nonzero D3 forces
that velocity to vanish, so original h omits slot3. No graph association
or rational parametrization of the face is assumed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- An original nonedge non-D2 middle-face factor cannot use slot3. -/
theorem middle_face_notMem_three (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hirr : Irreducible h)
    (hNo : NoE3Factor P) (hAll : NoE3All P) (hd : h ∣ splitDet P 6)
    (hD2 : ¬ h ∣ splitDet P 2) (hnot15 : ¬ h.vars ⊆ {1, 5}) :
    (3 : Fin 8) ∉ h.vars := by
  intro h3
  let H := rename (faceMap 1) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  let δ := coordinateDeriv H 7 4
  have h7 := middleFace_active h5
  have hp := psi_pderiv_ne_zero H h7
  have hraw (j : Fin 11) (hj7 : j ≠ 7) (hj4 : j ≠ 4) : δ (C.ψ (X j)) = 0 :=
    (coordinateDeriv_X H 7 4 hp hj7).trans (ite_eq_right hj4)
  have hr0 : δ (C.root P 0) = 0 :=
    coordinateDeriv_root_out H 7 4 hp hMA (by decide) (by decide)
  have hA0 := middle_upperOne_slope_ne_residue H hP hMA hvars hGA rfl
    hs h5 hirr hNo hAll hd hD2
  obtain ⟨_, _, a, b, _, _, _, _, ⟨_, hr1⟩, ⟨_, hr2⟩, _⟩ :=
    middle_paired_roots_of_upperOne_slope_residue H hP hMA hvars hGA rfl hs h5 hirr hNo hd hA0
  have hd1 : δ (C.root P 1) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin δ (s := Set.range C.middleLowerOnePair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hraw 2 (by decide) (by decide)
      · exact hraw 5 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, hr1⟩
  have hd2 : δ (C.root P 2) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin δ (s := Set.range C.middleLowerTwoPair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hraw 3 (by decide) (by decide)
      · exact hraw 6 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, hr2⟩
  have hT : δ (C.upRoot P 2) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin δ (s := Set.range (C.middleUpperCommonPair P))
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hraw 8 (by decide) (by decide)
      · exact hr0
    · exact middle_common_upper_output_mem_residue H hP hMA hvars hGA rfl
        hs h5 hirr hNo hAll hd hA0
  have hsingle : ∀ k : Fin 8, k ≠ 3 → δ (C.upN P 0 k) = 0 := by
    intro k hk
    fin_cases k
    · exact hraw 1 (by decide) (by decide)
    · exact hraw 5 (by decide) (by decide)
    · exact hraw 6 (by decide) (by decide)
    · exact (hk rfl).elim
    · exact hr0
    · exact hd1
    · exact hd2
    · exact map_zero δ
  obtain ⟨haL, hAu⟩ := C.middle_finite_face_chart hP hMA hvars rfl hs h5 hirr hNo hAll
    (by decide) hd
  have he := C.upper_common_root_of_slope hMA hGA haL (hAu 2 (Or.inr rfl)) 0
  have hde := congrArg δ he
  rw [map_add, Derivation.leibniz, hT, map_zero] at hde
  simp only [smul_eq_mul, mul_zero] at hde
  rw [derivation_aeval_of_single δ _ 3 hsingle,
    derivation_aeval_of_single δ _ 3 hsingle] at hde
  have hdet : aeval (C.upN P 0) (splitDet P 3) * δ (C.ψ (X 7)) = 0 := by
    change _ * δ (C.upN P 0 3) = 0
    simp only [splitDet, map_sub, map_mul]
    linear_combination aeval (C.upN P 0) (pderiv 7 P) * hde -
      aeval (C.upN P 0) (pderiv 3 (pderiv 7 P)) * δ (C.upN P 0 3) * he
  have hn : aeval (C.upN P 0) (splitDet P 3) ≠ 0 :=
    middle_upperOne_seven_ne_residue H hP hMA hvars rfl hs h5
      (hNo 6 (by decide) h hirr hd) hD2 hnot15
      (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide))
      (notMem_vars_splitDet_seven hMA 3)
  have hz := (mul_eq_zero.mp hdet).resolve_left hn
  have h4H : (4 : Fin 11) ∈ H.vars := by
    rw [vars_rename_inj (faceMap_injective 1)]
    exact mem_image.mpr ⟨3, h3, rfl⟩
  have hnon : δ (C.ψ (X 7)) ≠ 0 := by
    rw [coordinateDeriv_pivot H 7 4 hp (by decide)]
    exact div_ne_zero (neg_ne_zero.mpr (psi_pderiv_ne_zero H h4H)) hp
  exact hnon hz

/-- The original nonedge non-D2 middle support is015, with0 and5 active. -/
theorem middle_face_support_reduced (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hirr : Irreducible h)
    (hNo : NoE3Factor P) (hAll : NoE3All P) (hd : h ∣ splitDet P 6)
    (hD2 : ¬ h ∣ splitDet P 2) (hnot15 : ¬ h.vars ⊆ {1, 5}) :
    h.vars ⊆ {0, 1, 5} ∧ (0 : Fin 8) ∈ h.vars ∧ (5 : Fin 8) ∈ h.vars := by
  have h3 := middle_face_notMem_three P h hP hMA hvars hGA hs h5 hirr hNo hAll hd hD2 hnot15
  have hs' : h.vars ⊆ {0, 1, 5} := by
    intro i hi
    have hv := hs hi
    simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (h3 hi).elim
    · exact Or.inr (Or.inr rfl)
  refine ⟨hs', ?_, h5⟩
  by_contra h0
  apply hnot15
  intro i hi
  have hv := hs' hi
  simp only [mem_insert, mem_singleton] at hv ⊢
  rcases hv with rfl | hi | hi
  · exact (h0 hi).elim
  · exact Or.inl hi
  · exact Or.inr hi

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
