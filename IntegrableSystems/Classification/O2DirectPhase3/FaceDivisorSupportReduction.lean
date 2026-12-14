/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorUpperAnnihilator

/-!
# The main first-face divisor omits slot one

Differentiate along x1 while preserving the actual divisor through its
active x12 pivot. Both private lower roots and the common upper output
are constant. Only x12 moves in the dominant second upper cube, so its
nonzero first split determinant forces that velocity to vanish. An
active x1 coordinate would have a nonzero implicit velocity, a
contradiction. No prior rational parametrization of the divisor is used.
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

/-- The original main-branch face factor cannot use slot one. -/
theorem main_face_notMem_one (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) : (1 : Fin 8) ∉ h.vars := by
  intro h1
  let H := rename (faceMap 0) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  let δ := coordinateDeriv H 5 1
  have h5 := firstFace_active h4
  have hp := psi_pderiv_ne_zero H h5
  have hraw (j : Fin 11) (hj5 : j ≠ 5) (hj1 : j ≠ 1) : δ (C.ψ (X j)) = 0 := by
    exact (coordinateDeriv_X H 5 1 hp hj5).trans (ite_eq_right hj1)
  have hr3 : δ (C.root P 3) = 0 :=
    coordinateDeriv_root_out H 5 1 hp hMA (by decide) (by decide)
  obtain ⟨a, b, _, _, _, _, _, _, hr0, hr1, _⟩ :=
    paired_private_roots_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  have hd0 : δ (C.root P 0) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin δ (s := Set.range C.lowerZeroPair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hraw 3 (by decide) (by decide)
      · exact hraw 8 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, hr0⟩
  have hd1 : δ (C.root P 1) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin δ (s := Set.range C.lowerOnePair)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hraw 4 (by decide) (by decide)
      · exact hraw 9 (by decide) (by decide)
    · exact (IntermediateField.mem_adjoin_range_iff K _ _).mpr ⟨a, b, hr1⟩
  have hT : δ (C.upRoot P 3) = 0 := by
    apply DerivationAdjoin.zero_on_adjoin δ (s := Set.range (C.upperCommonPair P))
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hraw 10 (by decide) (by decide)
      · exact hr3
    · exact common_upper_output_mem_residue P h hP hMA hvars hGA hs h4 hirr hNo
        hAll hd hD3 hnot24
  have hsingle : ∀ k : Fin 8, k ≠ 1 → δ (C.upN P 1 k) = 0 := by
    intro k hk
    fin_cases k
    · exact hraw 2 (by decide) (by decide)
    · exact (hk rfl).elim
    · exact hraw 8 (by decide) (by decide)
    · exact hraw 9 (by decide) (by decide)
    · exact hd0
    · exact hd1
    · exact hr3
    · exact map_zero δ
  obtain ⟨haL, hA⟩ := C.finite_face_chart hP hMA hvars rfl hs h4 hirr hNo hAll
    (by decide) hd
  have he := C.upper_common_root_of_slope hMA hGA haL (hA 3 (Or.inr rfl)) 1
  have hde := congrArg δ he
  rw [map_add, Derivation.leibniz, hT, map_zero] at hde
  simp only [smul_eq_mul, mul_zero, zero_add] at hde
  rw [derivation_aeval_of_single δ _ 1 hsingle,
    derivation_aeval_of_single δ _ 1 hsingle] at hde
  have hdet : aeval (C.upN P 1) (splitDet P 1) * δ (C.ψ (X 5)) = 0 := by
    change _ * δ (C.upN P 1 1) = 0
    simp only [splitDet, map_sub, map_mul]
    linear_combination aeval (C.upN P 1) (pderiv 7 P) * hde -
      aeval (C.upN P 1) (pderiv 1 (pderiv 7 P)) * δ (C.upN P 1 1) * he
  have hn : aeval (C.upN P 1) (splitDet P 1) ≠ 0 :=
    upperTwo_splitDet_ne_residue P h hP hMA hvars hs h4 hirr hNo (by decide) hd
      hD3 hnot24 (by decide)
  have hz := (mul_eq_zero.mp hdet).resolve_left hn
  have h1H : (1 : Fin 11) ∈ H.vars := by
    rw [vars_rename_inj (faceMap_injective 0)]
    exact mem_image.mpr ⟨1, h1, rfl⟩
  have hnon : δ (C.ψ (X 5)) ≠ 0 := by
    rw [coordinateDeriv_pivot H 5 1 hp (by decide)]
    exact div_ne_zero (neg_ne_zero.mpr (psi_pderiv_ne_zero H h1H)) hp
  exact hnon hz

/-- The main face support reduces to (0,2,4), with 0 and 4 active. -/
theorem main_face_support_reduced (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    h.vars ⊆ {0, 2, 4} ∧ (0 : Fin 8) ∈ h.vars ∧ (4 : Fin 8) ∈ h.vars := by
  have h1 := main_face_notMem_one P h hP hMA hvars hGA hs h4 hirr hNo hAll hd hD3 hnot24
  have hs' : h.vars ⊆ {0, 2, 4} := by
    intro i hi
    have hv := hs hi
    simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (h1 hi).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  refine ⟨hs', ?_, h4⟩
  by_contra h0
  apply hnot24
  intro i hi
  have hv := hs' hi
  simp only [mem_insert, mem_singleton] at hv ⊢
  rcases hv with rfl | hi | hi
  · exact (h0 hi).elim
  · exact Or.inl hi
  · exact Or.inr hi

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
