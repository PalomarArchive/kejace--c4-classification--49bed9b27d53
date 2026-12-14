/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorSupportReduction
public import IntegrableSystems.Classification.O2DirectPhase3.CubeRootDerivative

/-!
# The transferred graph stays outside the third split determinant

A combination of the x3 and x34 derivatives fixes y234. On upper cube
four it can move only slots three and five. If both determinants vanished,
the common root would be constant. On the dominant second upper cube
only y123 moves, with nonzero fourth determinant and velocity. This
contradiction proves D3 survives on upper cube four, and consequently
the private graph cannot divide D3.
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

variable {K : Type*} [Field K] [CharZero K]

/-- The third determinant survives on the actual fourth upper cube.
Algebraic closure and a choice of private quotient are unnecessary. -/
theorem upperFour_splitDet3_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    aeval ((ofPrime H).upN P 3) (splitDet P 3) ≠ 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  intro hz3
  have hhs : C.h.vars ⊆ {0, 1, 2, 5} := firstFace_vars hs
  have h5 : (5 : Fin 11) ∈ C.h.vars := firstFace_active h4
  have hf (w : Fin 11) (hw : w ∉ ({0, 1, 2, 5} : Finset _)) : w ∉ C.h.vars :=
    fun hm ↦ hw (hhs hm)
  have hf3 := hf 3 (by decide)
  have hf10 := hf 10 (by decide)
  obtain ⟨haL, hA⟩ := C.finite_face_chart hP hMA hvars rfl hs h4 hirr hNo hAll
    (by decide) hd
  have ha2 := upperTwo_slope_ne_residue P h hP hMA hvars hs h4 hirr hNo
    (by decide) hd hD3 hnot24
  have hz5 := splitDet5_upperFour_zero_residue P h hP hMA hvars hGA hs h4 hirr hNo
    hd hD3 hnot24
  have hv : C.D 10 (C.root P 3) ≠ 0 := C.D_root_ne hf10 (haL 3)
    (C.W_ne hP hMA hvars h5 (by decide) (by decide))
  let ratio := C.D 3 (C.root P 3) / C.D 10 (C.root P 3)
  let δ := C.D 3 - ratio • C.D 10
  have hdelta (z) : δ z = C.D 3 z - ratio * C.D 10 z := by
    simp only [δ, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  have hraw (j : Fin 11) (hj3 : j ≠ 3) (hj10 : j ≠ 10) : δ (C.ψ (X j)) = 0 := by
    rw [hdelta, C.D_X hf3, C.D_X hf10, ite_eq_right hj3, ite_eq_right hj10]
    ring
  have hroot3 : δ (C.root P 3) = 0 := by
    rw [hdelta]
    dsimp only [ratio]
    rw [div_mul_cancel₀ _ hv, sub_self]
  have hroot1 : δ (C.root P 1) = 0 := by
    rw [hdelta, C.D_root_out hMA hf3 (haL 1) (by decide),
      C.D_root_out hMA hf10 (haL 1) (by decide)]
    ring
  have hW0 : C.ψ (lowerW (evalP P) 3 0) ≠ 0 := by
    intro hz
    have he : lowerW (evalP P) 3 0 = rename (faceMap 0) (splitDet P 3) :=
      lowerW_eq_rename_splitDet hMA 0 3
    rw [he, C.psi_eq_zero] at hz
    exact hD3 (dvd_of_rename_dvd_rename (faceMap_injective 0) hz)
  have hroot0 : δ (C.root P 0) ≠ 0 := by
    rw [hdelta, C.D_root_out hMA hf10 (haL 0) (by decide), mul_zero, sub_zero]
    exact C.D_root_ne hf3 (haL 0) hW0
  have hkill : ∀ k : Fin 8, k ≠ 4 → δ (C.upN P 1 k) = 0 := by
    intro k hk
    fin_cases k
    · exact hraw 2 (by decide) (by decide)
    · exact hraw 5 (by decide) (by decide)
    · exact hraw 8 (by decide) (by decide)
    · exact hraw 9 (by decide) (by decide)
    · exact (hk rfl).elim
    · exact hroot1
    · exact hroot3
    · exact map_zero δ
  have hdet4 : aeval (C.upN P 1) (splitDet P 4) ≠ 0 :=
    upperTwo_splitDet_ne_residue P h hP hMA hvars hs h4 hirr hNo (by decide)
      ‹h ∣ splitDet P 5› hD3 hnot24 (by decide)
  have hne : δ (C.upRoot P 1) ≠ 0 :=
    CubeRootDerivative.ne_of_single δ _ P 4 hkill hroot0 hdet4 ha2
  have hzero : δ (C.upRoot P 3) = 0 := by
    apply CubeRootDerivative.zero_of_terms
    intro k
    fin_cases k
    · exact mul_eq_zero.mpr (Or.inr (hraw 4 (by decide) (by decide)))
    · exact mul_eq_zero.mpr (Or.inr (hraw 7 (by decide) (by decide)))
    · exact mul_eq_zero.mpr (Or.inr (hraw 9 (by decide) (by decide)))
    · exact mul_eq_zero.mpr (Or.inl hz3)
    · exact mul_eq_zero.mpr (Or.inr hroot1)
    · exact mul_eq_zero.mpr (Or.inl hz5)
    · exact mul_eq_zero.mpr (Or.inr hroot3)
    · exact mul_eq_zero.mpr (Or.inr (map_zero δ))
  have he := C.upper_root_eq_of_slope hMA hGA haL ha2 (hA 3 (Or.inr rfl))
  exact hne (by rwa [he])

variable [IsAlgClosed K]

/-- The actual main branch produces another main-branch factor. The
successor has support in `(0,2,4)`, uses both endpoints, and remains
outside D3, so the private-graph descent can be applied again. -/
theorem exists_main_face_successor (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    ∃ g : MvPolynomial (Fin 8) K, Irreducible g ∧ PolyMA g ∧
      g.vars ⊆ {0, 2, 4} ∧ (0 : Fin 8) ∈ g.vars ∧ (4 : Fin 8) ∈ g.vars ∧
      g ∣ splitDet P 5 ∧ ¬ g ∣ splitDet P 3 := by
  let H := rename (faceMap 0) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  obtain ⟨a, b, hb, hcop, _, _, _, _, _, hr1, hi, hdeg, hact0, h2, hdvd⟩ :=
    paired_private_roots_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  let η := RationalGraphThree.graph a b
  let t : Fin 3 → Fin 8 := ![0, 2, 4]
  have ht : Injective t := by decide
  let g := rename t η
  have hg : Irreducible g :=
    (prime_rename_of_injective ht (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi)).irreducible
  have hgs : g.vars ⊆ {0, 2, 4} := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (vars_rename t η hk)
    fin_cases i <;> decide
  have hgdeg (i : Fin 3) : g.degreeOf (t i) = η.degreeOf i :=
    degreeOf_rename_of_injective ht i
  have hgm : PolyMA g := by
    intro i
    by_cases hm : i ∈ g.vars
    · have hm' := hgs hm
      simp only [mem_insert, mem_singleton] at hm'
      rcases hm' with rfl | rfl | rfl
      · exact (hgdeg 0).le.trans (hdeg 0)
      · exact (hgdeg 1).le.trans (hdeg 1)
      · exact (hgdeg 2).le.trans (hdeg 2)
    · have hz : g.degreeOf i = 0 := by
        simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hm
      simp [hz]
  have hg0 : (0 : Fin 8) ∈ g.vars := by
    apply mem_vars_iff_degreeOf_ne_zero.mpr
    change g.degreeOf (t 0) ≠ 0
    rw [hgdeg]
    exact mem_vars_iff_degreeOf_ne_zero.mp hact0
  have hg4 : (4 : Fin 8) ∈ g.vars := by
    apply mem_vars_iff_degreeOf_ne_zero.mpr
    change g.degreeOf (t 2) ≠ 0
    rw [hgdeg, h2]
    decide
  have hp : AlgebraicIndependent K C.lowerOnePair :=
    AlgebraicIndependent.restrictScalars (algebraMap K C.pairCoefficientField).injective
      (C.lowerOnePair_algebraicIndependent (firstFace_vars hs))
  have hz : aeval (C.upN P 3) g = 0 := by
    change aeval (C.upN P 3) (rename t η) = 0
    rw [aeval_rename]
    have he : C.upN P 3 ∘ t =
        ![C.lowerOnePair 0, C.lowerOnePair 1, C.root P 1] := by
      funext i
      fin_cases i <;> rfl
    rw [he, hr1]
    exact (RationalGraphThree.aeval_vec3_div_eq_zero_iff_graph_dvd
      C.lowerOnePair hp hb hcop η).mpr (dvd_refl _)
  have hnot : ¬ g ∣ splitDet P 3 := by
    rintro ⟨q, hq⟩
    have hn := upperFour_splitDet3_ne_residue P h hP hMA hvars hGA hs h4 hirr
      hNo hAll hd hD3 hnot24
    apply hn
    change aeval (C.upN P 3) (splitDet P 3) = 0
    rw [hq, map_mul, hz, zero_mul]
  exact ⟨g, hg, hgm, hgs, hg0, hg4, hdvd, hnot⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
