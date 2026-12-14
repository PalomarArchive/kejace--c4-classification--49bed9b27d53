/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleEdge15
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleGraphActivity
public import IntegrableSystems.Classification.O2DirectPhase3.CubeRootDerivative

/-!
# The middle successor remains outside D2

An adjusted raw2 derivative fixes lower0. It moves only lower1 in the
first upper cube, with a nonzero determinant and velocity. On the third
upper cube only slots2 and6 can contribute. Since D6 vanishes there,
D2 must survive. This retains the original coordinate placement.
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

/-- D2 survives on the actual third upper cube.
Algebraic closure and a choice of private quotient are unnecessary. -/
theorem middle_upperThree_splitDet2_ne_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) :
    let H := rename (faceMap 1) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
    aeval ((ofPrime H).upN P 2) (splitDet P 2) ≠ 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  intro hz2
  have hhs : C.h.vars ⊆ {0, 1, 4, 7} := middleFace_vars hs
  have h7 : (7 : Fin 11) ∈ C.h.vars := middleFace_active h5
  have hf (w : Fin 11) (hw : w ∉ ({0, 1, 4, 7} : Finset _)) : w ∉ C.h.vars :=
    fun hm ↦ hw (hhs hm)
  have hf2 := hf 2 (by decide)
  have hf8 := hf 8 (by decide)
  obtain ⟨haL, hA⟩ := C.middle_finite_face_chart hP hMA hvars rfl hs h5 hirr hNo hAll
    (by decide) hd
  have ha0 := middle_upperOne_slope_ne_residue H hP hMA hvars hGA rfl hs h5 hirr hNo
    hAll hd hD2
  have hz6 := C.middle_splitDet6_upperThree_zero_of_upperOne_slope
    hP hMA hvars hGA rfl hs h5 hirr hNo hd ha0
  have hv : C.D 8 (C.root P 0) ≠ 0 := C.D_root_ne hf8 (haL 0)
    (C.W_ne hP hMA hvars h7 (by decide) (by decide))
  let ratio := C.D 2 (C.root P 0) / C.D 8 (C.root P 0)
  let δ := C.D 2 - ratio • C.D 8
  have hdelta (z) : δ z = C.D 2 z - ratio * C.D 8 z := by
    simp only [δ, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  have hraw (j : Fin 11) (hj2 : j ≠ 2) (hj8 : j ≠ 8) : δ (C.ψ (X j)) = 0 := by
    rw [hdelta, C.D_X hf2, C.D_X hf8, ite_eq_right hj2, ite_eq_right hj8]
    ring
  have hroot0 : δ (C.root P 0) = 0 := by
    rw [hdelta]
    dsimp only [ratio]
    rw [div_mul_cancel₀ _ hv, sub_self]
  have hroot2 : δ (C.root P 2) = 0 := by
    rw [hdelta, C.D_root_out hMA hf2 (haL 2) (by decide),
      C.D_root_out hMA hf8 (haL 2) (by decide)]
    ring
  have hroot1 : δ (C.root P 1) ≠ 0 := by
    rw [hdelta, C.D_root_out hMA hf8 (haL 1) (by decide), mul_zero, sub_zero]
    intro hz
    exact hD2 ((C.middle_D_root_eq_zero_iff hMA rfl hs (Or.inl rfl)
      (j := 2) hf2 (haL 1)).mp hz)
  have hkill : ∀ k : Fin 8, k ≠ 5 → δ (C.upN P 0 k) = 0 := by
    intro k hk
    fin_cases k
    · exact hraw 1 (by decide) (by decide)
    · exact hraw 5 (by decide) (by decide)
    · exact hraw 6 (by decide) (by decide)
    · exact hraw 7 (by decide) (by decide)
    · exact hroot0
    · exact (hk rfl).elim
    · exact hroot2
    · exact map_zero δ
  have hdet5 : aeval (C.upN P 0) (splitDet P 5) ≠ 0 :=
    middle_upperOne_seven_ne_residue H hP hMA hvars rfl hs h5
      (hNo 6 (by decide) h hirr hd) hD2 hnot15
      (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide))
      (notMem_vars_splitDet_seven hMA 5)
  have hne : δ (C.upRoot P 0) ≠ 0 :=
    CubeRootDerivative.ne_of_single δ _ P 5 hkill hroot1 hdet5 ha0
  have hzero : δ (C.upRoot P 2) = 0 := by
    apply CubeRootDerivative.zero_of_terms
    intro k
    fin_cases k
    · exact mul_eq_zero.mpr (Or.inr (hraw 3 (by decide) (by decide)))
    · exact mul_eq_zero.mpr (Or.inr (hraw 6 (by decide) (by decide)))
    · exact mul_eq_zero.mpr (Or.inl hz2)
    · exact mul_eq_zero.mpr (Or.inr (hraw 10 (by decide) (by decide)))
    · exact mul_eq_zero.mpr (Or.inr hroot0)
    · exact mul_eq_zero.mpr (Or.inr hroot2)
    · exact mul_eq_zero.mpr (Or.inl hz6)
    · exact mul_eq_zero.mpr (Or.inr (map_zero δ))
  have he := C.upper_root_eq_of_slope hMA hGA haL ha0 (hA 2 (Or.inr rfl))
  exact hne (by rwa [he])

namespace Context

omit [CharZero K] in
/-- A determinant surviving on upper3 cannot contain this same private graph. -/
theorem middle_lowerTwo_graph_not_dvd {L : Type*} [Field L] [Algebra K L]
    (C : Context K L) {P : MvPolynomial (Fin 8) K} {a b : MvPolynomial (Fin 2) K}
    (hb : aeval C.middleLowerTwoPair b ≠ 0)
    (hr : C.root P 2 = aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b)
    {Q : MvPolynomial (Fin 8) K} (hQ : aeval (C.upN P 2) Q ≠ 0) :
    ¬ rename (![0, 1, 5] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) ∣ Q := by
  have hz : aeval (C.upN P 2)
      (rename (![0, 1, 5] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)) = 0 := by
    rw [aeval_rename, RationalGraphThree.graph]
    simp only [map_sub, map_mul, aeval_rename, aeval_X]
    have ht : (C.upN P 2 ∘ (![0, 1, 5] : Fin 3 → Fin 8)) ∘ Fin.castSucc =
        C.middleLowerTwoPair := by
      funext i
      fin_cases i <;> rfl
    rw [ht]
    change aeval C.middleLowerTwoPair b * C.root P 2 - aeval C.middleLowerTwoPair a = 0
    rw [hr]
    field_simp [hb]
    ring
  rintro ⟨q, hq⟩
  apply hQ
  rw [hq, map_mul, hz, zero_mul]

end Context

/-- The actual nonedge non-D2 middle branch produces another factor in the same branch. -/
theorem exists_middle_face_successor [IsAlgClosed K] (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) :
    ∃ g : MvPolynomial (Fin 8) K, Irreducible g ∧ PolyMA g ∧
      g.vars ⊆ {0, 1, 5} ∧ (0 : Fin 8) ∈ g.vars ∧ (5 : Fin 8) ∈ g.vars ∧
      g ∣ splitDet P 6 ∧ ¬ g ∣ splitDet P 2 := by
  let H := rename (faceMap 1) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  have hA0 := middle_upperOne_slope_ne_residue H hP hMA hvars hGA rfl
    hs h5 hirr hNo hAll hd hD2
  obtain ⟨a, b, hb, hcop, _, _, hb2, hr2, hi, hdeg, h2, hdvd⟩ :=
    middle_graph_factor_of_upperOne_slope_residue H hP hMA hvars hGA rfl
      hs h5 hirr hNo hd hA0
  have haL := C.middle_lower_slopes_ne_of_factor hMA hvars rfl hs h5 hirr hNo
    (by decide) hd
  have hact0 := C.middle_lowerTwo_graph_first_active hMA rfl hs (haL 2) hD2 hb hcop hr2
  let η := RationalGraphThree.graph a b
  let t : Fin 3 → Fin 8 := ![0, 1, 5]
  have ht : Injective t := by decide
  let g := rename t η
  have hg : Irreducible g :=
    (prime_rename_of_injective ht
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi)).irreducible
  have hgs : g.vars ⊆ {0, 1, 5} := by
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
  have hg5 : (5 : Fin 8) ∈ g.vars := by
    apply mem_vars_iff_degreeOf_ne_zero.mpr
    change g.degreeOf (t 2) ≠ 0
    rw [hgdeg, h2]
    decide
  have hnot : ¬ g ∣ splitDet P 2 := C.middle_lowerTwo_graph_not_dvd hb2 hr2
    (middle_upperThree_splitDet2_ne_residue P h hP hMA hvars hGA hs h5 hirr
      hNo hAll hd hD2 hnot15)
  exact ⟨g, hg, hgm, hgs, hg0, hg5, hdvd, hnot⟩

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
