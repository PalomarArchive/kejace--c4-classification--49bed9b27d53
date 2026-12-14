/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorGraphSlice
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorDescentSummary
public import IntegrableSystems.Classification.O2DirectPhase3.RationalGraphThree

/-!
# The actual private-root graph divides the split determinant

The reduced private-root pair gives the evaluation kernel of the constant
triple `(x4,x24,y124)`. The upper-four slice then transfers its graph to
slots `(0,2,4)` of the ambient determinant D5. This produces an irreducible
multi-affine graph factor, with slot 4 active, from the actual main-branch
O2 hypotheses. This placement is not itself a diagonal-type placement.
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

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace Context

variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- A reduced rational representation discharges the kernel hypothesis of
actual upper-four slice transfer. -/
theorem lowerOne_graph_dvd [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4})
    (h4 : (4 : Fin 8) ∈ h.vars) (ha : C.aL P 1 ≠ 0)
    (hd : h ∣ splitDet P 5) (hz : aeval (C.upN P 3) (splitDet P 5) = 0)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hab : IsRelPrime a b)
    (he : C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b) :
    rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ splitDet P 5 := by
  have hhs : C.h.vars ⊆ {0, 1, 2, 5} := by rw [hC]; exact firstFace_vars hs
  have ht : AlgebraicIndependent K C.lowerOnePair :=
    AlgebraicIndependent.restrictScalars (algebraMap K C.pairCoefficientField).injective
      (C.lowerOnePair_algebraicIndependent hhs)
  apply C.lowerOne_kernel_factor_dvd hP hMA hvars hC hs h4 ha hd hz
  intro q hq
  apply RationalGraphThree.graph_dvd_of_aeval_vec3_div_eq_zero C.lowerOnePair ht hb hab
  change aeval ![C.ψ (X 4), C.ψ (X 9),
    aeval C.lowerOnePair a / aeval C.lowerOnePair b] q = 0
  rwa [← he]

end Context

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- The actual reduced private-root graph, including its ambient determinant
factor and separate degree bounds, with no hypothetical residue premises. -/
theorem lowerOne_graph_factor_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    ∃ a b : MvPolynomial (Fin 2) K,
      b ≠ 0 ∧ aeval C.lowerOnePair b ≠ 0 ∧ IsRelPrime a b ∧
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b ∧
      Irreducible (RationalGraphThree.graph a b) ∧
      (∀ i, (RationalGraphThree.graph a b).degreeOf i ≤ 1) ∧
      (RationalGraphThree.graph a b).degreeOf 2 = 1 ∧
      rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ splitDet P 5 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  obtain ⟨a, b, hb, hbL, hcop, ha', hb', he⟩ := lowerOne_reduced_quotient_residue
    P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  have ha1 := C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd 1
  have hz := splitDet5_upperFour_zero_residue P h hP hMA hvars hGA hs h4 hirr hNo hd
    hD3 hnot24
  exact ⟨a, b, hb, hbL, hcop, ha', hb', he,
    RationalGraphThree.irreducible_graph hb hcop,
    RationalGraphThree.degreeOf_graph_le_one ha' hb',
    RationalGraphThree.degreeOf_two_graph hb,
    C.lowerOne_graph_dvd hP hMA hvars rfl hs h4 ha1 hd hz hb hcop he⟩

/-- The main branch supplies a three-variable irreducible graph template
on slots `(0,2,4)` of D5. This is not a diagonal-type template. -/
theorem exists_lowerOne_graph_factor (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    ∃ η : MvPolynomial (Fin 3) K, Irreducible η ∧
      (∀ i, η.degreeOf i ≤ 1) ∧ η.degreeOf 2 = 1 ∧
      rename ![0, 2, 4] η ∣ splitDet P 5 := by
  obtain ⟨a, b, _, _, _, _, _, _, hi, hdeg, h2, hdvd⟩ :=
    lowerOne_graph_factor_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  exact ⟨RationalGraphThree.graph a b, hi, hdeg, h2, hdvd⟩

/-- Ambient version of the transferred graph: it is irreducible, multi-affine,
supported on `(0,2,4)`, uses slot 4 and divides D5. No second active slot or
diagonal classification is asserted. -/
theorem exists_lowerOne_ambient_graph_factor (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    ∃ g : MvPolynomial (Fin 8) K, Irreducible g ∧ PolyMA g ∧
      g.vars ⊆ {0, 2, 4} ∧ (4 : Fin 8) ∈ g.vars ∧ g ∣ splitDet P 5 := by
  obtain ⟨η, hi, hdeg, h2, hdvd⟩ :=
    exists_lowerOne_graph_factor P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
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
  have hg4 : (4 : Fin 8) ∈ g.vars := by
    apply mem_vars_iff_degreeOf_ne_zero.mpr
    change g.degreeOf (t 2) ≠ 0
    rw [hgdeg, h2]
    decide
  exact ⟨g, hg, hgm, hgs, hg4, hdvd⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
