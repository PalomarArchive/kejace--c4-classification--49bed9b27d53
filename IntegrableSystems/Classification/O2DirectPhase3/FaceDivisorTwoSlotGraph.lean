/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorThreeSlotEscape
public import IntegrableSystems.Classification.O2DirectPhase3.RationalGraphSupport

/-!
# The actual private graph has exactly two slots

The main-branch support reduction applies to the same graph constructed
from a chosen reduced private-root pair. In particular the pair and its
upper annihilator can be retained when the graph is reduced to slots 0,4.
No choice of an unrelated successor factor is used.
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

/-- A surviving determinant cannot contain the chosen private-root graph.
Only the graph identity and the independent private input pair are needed. -/
theorem lowerOne_graph_not_dvd [CharZero L] (C : Context K L)
    {P : MvPolynomial (Fin 8) K} (hs : C.h.vars ⊆ {0, 1, 2, 5})
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hcop : IsRelPrime a b)
    (hr : C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b)
    {Q : MvPolynomial (Fin 8) K} (hQ : aeval (C.upN P 3) Q ≠ 0) :
    ¬ rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) ∣ Q := by
  have hp : AlgebraicIndependent K C.lowerOnePair :=
    AlgebraicIndependent.restrictScalars (algebraMap K C.pairCoefficientField).injective
      (C.lowerOnePair_algebraicIndependent hs)
  have hz : aeval (C.upN P 3)
      (rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)) = 0 := by
    rw [aeval_rename]
    have he : C.upN P 3 ∘ (![0, 2, 4] : Fin 3 → Fin 8) =
        ![C.lowerOnePair 0, C.lowerOnePair 1, C.root P 1] := by
      funext i
      fin_cases i <;> rfl
    rw [he, hr]
    exact (RationalGraphThree.aeval_vec3_div_eq_zero_iff_graph_dvd
      C.lowerOnePair hp hb hcop (RationalGraphThree.graph a b)).mpr (dvd_refl _)
  rintro ⟨q, hq⟩
  apply hQ
  rw [hq, map_mul, hz, zero_mul]

end Context

variable [IsAlgClosed K] [CharZero K]

/-- Every reduced representation of the actual private root has the same
two-slot support after transfer, under the negation of global E2. -/
theorem main_private_graph_support_eq_zero_four (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    ∀ a b : MvPolynomial (Fin 2) K, b ≠ 0 → IsRelPrime a b →
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b →
      (rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)).vars = {0, 4} := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C a b hb hcop hr
  let η := RationalGraphThree.graph a b
  let t : Fin 3 → Fin 8 := ![0, 2, 4]
  have ht : Injective t := by decide
  let g := rename t η
  have hg : Irreducible g :=
    (prime_rename_of_injective ht (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (RationalGraphThree.irreducible_graph hb hcop))).irreducible
  have hgs : g.vars ⊆ {0, 2, 4} := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (vars_rename t η hk)
    fin_cases i <;> decide
  have hgdeg (i : Fin 3) : g.degreeOf (t i) = η.degreeOf i :=
    degreeOf_rename_of_injective ht i
  have haL := (C.finite_face_chart hP hMA hvars rfl hs h4 hirr hNo hAll
    (by decide) hd).1
  have hg0 : (0 : Fin 8) ∈ g.vars := by
    apply mem_vars_iff_degreeOf_ne_zero.mpr
    change g.degreeOf (t 0) ≠ 0
    rw [hgdeg]
    exact mem_vars_iff_degreeOf_ne_zero.mp
      (C.lowerOne_graph_first_active hMA rfl hs (haL 1) hD3 hb hcop hr)
  have hg4 : (4 : Fin 8) ∈ g.vars := by
    apply mem_vars_iff_degreeOf_ne_zero.mpr
    change g.degreeOf (t 2) ≠ 0
    rw [hgdeg, RationalGraphThree.degreeOf_two_graph hb]
    decide
  have hdg : g ∣ splitDet P 5 :=
    C.lowerOne_graph_dvd hP hMA hvars rfl hs h4 (haL 1) hd
      (splitDet5_upperFour_zero_residue P h hP hMA hvars hGA hs h4 hirr hNo
        hd hD3 hnot24) hb hcop hr
  have hng : ¬ g ∣ splitDet P 3 :=
    C.lowerOne_graph_not_dvd (firstFace_vars hs) hb hcop hr
      (upperFour_splitDet3_ne_residue P h hP hMA hvars hGA hs h4 hirr hNo hAll
        hd hD3 hnot24)
  have hn24 : ¬ g.vars ⊆ {2, 4} := fun hh ↦ (by decide : (0 : Fin 8) ∉
    ({2, 4} : Finset _)) (hh hg0)
  exact main_face_support_eq_zero_four P g hP hMA hvars hGA
    (hgs.trans (by decide)) hg4 hg hNo hAll hdg hng hn24 hE2

/-- The actual private rational map depends on its first input alone.
This holds for every reduced pair representing that root, so all previously
constructed annihilator and comparison identities can keep their witnesses. -/
theorem main_private_pair_support (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    ∀ a b : MvPolynomial (Fin 2) K, b ≠ 0 → IsRelPrime a b →
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b →
      a.vars ⊆ {0} ∧ b.vars ⊆ {0} := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  intro C a b hb hcop hr
  have hg := main_private_graph_support_eq_zero_four P h hP hMA hvars hGA
    hs h4 hirr hNo hAll hd hD3 hnot24 hE2 a b hb hcop hr
  have hn : Fin.castSucc (1 : Fin 2) ∉ (RationalGraphThree.graph a b).vars := by
    intro hm
    have he : (2 : Fin 8) ∈
        (rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)).vars := by
      apply mem_vars_iff_degreeOf_ne_zero.mpr
      change degreeOf ((![0, 2, 4] : Fin 3 → Fin 8) 1)
        (rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)) ≠ 0
      rw [degreeOf_rename_of_injective (by decide : Injective
        (![0, 2, 4] : Fin 3 → Fin 8))]
      exact mem_vars_iff_degreeOf_ne_zero.mp hm
    rw [hg] at he
    norm_num at he
  obtain ⟨ha1, hb1⟩ := RationalGraphThree.notMem_coefficients_of_notMem_graph hn
  constructor
  · intro i hi
    fin_cases i
    · simp
    · exact (ha1 hi).elim
  · intro i hi
    fin_cases i
    · simp
    · exact (hb1 hi).elim

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
