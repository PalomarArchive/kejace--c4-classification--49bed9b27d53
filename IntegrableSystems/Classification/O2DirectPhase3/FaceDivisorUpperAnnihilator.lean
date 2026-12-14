/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorUpperGraphKernel

/-!
# The second-stage annihilator is divisible by the actual private graph

The common upper root's reduced affine pair yields a nonzero annihilator
in the original eight-variable polynomial ring. The original private graph
divides it and D5, while its top slope survives. No nondivisibility by D3
of the transferred graph is assumed or concluded.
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

/-- An annihilator never uses the output slot. -/
theorem notMem_vars_faceAnnihilator_seven {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (a b : MvPolynomial (Fin 2) K) :
    (7 : Fin 8) ∉ (faceAnnihilator P a b).vars := by
  intro hm
  rcases mem_union.mp (vars_add_subset _ _ hm) with hm | hm
  · rcases mem_union.mp (vars_mul _ _ hm) with hm | hm
    · exact notMem_vars_rename_privatePairEmbed b (by decide) (by decide) hm
    · exact notMem_vars_evalVarZero 7 P hm
  · rcases mem_union.mp (vars_mul _ _ hm) with hm | hm
    · exact notMem_vars_rename_privatePairEmbed a (by decide) (by decide) hm
    · exact notMem_vars_pderiv_of_deg_le_one (hMA 7) hm

namespace Context

variable (C : Context K L)

/-- A two-input upper quotient annihilates its original ambient polynomial. -/
theorem aeval_upper_faceAnnihilator_zero {P : MvPolynomial (Fin 8) K}
    {a b : MvPolynomial (Fin 2) K}
    (ha : aeval (C.upN P 3) (pderiv 7 P) ≠ 0)
    (hb : aeval (C.upperCommonPair P) b ≠ 0)
    (hr : C.upRoot P 3 = aeval (C.upperCommonPair P) a /
      aeval (C.upperCommonPair P) b) :
    aeval (C.upN P 3) (faceAnnihilator P a b) = 0 := by
  have ht : C.upN P 3 ∘ privatePairEmbed = C.upperCommonPair P := by
    funext i
    fin_cases i <;> rfl
  simp only [faceAnnihilator, map_add, map_mul, aeval_rename, ht]
  rw [upRoot, div_eq_div_iff ha hb] at hr
  linear_combination -hr

/-- The original private graph divides the second-stage annihilator. -/
theorem lowerOne_graph_dvd_upper_faceAnnihilator [Infinite K] [CharZero L]
    {P : MvPolynomial (Fin 8) K} (hP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (h5 : (5 : Fin 11) ∈ C.h.vars)
    {a b u v : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hcop : IsRelPrime a b)
    (hbL : aeval C.lowerOnePair b ≠ 0)
    (hr : C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b)
    (ha : aeval (C.upN P 3) (pderiv 7 P) ≠ 0)
    (hv : aeval (C.upperCommonPair P) v ≠ 0)
    (huv : C.upRoot P 3 = aeval (C.upperCommonPair P) u /
      aeval (C.upperCommonPair P) v) :
    rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ faceAnnihilator P u v :=
  C.lowerOne_graph_dvd_of_affine_vanish hP hMA hvars hs h5 hb hcop hbL hr
    (degreeOf_faceAnnihilator_le_one_of_ne hMA u v (by decide) (by decide))
    (notMem_vars_faceAnnihilator_seven hMA u v)
    (C.aeval_upper_faceAnnihilator_zero ha hv huv)

end Context

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Actual two-stage descent with reduced affine pairs, a surviving graph
slope, and a nonzero ambient annihilator divisible by the same graph. -/
theorem two_stage_private_graph_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    ∃ a b u v : MvPolynomial (Fin 2) K,
      b ≠ 0 ∧ IsRelPrime a b ∧ (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      aeval C.lowerOnePair b ≠ 0 ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b ∧
      v ≠ 0 ∧ IsRelPrime u v ∧ (∀ i, u.degreeOf i ≤ 1) ∧ (∀ i, v.degreeOf i ≤ 1) ∧
      aeval (C.upperCommonPair P) v ≠ 0 ∧
      C.upRoot P 3 = aeval (C.upperCommonPair P) u / aeval (C.upperCommonPair P) v ∧
      Irreducible (rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b)) ∧
      rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ splitDet P 5 ∧
      ¬ rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ pderiv 7 P ∧
      rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ faceAnnihilator P u v ∧
      faceAnnihilator P u v ≠ 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  obtain ⟨a, b, hb, hcop, ha', hb', _, hbL, _, hr, hi, _, _, _, hdg⟩ :=
    paired_private_roots_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  obtain ⟨u, v, hv, hvL, hcop', hu', hv', huv⟩ :=
    common_upper_output_reduced_affine_residue P h hP hMA hvars hGA hs h4 hirr hNo
      hAll hd hD3 hnot24
  have hig : Irreducible (rename (![0, 2, 4] : Fin 3 → Fin 8)
      (RationalGraphThree.graph a b)) :=
    (prime_rename_of_injective (by decide)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi)).irreducible
  have hAn := hNo 5 (by decide) _ hig hdg
  have ha := (C.finite_face_chart hP hMA hvars rfl hs h4 hirr hNo hAll
    (by decide) hd).2 3 (Or.inr rfl)
  exact ⟨a, b, u, v, hb, hcop, ha', hb', hbL, hr, hv, hcop', hu', hv', hvL, huv,
    hig, hdg, hAn, C.lowerOne_graph_dvd_upper_faceAnnihilator hP hMA hvars
      (firstFace_vars hs) (firstFace_active h4) hb hcop hbL hr ha hvL huv,
    faceAnnihilator_ne_zero hP hMA hvars hv⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
