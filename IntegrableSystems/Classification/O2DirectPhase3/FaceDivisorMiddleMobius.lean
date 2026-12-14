/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleUnivariate
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleGraphActivity
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBFactorAlg

/-!
# Invertible Möbius graphs on the actual middle branch

The original face and its chosen transferred private graph are both
graphs of invertible Möbius maps between slots 0 and 5. This does not
identify those two maps, assert a diagonal-type placement, or supply
the remaining coefficient normal form.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2Direct
open IntegrableSystems.CubeType.O2DirectPhase2
open IntegrableSystems.CubeType.O2DirectPhase3.FaceLemmaAux
open IntegrableSystems.CubeType.O2DirectPhase3.DiagTypeAux
open O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- The original middle factor is the graph of an invertible map
between its two endpoint slots. -/
theorem middle_face_mobius (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) (hE2 : ¬ EscapeE2 P) :
    ∃ m : K × K × K × K, gdet m ≠ 0 ∧ h = mobGraph m 0 5 := by
  have hs' := middle_face_support_eq_zero_five P h hP hMA hvars hGA hs h5 hirr
    hNo hAll hd hD2 hnot15 hE2
  let H := rename (faceMap 1) h
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  have hA0 := middle_upperOne_slope_ne_residue H hP hMA hvars hGA rfl
    hs h5 hirr hNo hAll hd hD2
  have hmh := ((ofPrime H).middle_face_degree_of_upperOne_slope hP hMA hvars hGA rfl
    hs h5 hirr hNo hd hA0).1
  obtain ⟨m, hm⟩ := eq_mobGraph_of_biaffine (hs'.le) (hmh 0) (hmh 5)
  refine ⟨m, gdet_ne_zero_of_irreducible_mobGraph (by decide : (0 : Fin 8) ≠ 5) ?_ ?_ ?_, hm⟩
  · rwa [← hm]
  · rw [← hm, hs']
    decide
  · rwa [← hm]

omit [IsAlgClosed K] [CharZero K] in
/-- Coefficient support and first-input activity identify the same private graph as Mobius. -/
theorem middle_private_graph_mobius_of_support
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hcop : IsRelPrime a b)
    (ha' : ∀ i, a.degreeOf i ≤ 1) (hb' : ∀ i, b.degreeOf i ≤ 1)
    (has : a.vars ⊆ {0}) (hbs : b.vars ⊆ {0})
    (h0 : (0 : Fin 3) ∈ (RationalGraphThree.graph a b).vars) :
    ∃ m : K × K × K × K, gdet m ≠ 0 ∧
      rename (![0, 1, 5] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) = mobGraph m 0 5 := by
  let t : Fin 3 → Fin 8 := ![0, 1, 5]
  have ht : Injective t := by decide
  let f := RationalGraphThree.graph a b
  let g := rename t f
  have hr (p : MvPolynomial (Fin 2) K) (hp : p.vars ⊆ {0}) :
      (rename Fin.castSucc p).vars ⊆ ({0} : Finset (Fin 3)) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (vars_rename Fin.castSucc p hi)
    have hj0 : j = 0 := mem_singleton.mp (hp hj)
    subst j
    decide
  have hf : f.vars ⊆ {0, 2} := by
    intro i hi
    rcases mem_union.mp (vars_sub_subset _ hi) with hi | hi
    · rcases mem_union.mp (vars_mul _ _ hi) with hi | hi
      · have hi0 : i = 0 := mem_singleton.mp (hr b hbs hi)
        subst i
        decide
      · have hi2 : i = 2 := by simpa only [vars_X, mem_singleton] using hi
        subst i
        decide
    · have hi0 : i = 0 := mem_singleton.mp (hr a has hi)
      subst i
      decide
  have hg : g.vars ⊆ {0, 5} := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (vars_rename t f hi)
    have hj' := hf hj
    simp only [mem_insert, mem_singleton] at hj'
    rcases hj' with rfl | rfl <;> decide
  have hdeg (i : Fin 3) : g.degreeOf (t i) = f.degreeOf i :=
    degreeOf_rename_of_injective ht i
  have hgi : Irreducible g :=
    (prime_rename_of_injective ht (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (RationalGraphThree.irreducible_graph hb hcop))).irreducible
  have hg0 : (0 : Fin 8) ∈ g.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    change g.degreeOf (t 0) ≠ 0
    rw [hdeg]
    exact mem_vars_iff_degreeOf_ne_zero.mp h0
  have hg5 : (5 : Fin 8) ∈ g.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    change g.degreeOf (t 2) ≠ 0
    rw [hdeg, RationalGraphThree.degreeOf_two_graph hb]
    decide
  obtain ⟨m, hm⟩ := eq_mobGraph_of_biaffine hg
    ((hdeg 0).le.trans (RationalGraphThree.degreeOf_graph_le_one ha' hb' 0))
    ((hdeg 2).le.trans (RationalGraphThree.degreeOf_graph_le_one ha' hb' 2))
  exact ⟨m, gdet_ne_zero_of_irreducible_mobGraph (by decide : (0 : Fin 8) ≠ 5)
    (hm ▸ hgi) (hm ▸ hg0) (hm ▸ hg5), hm⟩

/-- The chosen reduced actual private pair gives an invertible graph on the same endpoints. -/
theorem middle_private_graph_mobius_residue
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : H = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2)
    (hnot15 : ¬ h.vars ⊆ {1, 5}) (hNE : ¬ EscapeE2 P)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hcop : IsRelPrime a b)
    (ha' : ∀ i, a.degreeOf i ≤ 1) (hb' : ∀ i, b.degreeOf i ≤ 1)
    (hr : (ofPrime H).root P 2 = aeval (ofPrime H).middleLowerTwoPair a /
      aeval (ofPrime H).middleLowerTwoPair b) :
    ∃ m : K × K × K × K, gdet m ≠ 0 ∧
      rename (![0, 1, 5] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) = mobGraph m 0 5 := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  obtain ⟨has, hbs⟩ := middle_private_pair_support_residue H hP hMA hvars hGA hC
    hs h5 hirr hNo hAll hd hD2 hnot15 hNE hb hcop ha' hb' hr
  have haL := C.middle_lower_slopes_ne_of_factor hMA hvars hC hs h5 hirr hNo
    (by decide) hd
  exact middle_private_graph_mobius_of_support hb hcop ha' hb' has hbs
    (C.middle_lowerTwo_graph_first_active hMA hC hs (haL 2) hD2 hb hcop hr)

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
