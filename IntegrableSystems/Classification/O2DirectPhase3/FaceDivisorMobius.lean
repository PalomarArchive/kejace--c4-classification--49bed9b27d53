/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorTwoSlotGraph
public import IntegrableSystems.Classification.O2DirectPhase3.BranchBFactorAlg

/-!
# Invertible Möbius graphs on the actual main branch

The original face and its chosen transferred private graph are both
graphs of invertible Möbius maps between slots 0 and 4. This does not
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

/-- The original main-branch factor is the graph of an invertible map
between its two endpoint slots. -/
theorem main_face_mobius (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P) :
    ∃ m : K × K × K × K, gdet m ≠ 0 ∧ h = mobGraph m 0 4 := by
  have hs' := main_face_support_eq_zero_four P h hP hMA hvars hGA hs h4 hirr
    hNo hAll hd hD3 hnot24 hE2
  obtain ⟨_, _, _, _, _, hmh, _⟩ := faceAnnihilator_and_polyMA_residue P h hP hMA
    hvars hGA hs h4 hirr hNo hd hD3 hnot24
  obtain ⟨m, hm⟩ := eq_mobGraph_of_biaffine (hs'.le) (hmh 0) (hmh 4)
  refine ⟨m, gdet_ne_zero_of_irreducible_mobGraph (by decide : (0 : Fin 8) ≠ 4) ?_ ?_ ?_, hm⟩
  · rwa [← hm]
  · rw [← hm, hs']
    decide
  · rwa [← hm]

/-- The same reduced affine pair used in private-root descent gives an
invertible Möbius graph. The pair and every identity involving it remain
unchanged; no unrelated successor is chosen. -/
theorem main_private_graph_mobius (P h : MvPolynomial (Fin 8) K)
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
      (∀ i, a.degreeOf i ≤ 1) → (∀ i, b.degreeOf i ≤ 1) →
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b →
      ∃ m : K × K × K × K, gdet m ≠ 0 ∧
        rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) =
          mobGraph m 0 4 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  intro C a b hb hcop ha' hb' hr
  let t : Fin 3 → Fin 8 := ![0, 2, 4]
  have ht : Injective t := by decide
  let g := rename t (RationalGraphThree.graph a b)
  have hg : g.vars = {0, 4} := main_private_graph_support_eq_zero_four P h hP hMA
    hvars hGA hs h4 hirr hNo hAll hd hD3 hnot24 hE2 a b hb hcop hr
  have hdeg (i : Fin 3) : g.degreeOf (t i) ≤ 1 := by
    rw [degreeOf_rename_of_injective ht]
    exact RationalGraphThree.degreeOf_graph_le_one ha' hb' i
  have hig : Irreducible g :=
    (prime_rename_of_injective ht (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (RationalGraphThree.irreducible_graph hb hcop))).irreducible
  obtain ⟨m, hm⟩ := eq_mobGraph_of_biaffine hg.le (hdeg 0) (hdeg 2)
  refine ⟨m, gdet_ne_zero_of_irreducible_mobGraph (by decide : (0 : Fin 8) ≠ 4) ?_ ?_ ?_, hm⟩
  · rwa [← hm]
  · rw [← hm, hg]
    decide
  · rw [← hm, hg]
    decide

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
