/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorGraphActivity
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorCoordinates

/-!
# The same private pair on the first two lower cubes

The actual annihilator gives y123=phi(x3,x23) as well as the already
checked y124=phi(x4,x24), with the same reduced separately affine pair.
The primitive graph on (0,2,4) uses both its first and output slots.
This prepares the comparison step; second-stage descent is not asserted.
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

variable {K : Type*} [Field K]

namespace Context

variable {L : Type*} [Field L] [Algebra K L] (C : Context K L)

/-- The private inputs of the first lower cube. -/
def lowerZeroPair : Fin 2 → L := ![C.ψ (X 3), C.ψ (X 8)]

/-- Literal placement of the private pair on the first lower cube. -/
theorem psi_rename_faceMap_zero_privatePairEmbed (g : MvPolynomial (Fin 2) K) :
    C.ψ (rename (faceMap 0) (rename privatePairEmbed g)) = aeval C.lowerZeroPair g := by
  change ((C.ψ.comp (rename (faceMap 0))).comp (rename privatePairEmbed)) g =
    aeval C.lowerZeroPair g
  congr 1
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i <;> simp [privatePairEmbed, lowerZeroPair, faceMap]

/-- An annihilator gives the same quotient on the first cube, with its
two denominator conditions made explicit. -/
theorem lowerZero_root_eq_of_annihilator [Infinite K]
    {P h : MvPolynomial (Fin 8) K} {a b : MvPolynomial (Fin 2) K}
    (hMA : PolyMA P) (hC : C.h = rename (faceMap 0) h)
    (hd : h ∣ faceAnnihilator P a b)
    (ha : C.aL P 0 ≠ 0) (hb : aeval C.lowerZeroPair b ≠ 0) :
    C.root P 0 = aeval C.lowerZeroPair a / aeval C.lowerZeroPair b := by
  have hz : C.ψ (rename (faceMap 0) (faceAnnihilator P a b)) = 0 := by
    rw [C.psi_eq_zero, hC]
    exact map_dvd _ hd
  simp only [faceAnnihilator, map_add, map_mul] at hz
  rw [C.psi_rename_faceMap_zero_privatePairEmbed,
    C.psi_rename_faceMap_zero_privatePairEmbed,
    ← lowerB_eq_rename hMA, ← lowerA_eq_rename hMA] at hz
  change aeval C.lowerZeroPair b * C.bL P 0 + aeval C.lowerZeroPair a * C.aL P 0 = 0 at hz
  rw [Context.root, div_eq_div_iff ha hb]
  linear_combination -hz

end Context

variable [CharZero K]

/-- The first private pair is independent on any prime divisor using x12. -/
theorem lowerZeroPair_algebraicIndependent
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (h5 : (5 : Fin 11) ∈ H.vars) :
    AlgebraicIndependent K (ofPrime H).lowerZeroPair := by
  have he := coordinates_away_algebraicIndependent H 5 h5
    (![3, 8] : Fin 2 → Fin 11) (by decide) (by decide)
  convert he using 1
  funext i
  fin_cases i <;> rfl

variable [IsAlgClosed K]

/-- Both lower private quotients and the active transferred graph use
one and the same reduced affine pair, derived from the actual O2 premises. -/
theorem paired_private_roots_residue (P h : MvPolynomial (Fin 8) K)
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
      b ≠ 0 ∧ IsRelPrime a b ∧
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      aeval C.lowerZeroPair b ≠ 0 ∧ aeval C.lowerOnePair b ≠ 0 ∧
      C.root P 0 = aeval C.lowerZeroPair a / aeval C.lowerZeroPair b ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b ∧
      Irreducible (RationalGraphThree.graph a b) ∧
      (∀ i, (RationalGraphThree.graph a b).degreeOf i ≤ 1) ∧
      (0 : Fin 3) ∈ (RationalGraphThree.graph a b).vars ∧
      (RationalGraphThree.graph a b).degreeOf 2 = 1 ∧
      rename ![0, 2, 4] (RationalGraphThree.graph a b) ∣ splitDet P 5 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  obtain ⟨a, b, hb, hb1, hcop, ha', hb', hr1, hi, hdeg, hdeg2, hdg⟩ :=
    lowerOne_graph_factor_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  have haL := C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd
  have hdiv := C.dvd_faceAnnihilator_of_root_eq hMA rfl hs (haL 1) hb1 hr1
  have hb0 : aeval C.lowerZeroPair b ≠ 0 := by
    intro hz
    exact hb ((lowerZeroPair_algebraicIndependent H (firstFace_active h4))
      (by simpa only [map_zero] using hz))
  exact ⟨a, b, hb, hcop, ha', hb', hb0, hb1,
    C.lowerZero_root_eq_of_annihilator hMA rfl hdiv (haL 0) hb0,
    hr1, hi, hdeg, C.lowerOne_graph_first_active hMA rfl hs (haL 1) hD3 hb hcop hr1,
    hdeg2, hdg⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
