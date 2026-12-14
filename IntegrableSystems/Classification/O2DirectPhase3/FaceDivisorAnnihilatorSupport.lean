/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMobius

/-!
# One-variable support for the actual annihilator pair

Ambient annihilator divisibility gives the lower-root identity on the
same face divisor. A nonzero private denominator survives there by
algebraic independence. Thus the main-branch support theorem applies
to any reduced annihilator pair, including the upper pair retained by
the two-stage descent.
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

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace Context

/-- The inverse of the annihilator construction, with each denominator
explicitly nonzero in the same residue field. -/
theorem root_eq_of_dvd_faceAnnihilator [Infinite K] (C : Context K L)
    {P h : MvPolynomial (Fin 8) K} {a b : MvPolynomial (Fin 2) K}
    (hMA : PolyMA P) (hC : C.h = rename (faceMap 0) h)
    (hs : h.vars ⊆ {0, 1, 2, 4})
    (ha : C.aL P 1 ≠ 0) (hb : aeval C.lowerOnePair b ≠ 0)
    (hQ : h ∣ faceAnnihilator P a b) :
    C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b := by
  have hz : C.ψ (rename (faceMap 1) (faceAnnihilator P a b)) = 0 := by
    rw [C.psi_eq_zero, hC, firstFace_rename_eq hs]
    exact map_dvd (rename (faceMap 1)) hQ
  have hc : aeval C.lowerOnePair b * C.bL P 1 +
      aeval C.lowerOnePair a * C.aL P 1 = 0 := by
    simpa only [Context.aL, Context.bL, faceAnnihilator, map_add, map_mul,
      C.psi_rename_faceMap_one_privatePairEmbed,
      ← lowerB_eq_rename hMA, ← lowerA_eq_rename hMA] using hz
  rw [Context.root, div_eq_div_iff ha hb]
  linear_combination -hc

end Context

variable [CharZero K]

/-- A nonzero private denominator survives on the actual face divisor,
and an ambient annihilator relation becomes the root identity there.
Generic agreement, algebraic closure and NoE3All are unnecessary. -/
theorem annihilator_root_residue (P h : MvPolynomial (Fin 8) K)
    (hMA : PolyMA P) (hvars : P.vars = univ)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0)
    (hQ : h ∣ faceAnnihilator P a b) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    aeval C.lowerOnePair b ≠ 0 ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  have hp : AlgebraicIndependent K C.lowerOnePair :=
    AlgebraicIndependent.restrictScalars (algebraMap K C.pairCoefficientField).injective
      (C.lowerOnePair_algebraicIndependent (firstFace_vars hs))
  have hbL : aeval C.lowerOnePair b ≠ 0 :=
    fun hz ↦ hb (hp.eq_zero_of_aeval_eq_zero b hz)
  have haL : C.aL P 1 ≠ 0 :=
    C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd 1
  exact ⟨hbL, C.root_eq_of_dvd_faceAnnihilator hMA rfl hs haL hbL hQ⟩

variable [IsAlgClosed K]

/-- Every reduced pair annihilating the main face omits its second input. -/
theorem main_annihilator_pair_support (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hcop : IsRelPrime a b)
    (hQ : h ∣ faceAnnihilator P a b) : a.vars ⊆ {0} ∧ b.vars ⊆ {0} := by
  have hr := annihilator_root_residue P h hMA hvars hs h4 hirr hNo hd hb hQ
  exact main_private_pair_support P h hP hMA hvars hGA hs h4 hirr hNo hAll
    hd hD3 hnot24 hE2 a b hb hcop hr.2

/-- The same affine annihilator pair gives an invertible Mobius graph. -/
theorem main_annihilator_graph_mobius (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 5) (hD3 : ¬ h ∣ splitDet P 3)
    (hnot24 : ¬ h.vars ⊆ {2, 4}) (hE2 : ¬ EscapeE2 P)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hcop : IsRelPrime a b)
    (ha' : ∀ i, a.degreeOf i ≤ 1) (hb' : ∀ i, b.degreeOf i ≤ 1)
    (hQ : h ∣ faceAnnihilator P a b) :
    ∃ m : K × K × K × K, gdet m ≠ 0 ∧
      rename (![0, 2, 4] : Fin 3 → Fin 8) (RationalGraphThree.graph a b) =
        mobGraph m 0 4 := by
  have hr := annihilator_root_residue P h hMA hvars hs h4 hirr hNo hd hb hQ
  exact main_private_graph_mobius P h hP hMA hvars hGA hs h4 hirr hNo hAll
    hd hD3 hnot24 hE2 a b hb hcop ha' hb' hr.2

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
