/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorConstants
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorDominance

/-!
# The first-face differential descent step in the actual residue field

The two exceptions `h ∣ D₃` and `vars(h) ⊆ {2,4}` are retained explicitly.
Outside them, the seven-entry Jacobian discharges the second upper slope
in the moving-entry and differential-constant lemmas. No algebraic-closure
or `NoE3All` hypothesis is needed for these differential conclusions.

Identifying the resulting constant field with `K(X₃,X₆)` is a further step,
not asserted here. The general face-type obligation remains open.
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

/-- The moving-entry equation with the second upper slope proved, rather than assumed. -/
theorem splitDet5_upperFour_zero_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    aeval ((ofPrime H).upN P 3) (splitDet P 5) = 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  exact (ofPrime H).splitDet5_upperFour_zero_of_upperTwo_slope hP hMA hvars hGA rfl hs h4
    hirr hNo hd (upperTwo_slope_ne_residue P h hP hMA hvars hs h4 hirr hNo
      (by decide) hd hD3 hnot24)

/-- Every derivation fixing the four raw inputs of upper cube 4 kills `y124`.
All nonzero-slope inputs are discharged from the stated polynomial hypotheses. -/
theorem lowerOne_derivation_zero_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    ∀ δ : Derivation K (resF (Ideal.span {H})) (resF (Ideal.span {H})),
      (∀ k : Fin 4, δ (C.ψ (X (upperRaw 3 k))) = 0) → δ (C.root P 1) = 0 := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C δ hδ
  apply (ofPrime H).lowerOne_derivation_zero_of_upper_splitDet hP hMA hvars
    (firstFace_vars hs) (firstFace_active h4) δ hδ
  exact splitDet5_upperFour_zero_residue P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
