/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorPairField
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorAlgebraicRelation
public import IntegrableSystems.Classification.O2DirectPhase3.FieldSpecializationQuotient

/-!
# Actual O2 descent of the private lower root

On the main first-face D5 branch, the lower root `y124` is a rational
function over the original field `K` of only `x4,x24`. The conclusion is
an explicit polynomial quotient with a surviving denominator. Algebraic
closure is used for constant descent, not for relation extraction.

The temporary coefficient field includes `x14`; the relative Jacobian
and nonzero base relation then remove all of its coefficients at once.
NoE3All is not assumed. The exceptions `h ∣ D3` and support contained in
`{2,4}` remain outside this theorem. Separate degree bounds, reducedness
of the pair and the final face-type classification are not claimed here.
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

variable (C : Context K L)

/-- A base relation for the root and its two private coordinates yields
an actual base-field polynomial quotient with nonzero denominator. -/
theorem lowerOne_base_quotient_of_relation [IsAlgClosed K] [CharZero L]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hs : C.h.vars ⊆ {0, 1, 2, 5})
    (q : MvPolynomial (Fin 3) K) (hq : q ≠ 0)
    (hz : aeval ![C.ψ (X 4), C.ψ (X 9), C.root P 1] q = 0) :
    ∃ a b : MvPolynomial (Fin 2) K, b ≠ 0 ∧ aeval C.lowerOnePair b ≠ 0 ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b := by
  let e : Fin 3 → Option (Fin 2) := ![some 0, some 1, none]
  have he : Injective e := by decide
  have hq' : rename e q ≠ 0 := by
    intro hzero
    exact hq (rename_injective e he (by simpa only [map_zero] using hzero))
  have htuple : (fun i : Option (Fin 2) ↦ i.elim (C.root P 1) C.lowerOnePair) ∘ e =
      ![C.ψ (X 4), C.ψ (X 9), C.root P 1] := by
    funext j
    fin_cases j <;> rfl
  have hz' : aeval (fun i : Option (Fin 2) ↦ i.elim (C.root P 1) C.lowerOnePair)
      (rename e q) = 0 := by
    rw [aeval_rename, htuple]
    exact hz
  exact FieldSpecialization.exists_base_quotient_of_relation C.lowerOnePair
    (C.lowerOnePair_algebraicIndependent hs) (C.root P 1)
    (C.root_one_mem_adjoin_lowerOnePair hMA) (rename e q) hq' hz'

end Context

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- The actual lower root is a base-field rational function of `x4,x24`.
Every relation, independence and coefficient-field premise is discharged
from the stated O2 hypotheses, without NoE3All. -/
theorem lowerOne_base_quotient_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    ∃ a b : MvPolynomial (Fin 2) K, b ≠ 0 ∧ aeval C.lowerOnePair b ≠ 0 ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  obtain ⟨q, hq, hz⟩ := lowerOne_exists_relation_residue P h hP hMA hvars hGA
    hs h4 hirr hNo hd hD3 hnot24
  apply C.lowerOne_base_quotient_of_relation hMA (firstFace_vars hs) q hq hz

/-- Equivalent intermediate-field formulation of actual private-root descent. -/
theorem lowerOne_mem_base_residue (P h : MvPolynomial (Fin 8) K)
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 5)
    (hD3 : ¬ h ∣ splitDet P 3) (hnot24 : ¬ h.vars ⊆ {2, 4}) :
    let H := rename (faceMap 0) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
    let C := ofPrime H
    C.root P 1 ∈ IntermediateField.adjoin K (Set.range C.lowerOnePair) := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  intro C
  obtain ⟨a, b, _, _, he⟩ := lowerOne_base_quotient_residue P h hP hMA hvars hGA
    hs h4 hirr hNo hd hD3 hnot24
  exact (IntermediateField.mem_adjoin_range_iff K C.lowerOnePair (C.root P 1)).mpr ⟨a, b, he⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
