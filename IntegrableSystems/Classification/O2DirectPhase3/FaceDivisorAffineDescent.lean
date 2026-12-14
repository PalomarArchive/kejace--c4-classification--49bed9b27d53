/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorPrivateDescent
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorPairPolynomials
public import IntegrableSystems.Classification.O2DirectPhase3.FieldSpecializationBoundedQuotient
public import IntegrableSystems.Classification.O2DirectPhase3.ReducedPolynomialPair

/-!
# Separate degree bounds in the actual private-root descent

The already checked base quotient is compared with the original separately
affine pair over the temporary coefficient field. Coefficient specialization
preserves their cross relation and the pair's monomial supports. This yields
an actual separately affine pair over K, without assuming any coprimality
statement after extending coefficients.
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

/-- A nonzero base relation produces a separately affine base quotient
for the actual lower root, provided the original lower slope survives. -/
theorem lowerOne_affine_quotient_of_relation [IsAlgClosed K] [CharZero L]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hs : C.h.vars ⊆ {0, 1, 2, 5}) (ha : C.aL P 1 ≠ 0)
    (q : MvPolynomial (Fin 3) K) (hq : q ≠ 0)
    (hz : aeval ![C.ψ (X 4), C.ψ (X 9), C.root P 1] q = 0) :
    ∃ a b : MvPolynomial (Fin 2) K, b ≠ 0 ∧ aeval C.lowerOnePair b ≠ 0 ∧
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b := by
  obtain ⟨u, v, _, hv, huv⟩ := C.lowerOne_base_quotient_of_relation hMA hs q hq hz
  obtain ⟨a, b, _, hb, ha', hb', hab⟩ := C.root_one_exists_affine_pair hMA ha
  exact FieldSpecialization.exists_bounded_base_quotient C.lowerOnePair
    (C.lowerOnePair_algebraicIndependent hs) (C.root P 1) u v hv huv a b hb hab
    (fun _ ↦ 1) (fun _ ↦ 1) ha' hb'

end Context

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- The actual first-face private root has a separately affine base pair.
No algebraic-independence, field-membership, or representation premise
remains to be supplied. The two main-branch exceptions are retained. -/
theorem lowerOne_affine_quotient_residue (P h : MvPolynomial (Fin 8) K)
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
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  obtain ⟨q, hq, hz⟩ := lowerOne_exists_relation_residue P h hP hMA hvars hGA
    hs h4 hirr hNo hd hD3 hnot24
  exact C.lowerOne_affine_quotient_of_relation hMA (firstFace_vars hs)
    (C.lower_slopes_ne_of_factor hMA hvars rfl hs h4 hirr hNo (by decide) hd 1) q hq hz

/-- The actual private root has a reduced, separately affine pair over K,
with a nonzero evaluated denominator. Reducedness is established over K
after specialization, so no extension-of-coprimality theorem is assumed. -/
theorem lowerOne_reduced_quotient_residue (P h : MvPolynomial (Fin 8) K)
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
      IsRelPrime a b ∧ (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      C.root P 1 = aeval C.lowerOnePair a / aeval C.lowerOnePair b := by
  intro H
  have : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (firstFace_prime hirr).ne_zero).mpr (firstFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  obtain ⟨a, b, hb, _, ha', hb', he⟩ := lowerOne_affine_quotient_residue
    P h hP hMA hvars hGA hs h4 hirr hNo hd hD3 hnot24
  have ht : AlgebraicIndependent K C.lowerOnePair :=
    AlgebraicIndependent.restrictScalars (algebraMap K C.pairCoefficientField).injective
      (C.lowerOnePair_algebraicIndependent (firstFace_vars hs))
  obtain ⟨a₀, b₀, hb₀, hb₀L, hcop, _, hquot, ha₀, hb₀deg⟩ :=
    ReducedPolynomialPair.exists_reduced_separatelyAffine_pair_eval_div
      (aeval C.lowerOnePair).toRingHom ht hb ha' hb'
  exact ⟨a₀, b₀, hb₀, hb₀L, hcop, ha₀, hb₀deg, he.trans hquot⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
