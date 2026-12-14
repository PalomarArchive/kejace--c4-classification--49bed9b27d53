/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddlePrivateDescent
public import IntegrableSystems.Classification.O2DirectPhase3.PartialPolynomialDegree
public import IntegrableSystems.Classification.O2DirectPhase3.SplitDetMobius
public import IntegrableSystems.Classification.O2DirectPhase3.FieldSpecializationBoundedQuotient
public import IntegrableSystems.Classification.O2DirectPhase3.ReducedPolynomialPair

/-!
# Reduced separately affine middle private roots

The literal lower2 polynomial supplies separate degree bounds over its
actual temporary coefficient field. Specialization retains these bounds,
and reduction over the original field gives a coprime quotient with a
nonzero evaluated denominator. The first upper slope remains explicit
on the regular-branch endpoint; the non-D2 wrapper derives it internally.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace Context
variable (C : Context K L)

/-- The literal private substitution preserves the two individual degree bounds. -/
theorem degreeOf_middleLowerTwoPoly_le (G : MvPolynomial (Fin 8) K) (i : Fin 2) :
    (C.middleLowerTwoPoly G).degreeOf i ≤ G.degreeOf (![2, 4] i) := by
  apply PartialPolynomialDegree.degreeOf_eval₂_le
  intro k
  fin_cases i <;> fin_cases k <;> simp [middleLowerTwoCoordPoly, degreeOf_X]

/-- The actual lower2 numerator and denominator are separately affine over the temporary field. -/
theorem middle_root_two_exists_affine_pair [Infinite K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (ha : C.aL P 2 ≠ 0) :
    ∃ a b : MvPolynomial (Fin 2) C.middlePairCoefficientField,
      b ≠ 0 ∧ aeval C.middleLowerTwoPair b ≠ 0 ∧
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      C.root P 2 = aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b := by
  let a := -C.middleLowerTwoPoly (evalVarZero 7 P)
  let b := C.middleLowerTwoPoly (pderiv 7 P)
  have hbe : aeval C.middleLowerTwoPair b = C.aL P 2 := by
    dsimp only [b]
    rw [C.aeval_middleLowerTwoPoly (notMem_vars_pderiv_of_deg_le_one (hMA 7)),
      aL, lowerA_eq_rename hMA]
  have hb : aeval C.middleLowerTwoPair b ≠ 0 := by rwa [hbe]
  refine ⟨a, b, fun hzero ↦ hb (by rw [hzero, map_zero]), hb, ?_, ?_,
    C.middle_root_two_eq_quotient hMA⟩
  · intro i
    dsimp only [a]
    rw [degreeOf_neg]
    exact (C.degreeOf_middleLowerTwoPoly_le _ i).trans
      ((SplitDetMobius.degreeOf_evalVarZero_le 7 (![2, 4] i) P).trans (hMA _))
  · intro i
    exact (C.degreeOf_middleLowerTwoPoly_le _ i).trans
      ((degreeOf_pderiv_le_self 7 (![2, 4] i) P).trans (hMA _))

/-- The regular middle branch has a reduced, separately affine quotient over the original field. -/
theorem middle_lowerTwo_reduced_of_upperOne_slope [IsAlgClosed K] [CharZero L]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : C.h = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 6)
    (hA : aeval (C.upN P 0) (pderiv 7 P) ≠ 0) :
    ∃ a b : MvPolynomial (Fin 2) K, b ≠ 0 ∧ aeval C.middleLowerTwoPair b ≠ 0 ∧
      IsRelPrime a b ∧ (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      C.root P 2 = aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b := by
  have hsH : C.h.vars ⊆ {0, 1, 4, 7} := by rw [hC]; exact middleFace_vars hs
  have ha := C.middle_lower_slopes_ne_of_factor hMA hvars hC hs h5 hirr hNo (by decide) hd
  obtain ⟨u, v, _, hv, huv⟩ := C.middle_lowerTwo_base_quotient_of_upperOne_slope
    hP hMA hvars hGA hC hs h5 hirr hNo hd hA
  obtain ⟨a, b, _, hb, ha', hb', hab⟩ := C.middle_root_two_exists_affine_pair hMA (ha 2)
  obtain ⟨a₁, b₁, hb₁, _, ha₁, hb₁deg, hab₁⟩ :=
    FieldSpecialization.exists_bounded_base_quotient C.middleLowerTwoPair
      (C.middleLowerTwoPair_algebraicIndependent hsH) (C.root P 2) u v hv huv a b hb hab
      (fun _ ↦ 1) (fun _ ↦ 1) ha' hb'
  have ht : AlgebraicIndependent K C.middleLowerTwoPair :=
    AlgebraicIndependent.restrictScalars (algebraMap K C.middlePairCoefficientField).injective
      (C.middleLowerTwoPair_algebraicIndependent hsH)
  obtain ⟨a₀, b₀, hb₀, hb₀L, hcop, _, hquot, ha₀, hb₀deg⟩ :=
    ReducedPolynomialPair.exists_reduced_separatelyAffine_pair_eval_div
      (aeval C.middleLowerTwoPair).toRingHom ht hb₁ ha₁ hb₁deg
  exact ⟨a₀, b₀, hb₀, hb₀L, hcop, ha₀, hb₀deg, hab₁.trans hquot⟩

end Context

/-- Original non-D2 middle factors give the reduced pair with every chart premise discharged. -/
theorem middle_lowerTwo_reduced_residue [IsAlgClosed K] [CharZero K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : H = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2) :
    ∃ a b : MvPolynomial (Fin 2) K, b ≠ 0 ∧
      aeval (ofPrime H).middleLowerTwoPair b ≠ 0 ∧ IsRelPrime a b ∧
      (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      (ofPrime H).root P 2 = aeval (ofPrime H).middleLowerTwoPair a /
        aeval (ofPrime H).middleLowerTwoPair b := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  exact (ofPrime H).middle_lowerTwo_reduced_of_upperOne_slope hP hMA hvars hGA hC
    hs h5 hirr hNo hd
    (middle_upperOne_slope_ne_residue H hP hMA hvars hGA hC hs h5 hirr hNo hAll hd hD2)

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
