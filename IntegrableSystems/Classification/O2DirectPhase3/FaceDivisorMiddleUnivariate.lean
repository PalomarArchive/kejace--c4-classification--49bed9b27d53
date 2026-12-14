/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleEndpoint
public import IntegrableSystems.Classification.O2DirectPhase3.RationalGraphSupport

/-!
# Univariate private map on the original middle endpoint

The derivative D4 of the original cube contracts to the second private
input. Its vanishing removes that input from both members of any reduced
separately affine pair representing the actual root.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem middle_pair_derivation_aeval (δ : Derivation K L L) (g : Fin 3 → L)
    (Q : MvPolynomial (Fin 3) K) :
    δ (aeval g Q) = ∑ k : Fin 3, aeval g (pderiv k Q) * δ (g k) := by
  have he := derivation_eval₂_consts (fun _ : Unit ↦ δ) () g
    (map (constK (fun _ : Unit ↦ δ)) Q)
  simpa only [pderiv_map, eval₂_map, subtype_comp_constK, ← aeval_def] using he

namespace Context
variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- The same reduced pair omits its second private input when the original h divides D4. -/
theorem middle_private_pair_support_of_dvd_D4 [Infinite K] [CharZero L]
    (hMA : PolyMA P) (hC : C.h = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (ha : C.aL P 2 ≠ 0)
    (hD4 : h ∣ splitDet P 4)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hab : IsRelPrime a b)
    (ha' : ∀ i, a.degreeOf i ≤ 1) (hb' : ∀ i, b.degreeOf i ≤ 1)
    (he : C.root P 2 = aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b) :
    a.vars ⊆ {0} ∧ b.vars ⊆ {0} := by
  have hhs : C.h.vars ⊆ {0, 1, 4, 7} := by rw [hC]; exact middleFace_vars hs
  have hf : (6 : Fin 11) ∉ C.h.vars :=
    fun hm ↦ (by decide : (6 : Fin 11) ∉ ({0, 1, 4, 7} : Finset _)) (hhs hm)
  have ht : AlgebraicIndependent K C.middleLowerTwoPair :=
    AlgebraicIndependent.restrictScalars (algebraMap K C.middlePairCoefficientField).injective
      (C.middleLowerTwoPair_algebraicIndependent hhs)
  have hr : C.D 6 (C.root P 2) = 0 := (C.middle_D_root_eq_zero_iff hMA hC hs (Or.inr rfl)
    (j := 4) hf ha).mpr hD4
  let f := RationalGraphThree.graph a b
  have hz := (RationalGraphThree.aeval_vec3_div_eq_zero_iff_graph_dvd
    C.middleLowerTwoPair ht hb hab f).mpr (dvd_refl _)
  change aeval ![C.ψ (X 3), C.ψ (X 6),
    aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b] f = 0 at hz
  rw [← he] at hz
  have hd := congrArg (C.D 6) hz
  rw [middle_pair_derivation_aeval, map_zero] at hd
  have hdf : aeval ![C.ψ (X 3), C.ψ (X 6), C.root P 2] (pderiv 1 f) = 0 := by
    simpa [Fin.sum_univ_three, C.D_X hf, hr] using hd
  have hdvd : f ∣ pderiv 1 f := by
    apply (RationalGraphThree.aeval_vec3_div_eq_zero_iff_graph_dvd
      C.middleLowerTwoPair ht hb hab (pderiv 1 f)).mp
    change aeval ![C.ψ (X 3), C.ψ (X 6),
      aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b] (pderiv 1 f) = 0
    rwa [← he]
  have hpd : pderiv 1 f = 0 := by
    by_contra hne
    exact (not_dvd_pderiv_self hne) hdvd
  have h0 : (1 : Fin 3) ∉ f.vars := by
    have hspl := eq_pderiv_mul_X_add_of_deg_le_one
      (RationalGraphThree.degreeOf_graph_le_one ha' hb' 1)
    change f = pderiv 1 f * X 1 + evalVarZero 1 f at hspl
    rw [hpd, zero_mul, zero_add] at hspl
    rw [hspl]
    exact notMem_vars_evalVarZero 1 f
  have hcoeff := RationalGraphThree.notMem_coefficients_of_notMem_graph (i := 1) h0
  constructor
  · intro i hi
    fin_cases i
    · decide
    · exact (hcoeff.1 hi).elim
  · intro i hi
    fin_cases i
    · decide
    · exact (hcoeff.2 hi).elim


end Context

/-- Under non-E2 the same actual reduced private pair is univariate in its first input. -/
theorem middle_private_pair_support_residue [IsAlgClosed K] [CharZero K]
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
      aeval (ofPrime H).middleLowerTwoPair b) : a.vars ⊆ {0} ∧ b.vars ⊆ {0} := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  have haL := C.middle_lower_slopes_ne_of_factor hMA hvars hC hs h5 hirr hNo
    (by decide) hd
  exact C.middle_private_pair_support_of_dvd_D4 hMA hC hs (haL 2)
    (middle_dvd_D4_of_not_escape P h hP hMA hvars hGA hs h5 hirr hNo hAll hd hD2 hnot15 hNE)
    hb hcop ha' hb' hr

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
