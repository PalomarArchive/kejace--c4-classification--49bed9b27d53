/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleGraphTransfer
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorGraphActivity

/-!
# First-input activity of the middle private graph

Original h not dividing D2 makes the raw3 derivative of lower2 nonzero.
Its root and raw6 are therefore independent, so the transferred graph
must use its first input. The proof is in the original middle placement.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux
open DerivationAdjoin

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace Context
variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- The second private input and actual root are independent on the non-D2 middle branch. -/
theorem middle_lowerTwo_second_root_independent [Infinite K] [CharZero L]
    (hMA : PolyMA P) (hC : C.h = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (ha : C.aL P 2 ≠ 0)
    (hD2 : ¬ h ∣ splitDet P 2) :
    AlgebraicIndependent K ![C.ψ (X 6), C.root P 2] := by
  have hhs : C.h.vars ⊆ {0, 1, 4, 7} := by rw [hC]; exact middleFace_vars hs
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 4, 7} : Finset _) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hhs hm)
  have hr : C.D 3 (C.root P 2) ≠ 0 := by
    intro hz
    exact hD2 ((C.middle_D_root_eq_zero_iff hMA hC hs (Or.inr rfl)
      (j := 2) (hf 3 (by decide)) ha).mp hz)
  let δ : Fin 2 → Derivation K L L := ![C.D 6, C.D 3]
  apply algebraicIndependent_of_tri δ _ [1, 0] (by decide)
    (fun i ↦ by fin_cases i <;> decide)
  simp only [triOK_cons, triOK_nil, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨hr, ?_, ?_, ?_, trivial⟩
  · rintro j rfl
    exact (C.D_X (hf 3 (by decide)) 6).trans (ite_eq_right (by decide))
  · simp [δ, C.D_X (hf 6 (by decide))]
  · intro j hj
    cases hj

/-- The same actual reduced pair has an active first graph coordinate. -/
theorem middle_lowerTwo_graph_first_active [Infinite K] [CharZero L]
    (hMA : PolyMA P) (hC : C.h = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (ha : C.aL P 2 ≠ 0)
    (hD2 : ¬ h ∣ splitDet P 2)
    {a b : MvPolynomial (Fin 2) K} (hb : b ≠ 0) (hab : IsRelPrime a b)
    (he : C.root P 2 = aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b) :
    (0 : Fin 3) ∈ (RationalGraphThree.graph a b).vars := by
  have hhs : C.h.vars ⊆ {0, 1, 4, 7} := by rw [hC]; exact middleFace_vars hs
  have ht : AlgebraicIndependent K C.middleLowerTwoPair :=
    AlgebraicIndependent.restrictScalars (algebraMap K C.middlePairCoefficientField).injective
      (C.middleLowerTwoPair_algebraicIndependent hhs)
  have hz := (RationalGraphThree.aeval_vec3_div_eq_zero_iff_graph_dvd
    C.middleLowerTwoPair ht hb hab (RationalGraphThree.graph a b)).mpr (dvd_refl _)
  change aeval ![C.ψ (X 3), C.ψ (X 6),
    aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b]
    (RationalGraphThree.graph a b) = 0 at hz
  rw [← he] at hz
  exact first_mem_vars_of_relation
    (C.middle_lowerTwo_second_root_independent hMA hC hs ha hD2)
    (RationalGraphThree.irreducible_graph hb hab).ne_zero hz

end Context

/-- Every original non-D2 middle factor produces an irreducible affine graph on015,
active in its first input and output, with no supplied regularity premise. -/
theorem middle_exists_graph_factor_active_residue [IsAlgClosed K] [CharZero K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : H = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2) :
    ∃ η : MvPolynomial (Fin 3) K, Irreducible η ∧
      (∀ i, η.degreeOf i ≤ 1) ∧ (0 : Fin 3) ∈ η.vars ∧ η.degreeOf 2 = 1 ∧
      rename ![0, 1, 5] η ∣ splitDet P 6 := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  have hA := middle_upperOne_slope_ne_residue H hP hMA hvars hGA hC
    hs h5 hirr hNo hAll hd hD2
  obtain ⟨a, b, hb, hcop, _, _, _, hr, hi, hdeg, h2, hdg⟩ :=
    middle_graph_factor_of_upperOne_slope_residue H hP hMA hvars hGA hC hs h5 hirr hNo hd hA
  have ha := C.middle_lower_slopes_ne_of_factor hMA hvars hC hs h5 hirr hNo (by decide) hd
  exact ⟨RationalGraphThree.graph a b, hi, hdeg,
    C.middle_lowerTwo_graph_first_active hMA hC hs (ha 2) hD2 hb hcop hr, h2, hdg⟩

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
