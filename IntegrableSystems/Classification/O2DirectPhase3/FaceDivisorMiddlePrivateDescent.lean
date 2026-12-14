/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddlePairField
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleEdge15
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorAlgebraicRelation
public import IntegrableSystems.Classification.O2DirectPhase3.FieldSpecializationQuotient

/-!
# Actual base-field private-root descent on the middle face

The original D6 relation on upper2 yields a nonzero base polynomial
relation for raw3,raw6 and lower2. Specialization over the actual temporary
coefficient field then gives a quotient over K with a surviving denominator.
Algebraic closure of K is explicit; no rational parametrization of h is used.
Reducedness, degree bounds and transfer to the other lower copy remain separate.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem middle_tri_sublist {ι : Type*} (δ : ι → Derivation K L L) (g : ι → L)
    {l m : List ι} (h : l.Sublist m) (ht : TriOK δ g m) : TriOK δ g l := by
  induction h with
  | slnil => trivial
  | cons a h ih => exact ih ht.2.2
  | cons_cons a h ih => exact ⟨ht.1, fun j hj ↦ ht.2.1 j (h.subset hj), ih ht.2.2⟩

namespace Context
variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- A nonzero original-field relation on the two private inputs and actual lower2 root. -/
theorem middle_lowerTwo_exists_relation [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (ha : C.aL P 2 ≠ 0)
    (hd : h ∣ splitDet P 6) (hz : aeval (C.upN P 2) (splitDet P 6) = 0) :
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧
      aeval ![C.ψ (X 3), C.ψ (X 6), C.root P 2] q = 0 := by
  have hhs : C.h.vars ⊆ {0, 1, 4, 7} := by rw [hC]; exact middleFace_vars hs
  have h7 : (7 : Fin 11) ∈ C.h.vars := by rw [hC]; exact middleFace_active h5
  have hf : ∀ w : Fin 11, w ∉ ({0, 1, 4, 7} : Finset (Fin 11)) → w ∉ C.h.vars :=
    fun _ hw hm ↦ hw (hhs hm)
  let δ : Fin 8 → Derivation K L L := fun k ↦ C.D (middleUpperThreeRows k)
  let t : Fin 3 → Fin 8 := ![0, 1, 5]
  have htri : TriOK δ (C.upN P 2) [4, 2, 3] :=
    middle_tri_sublist δ _ (by decide :
      ([4, 2, 3] : List (Fin 8)).Sublist [6, 4, 2, 3, 1, 0])
      (C.middleUpperThree_tri hP hMA hvars hhs h7)
  have hkill : ∀ i ∈ ([4, 2, 3] : List (Fin 8)), ∀ j,
      δ i (C.upN P 2 (t j)) = 0 := by
    intro i hi j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    all_goals fin_cases j <;>
      dsimp [δ, t, middleUpperThreeRows, upN, upEnt, upperRaw, upperLow, entN]
    all_goals first
      | exact C.middle_D_ten_root_two hMA hC hs ha hd
      | exact C.D_root_out_any hMA (hf 5 (by decide)) (by decide)
      | exact C.D_root_out_any hMA (hf 8 (by decide)) (by decide)
      | exact (C.D_X (hf 5 (by decide)) _).trans (ite_eq_right (by decide))
      | exact (C.D_X (hf 8 (by decide)) _).trans (ite_eq_right (by decide))
      | exact (C.D_X (hf 10 (by decide)) _).trans (ite_eq_right (by decide))
  have hvarsD : ∀ k ∈ (splitDet P 6).vars, (∃ j, t j = k) ∨ k ∈ [4, 2, 3] := by
    intro k hk
    have hk6 : k ≠ 6 := fun he ↦ notMem_vars_splitDet_self hMA 6 (he ▸ hk)
    have hk7 : k ≠ 7 := fun he ↦ notMem_vars_splitDet_seven hMA 6 (he ▸ hk)
    fin_cases k <;> simp_all [t, Fin.exists_fin_succ]
  obtain ⟨q, hq, he⟩ := exists_relation_of_slice δ (C.upN P 2) t (by decide)
    [4, 2, 3] (by decide) htri hkill
    (splitDet_ne_zero_of_irrFull hP hMA hvars (by decide)) hvarsD hz
  have htuple : C.upN P 2 ∘ t = ![C.ψ (X 3), C.ψ (X 6), C.root P 2] := by
    funext j
    fin_cases j <;> rfl
  exact ⟨q, hq, by rwa [htuple] at he⟩

/-- Base-field descent from the literal relation, with the quotient denominator protected. -/
theorem middle_lowerTwo_base_quotient_of_relation [IsAlgClosed K] [CharZero L]
    (hMA : PolyMA P) (hs : C.h.vars ⊆ {0, 1, 4, 7})
    (q : MvPolynomial (Fin 3) K) (hq : q ≠ 0)
    (hz : aeval ![C.ψ (X 3), C.ψ (X 6), C.root P 2] q = 0) :
    ∃ a b : MvPolynomial (Fin 2) K, b ≠ 0 ∧ aeval C.middleLowerTwoPair b ≠ 0 ∧
      C.root P 2 = aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b := by
  let e : Fin 3 → Option (Fin 2) := ![some 0, some 1, none]
  have he : Injective e := by decide
  have hq' : rename e q ≠ 0 := by
    intro hzero
    exact hq (rename_injective e he (by simpa only [map_zero] using hzero))
  have htuple : (fun i : Option (Fin 2) ↦ i.elim (C.root P 2) C.middleLowerTwoPair) ∘ e =
      ![C.ψ (X 3), C.ψ (X 6), C.root P 2] := by
    funext j
    fin_cases j <;> rfl
  have hz' : aeval (fun i : Option (Fin 2) ↦ i.elim (C.root P 2) C.middleLowerTwoPair)
      (rename e q) = 0 := by
    rw [aeval_rename, htuple]
    exact hz
  exact FieldSpecialization.exists_base_quotient_of_relation C.middleLowerTwoPair
    (C.middleLowerTwoPair_algebraicIndependent hs) (C.root P 2)
    (C.middle_root_two_mem_adjoin_pair hMA) (rename e q) hq' hz'

/-- All field and relation inputs follow from the actual regular middle chart. -/
theorem middle_lowerTwo_base_quotient_of_upperOne_slope [IsAlgClosed K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : C.h = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 6)
    (hA : aeval (C.upN P 0) (pderiv 7 P) ≠ 0) :
    ∃ a b : MvPolynomial (Fin 2) K, b ≠ 0 ∧ aeval C.middleLowerTwoPair b ≠ 0 ∧
      C.root P 2 = aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b := by
  have ha := C.middle_lower_slopes_ne_of_factor hMA hvars hC hs h5 hirr hNo (by decide) hd
  have hz := C.middle_splitDet6_upperThree_zero_of_upperOne_slope hP hMA hvars hGA hC
    hs h5 hirr hNo hd hA
  obtain ⟨q, hq, hrel⟩ := C.middle_lowerTwo_exists_relation hP hMA hvars hC hs h5 (ha 2) hd hz
  exact C.middle_lowerTwo_base_quotient_of_relation hMA (by rw [hC]; exact middleFace_vars hs)
    q hq hrel

end Context

/-- The original non-D2 middle factor gives a base quotient with no supplied chart guard. -/
theorem middle_lowerTwo_base_quotient_residue [IsAlgClosed K] [CharZero K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : H = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    (hd : h ∣ splitDet P 6) (hD2 : ¬ h ∣ splitDet P 2) :
    ∃ a b : MvPolynomial (Fin 2) K, b ≠ 0 ∧
      aeval (ofPrime H).middleLowerTwoPair b ≠ 0 ∧
      (ofPrime H).root P 2 = aeval (ofPrime H).middleLowerTwoPair a /
        aeval (ofPrime H).middleLowerTwoPair b := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  exact (ofPrime H).middle_lowerTwo_base_quotient_of_upperOne_slope hP hMA hvars hGA hC
    hs h5 hirr hNo hd
    (middle_upperOne_slope_ne_residue H hP hMA hvars hGA hC hs h5 hirr hNo hAll hd hD2)

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
