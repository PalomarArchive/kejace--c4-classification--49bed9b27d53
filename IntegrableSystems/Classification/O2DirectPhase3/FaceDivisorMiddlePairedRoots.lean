/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleAnnihilator

/-!
# The same reduced private root on both literal middle lower cubes

The annihilator belongs to the original cube polynomial ring. Its two
middle-face placements therefore give the same reduced quotient on
lower1 and lower2, with both evaluated denominators proved nonzero.
This also retains multiaffinity and degree5=1 for the original face factor.
No upper graph transfer or final face-type classification is asserted.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace Context
variable (C : Context K L)

/-- Literal private inputs of lower cube1 on the middle face. -/
def middleLowerOnePair : Fin 2 → L := ![C.ψ (X 2), C.ψ (X 5)]

/-- The private embedding in original cube slots evaluates on lower1 at raw2,5. -/
theorem psi_rename_faceMap_one_middlePrivatePairEmbed (g : MvPolynomial (Fin 2) K) :
    C.ψ (rename (faceMap 1) (rename middlePrivatePairEmbed g)) =
      aeval C.middleLowerOnePair g := by
  change ((C.ψ.comp (rename (faceMap 1))).comp (rename middlePrivatePairEmbed)) g =
    aeval C.middleLowerOnePair g
  congr 1
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i <;> simp [middlePrivatePairEmbed, middleLowerOnePair, faceMap]

/-- The original annihilator gives the same quotient in the other lower copy. -/
theorem middle_lowerOne_root_eq_of_annihilator [Infinite K]
    {P h : MvPolynomial (Fin 8) K} {a b : MvPolynomial (Fin 2) K}
    (hMA : PolyMA P) (hC : C.h = rename (faceMap 1) h)
    (hd : h ∣ middleFaceAnnihilator P a b)
    (ha : C.aL P 1 ≠ 0) (hb : aeval C.middleLowerOnePair b ≠ 0) :
    C.root P 1 = aeval C.middleLowerOnePair a / aeval C.middleLowerOnePair b := by
  have hz : C.ψ (rename (faceMap 1) (middleFaceAnnihilator P a b)) = 0 := by
    rw [C.psi_eq_zero, hC]
    exact map_dvd _ hd
  simp only [middleFaceAnnihilator, map_add, map_mul] at hz
  rw [C.psi_rename_faceMap_one_middlePrivatePairEmbed,
    C.psi_rename_faceMap_one_middlePrivatePairEmbed,
    ← lowerB_eq_rename hMA, ← lowerA_eq_rename hMA] at hz
  change aeval C.middleLowerOnePair b * C.bL P 1 +
    aeval C.middleLowerOnePair a * C.aL P 1 = 0 at hz
  rw [Context.root, div_eq_div_iff ha hb]
  linear_combination -hz

end Context

/-- The private lower1 pair is independent at the generic middle face. -/
theorem middle_lowerOnePair_algebraicIndependent [CharZero K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    (h7 : (7 : Fin 11) ∈ H.vars) :
    AlgebraicIndependent K (ofPrime H).middleLowerOnePair := by
  have he := coordinates_away_algebraicIndependent H 7 h7
    (![2, 5] : Fin 2 → Fin 11) (by decide) (by decide)
  convert he using 1
  funext i
  fin_cases i <;> rfl

/-- Actual regular middle faces have one reduced affine pair on both lower copies,
with their original factor and denominator guards preserved. -/
theorem middle_paired_roots_of_upperOne_slope_residue [IsAlgClosed K] [CharZero K]
    (H : MvPolynomial (Fin 11) K) [(Ideal.span {H}).IsPrime]
    {P h : MvPolynomial (Fin 8) K}
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) (hC : H = rename (faceMap 1) h)
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hd : h ∣ splitDet P 6)
    (hA : aeval ((ofPrime H).upN P 0) (pderiv 7 P) ≠ 0) :
    let C := ofPrime H
    PolyMA h ∧ h.degreeOf 5 = 1 ∧ ∃ a b : MvPolynomial (Fin 2) K,
      b ≠ 0 ∧ IsRelPrime a b ∧ (∀ i, a.degreeOf i ≤ 1) ∧ (∀ i, b.degreeOf i ≤ 1) ∧
      (aeval C.middleLowerOnePair b ≠ 0 ∧
        C.root P 1 = aeval C.middleLowerOnePair a / aeval C.middleLowerOnePair b) ∧
      (aeval C.middleLowerTwoPair b ≠ 0 ∧
        C.root P 2 = aeval C.middleLowerTwoPair a / aeval C.middleLowerTwoPair b) ∧
      h ∣ middleFaceAnnihilator P a b := by
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  intro C
  obtain ⟨a, b, hb, hb2, hcop, hadeg, hbdeg, hr2⟩ :=
    C.middle_lowerTwo_reduced_of_upperOne_slope hP hMA hvars hGA hC hs h5 hirr hNo hd hA
  have haL := C.middle_lower_slopes_ne_of_factor hMA hvars hC hs h5 hirr hNo (by decide) hd
  have hdiv := C.dvd_middleFaceAnnihilator_of_root_eq hMA hC hs (haL 2) hb2 hr2
  have hn := middleFaceAnnihilator_ne_zero (a := a) hP hMA hvars hb
  have hMAh := middle_polyMA_of_dvd_annihilator hMA hs hdiv hn
  have h7 : (7 : Fin 11) ∈ H.vars := by rw [hC]; exact middleFace_active h5
  have hb1 : aeval C.middleLowerOnePair b ≠ 0 := by
    intro hz
    exact hb ((middle_lowerOnePair_algebraicIndependent H h7)
      (by simpa only [map_zero] using hz))
  exact ⟨hMAh, middle_degreeOf_five_eq_one_of_polyMA hMAh h5, a, b, hb, hcop, hadeg,
    hbdeg, ⟨hb1, C.middle_lowerOne_root_eq_of_annihilator hMA hC hdiv (haL 1) hb1⟩,
    ⟨hb2, hr2⟩, hdiv⟩

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
