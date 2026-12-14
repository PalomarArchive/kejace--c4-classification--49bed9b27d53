/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorMiddleSlopes
public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorCross

/-!
# The actual finite middle-face chart

All four lower pivots and the middle two upper pivots survive. GenericAgree
then supplies the common finite upper value in the original coordinate chart.
No regularity of the first or fourth upper pencil is assumed or asserted.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor

open Function Finset MvPolynomial O2Direct O2DirectPhase2 FaceLemmaAux DiagTypeAux

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace Context
variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- The lower four and middle upper two affine solves are finite. -/
theorem middle_finite_face_chart [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hirr : Irreducible h) (hNo : NoE3Factor P)
    (hAll : NoE3All P) {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j) :
    (∀ ell : Fin 4, C.aL P ell ≠ 0) ∧
      ∀ i : Fin 4, i = 1 ∨ i = 2 → aeval (C.upN P i) (pderiv 7 P) ≠ 0 := by
  refine ⟨C.middle_lower_slopes_ne_of_factor hMA hvars hC hs h5 hirr hNo hj hd, ?_⟩
  intro i hi
  apply C.middle_upper_slope_ne_of_noE3All hP hMA hvars _ _ hAll hi
  · rw [hC]; exact middleFace_vars hs
  · rw [hC]; exact middleFace_active h5

/-- Both middle upper roots are the same finite value, satisfying all four pencils. -/
theorem middle_finite_common_upper_root [Infinite K] [CharZero L]
    (hP : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P))
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hirr : Irreducible h) (hNo : NoE3Factor P)
    (hAll : NoE3All P) {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j) :
    (∀ i : Fin 4, aeval (C.upN P i) (evalVarZero 7 P) +
      C.upRoot P 2 * aeval (C.upN P i) (pderiv 7 P) = 0) ∧
      C.upRoot P 1 = C.upRoot P 2 ∧
      (∀ i : Fin 4,
        ¬(aeval (C.upN P i) (evalVarZero 7 P) = 0 ∧
          aeval (C.upN P i) (pderiv 7 P) = 0) ↔
        aeval (C.upN P i) (pderiv 7 P) ≠ 0) := by
  obtain ⟨haL, hAu⟩ := C.middle_finite_face_chart hP hMA hvars hC hs h5 hirr hNo hAll hj hd
  have hA1 := hAu 1 (Or.inl rfl)
  have hA2 := hAu 2 (Or.inr rfl)
  refine ⟨fun i ↦ C.upper_common_root_of_slope hMA hGA haL hA2 i,
    C.upper_root_eq_of_slope hMA hGA haL hA1 hA2, ?_⟩
  intro i
  exact ⟨fun hv ↦ (C.upper_slope_ne_of_vec_ne hMA hGA haL hA2 hv).1,
    fun hn hv ↦ hn hv.2⟩

end Context

/-- The complete finite chart in the actual residue field, with its derivations constructed. -/
theorem middle_finite_chart_residue [CharZero K]
    (P h : MvPolynomial (Fin 8) K) (hP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    (hs : h.vars ⊆ {0, 1, 3, 5}) (h5 : (5 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j) :
    let H := rename (faceMap 1) h
    haveI : (Ideal.span {H}).IsPrime :=
      (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
    let C := ofPrime H
    (∀ ell : Fin 4, C.aL P ell ≠ 0) ∧
      (∀ i : Fin 4, i = 1 ∨ i = 2 → aeval (C.upN P i) (pderiv 7 P) ≠ 0) ∧
      (∀ i : Fin 4, aeval (C.upN P i) (evalVarZero 7 P) +
        C.upRoot P 2 * aeval (C.upN P i) (pderiv 7 P) = 0) ∧
      C.upRoot P 1 = C.upRoot P 2 := by
  intro H
  let : (Ideal.span {H}).IsPrime :=
    (Ideal.span_singleton_prime (middleFace_prime hirr).ne_zero).mpr (middleFace_prime hirr)
  let : CharZero (resF (Ideal.span {H})) := charZero_resF _
  let C := ofPrime H
  obtain ⟨haL, hAu⟩ := C.middle_finite_face_chart hP hMA hvars rfl hs h5 hirr hNo hAll hj hd
  obtain ⟨hT, he, _⟩ :=
    C.middle_finite_common_upper_root hP hMA hvars hGA rfl hs h5 hirr hNo hAll hj hd
  exact ⟨haL, hAu, hT, he⟩

end
end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
