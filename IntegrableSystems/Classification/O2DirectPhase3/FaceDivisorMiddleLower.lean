/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorLower

/-!
# The literal middle-face divisor and its four finite lower solves

The face supported on cube slots `{0,1,3,5}` occupies raw slots
`{0,1,4,7}` in both lower cubes 1 and 2. Active cube slot 5 is raw slot 7.
This is the lower-chart part of other-face-placements draft 1, Lemma 1.
Every map is the original ordered cube map; no symmetry of GenericAgree is used.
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

/-- The middle face has the same literal placement in lower cubes 1 and 2. -/
theorem middleFace_rename_eq {h : MvPolynomial (Fin 8) K}
    (hs : h.vars ⊆ {0, 1, 3, 5}) :
    rename (faceMap 1) h = rename (faceMap 2) h := by
  refine hom_congr_vars (f₁ := (rename (faceMap 1)).toRingHom)
    (f₂ := (rename (faceMap 2)).toRingHom) (RingHom.ext fun c ↦ by simp) ?_ rfl
  intro i hi _
  have hm := hs hi
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> simp [faceMap]

/-- The middle divisor uses only `x,x1,x4,x14`. -/
theorem middleFace_vars {h : MvPolynomial (Fin 8) K}
    (hs : h.vars ⊆ {0, 1, 3, 5}) :
    (rename (faceMap 1) h).vars ⊆ {0, 1, 4, 7} := by
  rw [vars_rename_inj (faceMap_injective 1)]
  intro w hw
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
  have hm := hs hi
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> decide

/-- Active cube slot 5 is the raw coordinate `x14`, index 7. -/
theorem middleFace_active {h : MvPolynomial (Fin 8) K} (h5 : (5 : Fin 8) ∈ h.vars) :
    (7 : Fin 11) ∈ (rename (faceMap 1) h).vars := by
  rw [vars_rename_inj (faceMap_injective 1)]
  exact mem_image.mpr ⟨5, h5, rfl⟩

/-- The literal middle-face placement preserves primality. -/
theorem middleFace_prime {h : MvPolynomial (Fin 8) K} (hirr : Irreducible h) :
    Prime (rename (faceMap 1) h) :=
  FaceLemmaAux.prime_rename_of_injective (faceMap_injective 1)
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)

namespace Context

variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- Exact original divisibility is retained in either lower copy of the middle face. -/
theorem middle_psi_rename_eq_zero_iff
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    {ell : Fin 4} (hell : ell = 1 ∨ ell = 2) (G : MvPolynomial (Fin 8) K) :
    C.ψ (rename (faceMap ell) G) = 0 ↔ h ∣ G := by
  have hc : C.h = rename (faceMap ell) h := by
    rcases hell with rfl | rfl
    · exact hC
    · exact hC.trans (middleFace_rename_eq hs)
  rw [C.psi_eq_zero, hc]
  exact ⟨dvd_of_rename_dvd_rename (faceMap_injective ell), fun hd ↦ map_dvd _ hd⟩

/-- All four lower pivots survive on an active middle face. -/
theorem middle_lower_slopes_ne [Infinite K] (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hA : ¬h ∣ pderiv 7 P) :
    ∀ ell : Fin 4, C.aL P ell ≠ 0 := by
  have h7 : (7 : Fin 11) ∈ C.h.vars := by rw [hC]; exact middleFace_active h5
  intro ell
  fin_cases ell
  · exact C.aL_ne hMA hvars h7 (by decide)
  · rw [aL, lowerA_eq_rename hMA]
    exact fun hz ↦ hA ((C.middle_psi_rename_eq_zero_iff hC hs (Or.inl rfl) _).mp hz)
  · rw [aL, lowerA_eq_rename hMA]
    exact fun hz ↦ hA ((C.middle_psi_rename_eq_zero_iff hC hs (Or.inr rfl) _).mp hz)
  · exact C.aL_ne hMA hvars h7 (by decide)

/-- NoE3Factor discharges the lower-pivot guard for a middle determinant factor. -/
theorem middle_lower_slopes_ne_of_factor [Infinite K]
    (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (h5 : (5 : Fin 8) ∈ h.vars) (hirr : Irreducible h) (hNo : NoE3Factor P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j) :
    ∀ ell : Fin 4, C.aL P ell ≠ 0 :=
  C.middle_lower_slopes_ne hMA hvars hC hs h5 (hNo j hj h hirr hd)

/-- The private derivative on either copy vanishes exactly when the original
split determinant has the original face factor. -/
theorem middle_D_root_eq_zero_iff [Infinite K] (hMA : PolyMA P)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    {ell : Fin 4} (hell : ell = 1 ∨ ell = 2) {j : Fin 8}
    (hw : faceMap ell j ∉ C.h.vars) (ha : C.aL P ell ≠ 0) :
    C.D (faceMap ell j) (C.root P ell) = 0 ↔ h ∣ splitDet P j := by
  rw [C.D_root hw ha, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 ha), neg_eq_zero,
    lowerW_eq_rename_splitDet hMA ell j]
  exact C.middle_psi_rename_eq_zero_iff hC hs hell _

/-- D6 divisibility kills the actual raw-x24 derivative of lower cube 1. -/
theorem middle_D_nine_root_one [Infinite K] (hMA : PolyMA P)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (ha : C.aL P 1 ≠ 0) (hd : h ∣ splitDet P 6) : C.D 9 (C.root P 1) = 0 := by
  have hw : (9 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun hm ↦ (by decide : (9 : Fin 11) ∉ ({0, 1, 4, 7} : Finset _))
      (middleFace_vars hs hm)
  exact (C.middle_D_root_eq_zero_iff hMA hC hs (Or.inl rfl) (j := 6) hw ha).mpr hd

/-- D6 divisibility kills the actual raw-x34 derivative of lower cube 2. -/
theorem middle_D_ten_root_two [Infinite K] (hMA : PolyMA P)
    (hC : C.h = rename (faceMap 1) h) (hs : h.vars ⊆ {0, 1, 3, 5})
    (ha : C.aL P 2 ≠ 0) (hd : h ∣ splitDet P 6) : C.D 10 (C.root P 2) = 0 := by
  have hw : (10 : Fin 11) ∉ C.h.vars := by
    rw [hC]
    exact fun hm ↦ (by decide : (10 : Fin 11) ∉ ({0, 1, 4, 7} : Finset _))
      (middleFace_vars hs hm)
  exact (C.middle_D_root_eq_zero_iff hMA hC hs (Or.inr rfl) (j := 6) hw ha).mpr hd

end Context
end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
