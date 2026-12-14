/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FaceDivisorSlopes

/-!
# The actual finite face-divisor chart

The first two lower slopes survive because the face factor does not divide the
top slope. The other two lower cubes omit an active coordinate of the divisor.
Combined with `FaceDivisorSlopes`, this makes every lower solve and the two
upper solves used by the nonconstant-face argument finite at the generic point.
The conclusion uses no GenericAgree or constant-root hypothesis.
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

/-- Both lower cubes carry the same `{0,1,2,4}` face factor. -/
theorem firstFace_rename_eq {h : MvPolynomial (Fin 8) K} (hs : h.vars ⊆ {0, 1, 2, 4}) :
    rename (faceMap 0) h = rename (faceMap 1) h := by
  refine hom_congr_vars (f₁ := (rename (faceMap 0)).toRingHom)
    (f₂ := (rename (faceMap 1)).toRingHom) (RingHom.ext fun c ↦ by simp) ?_ rfl
  intro i hi _
  have hm := hs hi
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> simp [faceMap]

/-- The first-face placement has support in the four initial face coordinates. -/
theorem firstFace_vars {h : MvPolynomial (Fin 8) K} (hs : h.vars ⊆ {0, 1, 2, 4}) :
    (rename (faceMap 0) h).vars ⊆ {0, 1, 2, 5} := by
  rw [vars_rename_inj (faceMap_injective 0)]
  intro w hw
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
  have hm := hs hi
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> decide

/-- Active slot 4 becomes the initial coordinate `x12` (index 5). -/
theorem firstFace_active {h : MvPolynomial (Fin 8) K} (h4 : (4 : Fin 8) ∈ h.vars) :
    (5 : Fin 11) ∈ (rename (faceMap 0) h).vars := by
  rw [vars_rename_inj (faceMap_injective 0)]
  exact mem_image.mpr ⟨4, h4, rfl⟩

/-- An irreducible cube face factor defines a prime divisor after placement. -/
theorem firstFace_prime {h : MvPolynomial (Fin 8) K} (hirr : Irreducible h) :
    Prime (rename (faceMap 0) h) :=
  FaceLemmaAux.prime_rename_of_injective (faceMap_injective 0)
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)

namespace Context

variable (C : Context K L) {P h : MvPolynomial (Fin 8) K}

/-- All four lower slopes survive on the face divisor. -/
theorem lower_slopes_ne [Infinite K] (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4})
    (h4 : (4 : Fin 8) ∈ h.vars) (hA : ¬h ∣ pderiv 7 P) :
    ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0 := by
  have h5 : (5 : Fin 11) ∈ C.h.vars := by rw [hC]; exact firstFace_active h4
  have hc1 : C.h = rename (faceMap 1) h := hC.trans (firstFace_rename_eq hs)
  intro ℓ
  fin_cases ℓ
  · rw [aL, lowerA_eq_rename hMA, Ne, C.psi_eq_zero, hC]
    exact fun hd ↦ hA (dvd_of_rename_dvd_rename (faceMap_injective 0) hd)
  · rw [aL, lowerA_eq_rename hMA, Ne, C.psi_eq_zero, hc1]
    exact fun hd ↦ hA (dvd_of_rename_dvd_rename (faceMap_injective 1) hd)
  · exact C.aL_ne hMA hvars h5 (by decide)
  · exact C.aL_ne hMA hvars h5 (by decide)

/-- The NoE3Factor hypothesis discharges the lower-slope condition for a
factor of any split determinant whose index is not 7. -/
theorem lower_slopes_ne_of_factor [Infinite K] (hMA : PolyMA P) (hvars : P.vars = univ)
    (hC : C.h = rename (faceMap 0) h) (hs : h.vars ⊆ {0, 1, 2, 4})
    (h4 : (4 : Fin 8) ∈ h.vars) (hirr : Irreducible h) (hNo : NoE3Factor P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j) :
    ∀ ℓ : Fin 4, C.aL P ℓ ≠ 0 :=
  C.lower_slopes_ne hMA hvars hC hs h4 (hNo j hj h hirr hd)

/-- The whole chart used by the face-descent proof is finite: all four lower
slopes and the two specified upper slopes are nonzero. -/
theorem finite_face_chart [Infinite K] [CharZero L] (hP : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hC : C.h = rename (faceMap 0) h)
    (hs : h.vars ⊆ {0, 1, 2, 4}) (h4 : (4 : Fin 8) ∈ h.vars)
    (hirr : Irreducible h) (hNo : NoE3Factor P) (hAll : NoE3All P)
    {j : Fin 8} (hj : j ≠ 7) (hd : h ∣ splitDet P j) :
    (∀ ℓ : Fin 4, C.aL P ℓ ≠ 0) ∧
      ∀ i : Fin 4, i = 2 ∨ i = 3 → aeval (C.upN P i) (pderiv 7 P) ≠ 0 := by
  refine ⟨C.lower_slopes_ne_of_factor hMA hvars hC hs h4 hirr hNo hj hd, ?_⟩
  intro i hi
  apply C.upper_slope_ne_of_noE3All hP hMA hvars _ _ hAll hi
  · rw [hC]; exact firstFace_vars hs
  · rw [hC]; exact firstFace_active h4

end Context
end

end IntegrableSystems.CubeType.O2DirectPhase3.FaceDivisor
