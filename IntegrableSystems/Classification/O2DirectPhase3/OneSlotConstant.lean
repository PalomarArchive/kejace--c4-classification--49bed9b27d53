/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotNormalized

/-!
# The constant-coefficient one-slot escape

This module develops dossier §10.8, case `e = 0`, for the explicit family
`A(X₀..X₃) (X₇ - c₄ X₄ - c₅ X₅ - c₆ X₆) + B(X₀..X₃)`.
Its reduction from the general affine case remains separate.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotConstant

open Function Finset MvPolynomial O2Direct OneSlotNormalized

noncomputable section

variable {K : Type*} [Field K]

/-- The constant lower-coefficient branch, before excluding its E2 escape. -/
def rule (A B : MvPolynomial (Fin 4) K) (c4 c5 c6 : K) : MvPolynomial (Fin 8) K :=
  rename baseSlots A * (X 7 - C c4 * X 4 - C c5 * X 5 - C c6 * X 6) + rename baseSlots B

private theorem baseOnCube_injective (c : Fin 8) : Function.Injective (baseOnCube c) := by
  fin_cases c <;> decide

private theorem toRat_C_eq (c : K) :
    toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c :=
  (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (RatF (Fin 11) K) c).symm

/-- Full support forces the coefficient of the top variable to be nonzero. -/
theorem slope_ne_zero_of_fullSupport {P : MvPolynomial (Fin 8) K}
    (hvars : P.vars = univ) {A B : MvPolynomial (Fin 4) K} {c4 c5 c6 : K}
    (hform : P = rule A B c4 c5 c6) : A ≠ 0 := by
  intro hA
  have h7 : (7 : Fin 8) ∈ P.vars := hvars.symm ▸ mem_univ 7
  rw [hform, hA, rule, map_zero, zero_mul, zero_add] at h7
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename baseSlots B h7)
  exact (show ∀ s, baseSlots s ≠ 7 by decide) s hs

private theorem slope_on_cube_ne_zero {A : MvPolynomial (Fin 4) K} (hA : A ≠ 0) (c : Fin 8) :
    toRat (rename (baseOnCube c) A) ≠ 0 := by
  apply toRat_ne_zero_iff.mpr
  intro h
  exact hA (rename_injective _ (baseOnCube_injective c) (by simpa using h))

/-- The constant term of the solved rule on the base of a three-cube. -/
def phiAt (A B : MvPolynomial (Fin 4) K) (c : Fin 8) : RatF (Fin 11) K :=
  -toRat (rename (baseOnCube c) B) / toRat (rename (baseOnCube c) A)

/-- The generic cube equation in the constant-coefficient family. -/
theorem cube_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B : MvPolynomial (Fin 4) K} {c4 c5 c6 : K}
    (hform : P = rule A B c4 c5 c6) (c : Fin 8) :
    toRat (rename (baseOnCube c) A) *
      (cubeRestrict P c 7 - toRat (C c4) * cubeRestrict P c 4 -
        toRat (C c5) * cubeRestrict P c 5 - toRat (C c6) * cubeRestrict P c 6) +
      toRat (rename (baseOnCube c) B) = 0 := by
  have h := aeval_cubeRestrict_eq_zero hMA hGA c
  conv_lhs at h => arg 2; rw [hform]
  simpa only [rule, map_add, map_mul, map_sub, aeval_base, aeval_X, aeval_C, toRat_C_eq] using h

/-- Solving the actual generic cube equation gives its affine lower-entry formula. -/
theorem cube_solve [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B : MvPolynomial (Fin 4) K} {c4 c5 c6 : K}
    (hform : P = rule A B c4 c5 c6) (hA : A ≠ 0) (c : Fin 8) :
    cubeRestrict P c 7 = phiAt A B c + toRat (C c4) * cubeRestrict P c 4 +
      toRat (C c5) * cubeRestrict P c 5 + toRat (C c6) * cubeRestrict P c 6 := by
  have h := cube_eq hMA hGA hform c
  have hn := slope_on_cube_ne_zero hA c
  unfold phiAt
  field_simp
  linear_combination h


/-- Comparing two upper cubes and eliminating their lower entries. -/
theorem top_comparison [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B : MvPolynomial (Fin 4) K} {c4 c5 c6 : K}
    (hform : P = rule A B c4 c5 c6) (hA : A ≠ 0) :
    phiAt A B 4 - phiAt A B 5 + toRat (C c6) * (phiAt A B 2 - phiAt A B 3) +
      toRat (C c4) * toRat (C c6) * (toRat (X 6) - toRat (X 8)) +
      toRat (C c5) * toRat (C c6) * (toRat (X 7) - toRat (X 9)) = 0 := by
  have h2 := cube_solve hMA hGA hform hA 2
  have h3 := cube_solve hMA hGA hform hA 3
  have h4 := cube_solve hMA hGA hform hA 4
  have h5 := cube_solve hMA hGA hform hA 5
  norm_num [cubeRestrict, cubeVertex, solCoord] at h2 h3 h4 h5
  linear_combination h5 - h4 - toRat (C c6) * h2 + toRat (C c6) * h3

private theorem pderiv_rename_omitted {σ : Type*} [DecidableEq σ] {j : σ} {f : Fin 4 → σ}
    (hf : ∀ s, f s ≠ j) (F : MvPolynomial (Fin 4) K) : pderiv j (rename f F) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename f F h)
  exact hf s hs

private theorem pderivFrac_phiAt_omitted (A B : MvPolynomial (Fin 4) K)
    {j : Fin 11} {c : Fin 8} (hc : ∀ s, baseOnCube c s ≠ j) :
    pderivFrac j (phiAt A B c) = 0 := by
  simp only [phiAt, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat,
    pderiv_rename_omitted hc, toRat_zero, neg_zero, zero_mul, mul_zero, sub_zero, zero_div]

/-- A derivative of the upper comparison isolates one base-variable derivative. -/
theorem derivative_phiAt_four [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B : MvPolynomial (Fin 4) K} {c4 c5 c6 : K}
    (hform : P = rule A B c4 c5 c6) (hA : A ≠ 0) :
    pderivFrac 6 (phiAt A B 4) = -toRat (C (c4 * c6)) := by
  have h := congrArg (pderivFrac 6) (top_comparison hMA hGA hform hA)
  have h2 := pderivFrac_phiAt_omitted A B (c := 2) (j := 6) (by decide)
  have h3 := pderivFrac_phiAt_omitted A B (c := 3) (j := 6) (by decide)
  have h5 := pderivFrac_phiAt_omitted A B (c := 5) (j := 6) (by decide)
  simp only [pderivFrac_add, pderivFrac_sub, pderivFrac_mul, pderivFrac_toRat,
    pderiv_C, toRat_zero, pderivFrac_zero, h2, h3, h5] at h
  norm_num at h
  simp only [map_mul]
  linear_combination h


/-- Clearing a nonzero slope gives the polynomial Wronskian relation. -/
theorem wronskian_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B : MvPolynomial (Fin 4) K} {c4 c5 c6 : K}
    (hform : P = rule A B c4 c5 c6) (hA : A ≠ 0) :
    A * pderiv 2 B - B * pderiv 2 A = C (c4 * c6) * A ^ 2 := by
  have h := derivative_phiAt_four hMA hGA hform hA
  have hA' : pderiv 6 (rename (baseOnCube 4) A) = rename (baseOnCube 4) (pderiv 2 A) :=
    pderiv_rename (baseOnCube_injective 4) 2 A
  have hB' : pderiv 6 (rename (baseOnCube 4) B) = rename (baseOnCube 4) (pderiv 2 B) :=
    pderiv_rename (baseOnCube_injective 4) 2 B
  have hn := slope_on_cube_ne_zero hA 4
  simp only [phiAt, pderivFrac_div, pderivFrac_neg, pderivFrac_toRat, hA', hB'] at h
  field_simp at h
  simp only [map_mul] at h
  apply rename_injective _ (baseOnCube_injective 4)
  apply toRat_injective
  simp only [map_mul, map_sub, map_pow, rename_C]
  linear_combination -h

/-- In this family the second split determinant is the base Wronskian. -/
theorem splitDet_two {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {A B : MvPolynomial (Fin 4) K} {c4 c5 c6 : K}
    (hform : P = rule A B c4 c5 c6) :
    splitDet P 2 = rename baseSlots (A * pderiv 2 B - B * pderiv 2 A) := by
  have hA7 := pderiv_rename_omitted (j := (7 : Fin 8)) (f := baseSlots) (by decide) A
  have hB7 := pderiv_rename_omitted (j := (7 : Fin 8)) (f := baseSlots) (by decide) B
  have hA2 : pderiv 2 (rename baseSlots A) = rename baseSlots (pderiv 2 A) :=
    pderiv_rename (show Function.Injective baseSlots by decide) 2 A
  have hB2 : pderiv 2 (rename baseSlots B) = rename baseSlots (pderiv 2 B) :=
    pderiv_rename (show Function.Injective baseSlots by decide) 2 B
  rw [splitDet_eq_pderiv_mul hMA (by decide), hform]
  simp [rule, Derivation.leibniz, smul_eq_mul, hA7, hB7, hA2, hB2]
  ring

/-- The fourth split determinant is a constant times the squared slope. -/
theorem splitDet_four {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {A B : MvPolynomial (Fin 4) K} {c4 c5 c6 : K}
    (hform : P = rule A B c4 c5 c6) :
    splitDet P 4 = -C c4 * (rename baseSlots A) ^ 2 := by
  have hA7 := pderiv_rename_omitted (j := (7 : Fin 8)) (f := baseSlots) (by decide) A
  have hB7 := pderiv_rename_omitted (j := (7 : Fin 8)) (f := baseSlots) (by decide) B
  have hA4 := pderiv_rename_omitted (j := (4 : Fin 8)) (f := baseSlots) (by decide) A
  have hB4 := pderiv_rename_omitted (j := (4 : Fin 8)) (f := baseSlots) (by decide) B
  rw [splitDet_eq_pderiv_mul hMA (by decide), hform]
  simp [rule, Derivation.leibniz, smul_eq_mul, hA7, hB7, hA4, hB4]
  ring


/-- Actual generic agreement forces the split-determinant escape relation. -/
theorem splitDet_two_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B : MvPolynomial (Fin 4) K} {c4 c5 c6 : K}
    (hform : P = rule A B c4 c5 c6) (hA : A ≠ 0) :
    splitDet P 2 = C (-c6) * splitDet P 4 := by
  rw [splitDet_two hMA hform, wronskian_eq hMA hGA hform hA, splitDet_four hMA hform]
  simp only [map_mul, map_pow, rename_C, map_neg]
  ring

/-- The constant-coefficient branch always has an E2 escape. No irreducibility or
characteristic-zero assumption is needed for this explicit end case. -/
theorem escapeE2_of_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {A B : MvPolynomial (Fin 4) K} {c4 c5 c6 : K} (hform : P = rule A B c4 c5 c6) :
    EscapeE2 P :=
  escapeE2_of_splitDet_two_eq
    (splitDet_two_eq hMA hGA hform (slope_ne_zero_of_fullSupport hvars hform))

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotConstant
