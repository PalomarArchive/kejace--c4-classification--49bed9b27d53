/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotAdditiveForm

/-!
# Cleared cube equations for the additive normal form

The identities in dossier §10.7 follow from actual generic agreement. The
lower denominators remain explicit polynomials, so the identities can be
specialized at their roots without pretending that a fraction field admits
such a specialization.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditiveCube

open Function Finset MvPolynomial O2Direct OneSlotNormalized OneSlotAdditiveForm

noncomputable section

variable {K : Type*} [Field K]

/-- Lower cube labels. -/
def lowerCube : Fin 4 → Fin 8 := ![0, 1, 2, 3]

/-- Upper cube labels. -/
def upperCube : Fin 4 → Fin 8 := ![4, 5, 6, 7]

/-- The three initial double-index coordinates of a lower cube. -/
def lowerEdges : Fin 4 → Fin 3 → Fin 11 :=
  ![![5, 6, 8], ![5, 7, 9], ![6, 7, 10], ![8, 9, 10]]

/-- The three lower cubes whose solved entries enter an upper cube. -/
def upperLower : Fin 4 → Fin 3 → Fin 4 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]]

/-- A base polynomial on a cube, as a polynomial in the initial data. -/
def atBase (c : Fin 8) (F : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 11) K :=
  rename (baseOnCube c) F

/-- A lower slope or constant coefficient. -/
def lower (F : MvPolynomial (Fin 4) K) (A : Fin 3 → MvPolynomial (Fin 4) K)
    (c : Fin 4) : MvPolynomial (Fin 11) K :=
  atBase (lowerCube c) F + ∑ i, atBase (lowerCube c) (A i) * X (lowerEdges c i)

/-- Clearing three lower denominators in an affine upper expression. -/
def cleared {R : Type*} [CommRing R] (f : R) (g d b : Fin 3 → R) : R :=
  f * d 0 * d 1 * d 2 - g 0 * b 0 * d 1 * d 2 -
    g 1 * d 0 * b 1 * d 2 - g 2 * d 0 * d 1 * b 2

/-- A polynomial coefficient of a cleared upper equation. -/
def upper (F : MvPolynomial (Fin 4) K) (A : Fin 3 → MvPolynomial (Fin 4) K)
    (d b : Fin 4 → MvPolynomial (Fin 11) K) (c : Fin 4) : MvPolynomial (Fin 11) K :=
  cleared (atBase (upperCube c) F) (fun i ↦ atBase (upperCube c) (A i))
    (d ∘ upperLower c) (b ∘ upperLower c)

/-- Base renaming is injective on each cube. -/
theorem atBase_injective (c : Fin 8) : Function.Injective (atBase (K := K) c) :=
  rename_injective _ (by fin_cases c <;> decide)

/-- A nonzero base polynomial stays nonzero on every cube. -/
theorem atBase_ne_zero {F : MvPolynomial (Fin 4) K} (hF : F ≠ 0) (c : Fin 8) :
    atBase c F ≠ 0 := fun h ↦ hF (atBase_injective c (by simpa [atBase] using h))

/-- A base polynomial omits every coordinate outside its four base slots. -/
theorem pderiv_atBase_omitted (F : MvPolynomial (Fin 4) K) {c : Fin 8} {j : Fin 11}
    (hj : ∀ i, baseOnCube c i ≠ j) : pderiv j (atBase c F) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename (baseOnCube c) F h)
  exact hj i hi

/-- Differentiating a lower coefficient in an initial edge gives its base coefficient. -/
theorem pderiv_lower_edge (F : MvPolynomial (Fin 4) K)
    (A : Fin 3 → MvPolynomial (Fin 4) K) (c : Fin 4) (i : Fin 3) :
    pderiv (lowerEdges c i) (lower F A c) = atBase (lowerCube c) (A i) := by
  have hb : ∀ s, baseOnCube (lowerCube c) s ≠ lowerEdges c i := by
    fin_cases c <;> fin_cases i <;> decide
  simp only [lower, map_add, map_sum, Derivation.leibniz, smul_eq_mul,
    pderiv_atBase_omitted _ hb, mul_zero, add_zero, zero_add]
  fin_cases c <;> fin_cases i <;> simp [lowerEdges, Fin.sum_univ_three, pderiv_X]

/-- A lower coefficient omits any coordinate outside its base and three initial edges. -/
theorem pderiv_lower_omitted (F : MvPolynomial (Fin 4) K)
    (A : Fin 3 → MvPolynomial (Fin 4) K) {c : Fin 4} {j : Fin 11}
    (hb : ∀ s, baseOnCube (lowerCube c) s ≠ j) (he : ∀ i, lowerEdges c i ≠ j) :
    pderiv j (lower F A c) = 0 := by
  simp [lower, Derivation.leibniz, smul_eq_mul, pderiv_atBase_omitted _ hb,
    pderiv_X_of_ne (he _)]

/-- Generic agreement gives the displayed equation on every cube. -/
theorem cube_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {F1 F0 : MvPolynomial (Fin 4) K}
    {A B : Fin 3 → MvPolynomial (Fin 4) K} (hform : P = OneSlotAdditiveForm.rule F1 F0 A B)
    (c : Fin 8) :
    toRat (atBase c F1) * cubeRestrict P c 7 + toRat (atBase c F0) +
      ∑ i, (toRat (atBase c (A i)) * cubeRestrict P c 7 + toRat (atBase c (B i))) *
        cubeRestrict P c (high i) = 0 := by
  have h := aeval_cubeRestrict_eq_zero hMA hGA c
  conv_lhs at h => arg 2; rw [hform]
  simpa only [OneSlotAdditiveForm.rule, coefficient, map_add, map_sum, map_mul,
    aeval_base, aeval_X, atBase] using h

/-- A lower cube equation with its polynomial slope and constant term. -/
theorem lower_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {F1 F0 : MvPolynomial (Fin 4) K}
    {A B : Fin 3 → MvPolynomial (Fin 4) K} (hform : P = OneSlotAdditiveForm.rule F1 F0 A B)
    (c : Fin 4) :
    toRat (lower F1 A c) * cubeRestrict P (lowerCube c) 7 + toRat (lower F0 B c) = 0 := by
  have h := cube_eq hMA hGA hform (lowerCube c)
  have he : ∀ i, cubeRestrict P (lowerCube c) (high i) = toRat (X (lowerEdges c i)) := by
    intro i; fin_cases c <;> fin_cases i <;> rfl
  simp only [he, Fin.sum_univ_three] at h
  simp only [lower, map_add, map_mul, Fin.sum_univ_three]
  linear_combination h

/-- Clearing uses only equations, so no denominator nonvanishing is needed. -/
theorem cleared_eq {R : Type*} [CommRing R] {f1 f0 t : R} {a b d n y : Fin 3 → R}
    (h : f1 * t + f0 + ∑ i, (a i * t + b i) * y i = 0)
    (hy : ∀ i, d i * y i + n i = 0) :
    cleared f1 a d n * t + cleared f0 b d n = 0 := by
  simp only [Fin.sum_univ_three] at h
  unfold cleared
  linear_combination d 0 * d 1 * d 2 * h -
    (a 0 * t + b 0) * d 1 * d 2 * hy 0 -
    (a 1 * t + b 1) * d 0 * d 2 * hy 1 -
    (a 2 * t + b 2) * d 0 * d 1 * hy 2

/-- Cleared upper equations hold for the actual common top value. -/
theorem upper_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {F1 F0 : MvPolynomial (Fin 4) K}
    {A B : Fin 3 → MvPolynomial (Fin 4) K} (hform : P = OneSlotAdditiveForm.rule F1 F0 A B)
    (c : Fin 4) :
    toRat (upper F1 A (lower F1 A) (lower F0 B) c) * cubeRestrict P (upperCube c) 7 +
      toRat (upper F0 B (lower F1 A) (lower F0 B) c) = 0 := by
  have he : ∀ i, cubeRestrict P (upperCube c) (high i) =
      cubeRestrict P (lowerCube (upperLower c i)) 7 := by
    intro i; fin_cases c <;> fin_cases i <;> rfl
  have h := cube_eq hMA hGA hform (upperCube c)
  simp only [he] at h
  have hc := cleared_eq h (fun i ↦ lower_eq hMA hGA hform (upperLower c i))
  simpa only [upper, cleared, Function.comp_apply, map_sub, map_mul] using hc

/-- Two affine equations with a common zero have parallel coefficient pairs. -/
theorem parallel_of_common_zero {R : Type*} [CommRing R] {a b c d t : R}
    (h : a * t + b = 0) (h' : c * t + d = 0) : a * d = c * b := by
  linear_combination a * h' - c * h

/-- The top entry has the same label in all four upper cubes. -/
theorem cubeRestrict_top (P : MvPolynomial (Fin 8) K) (c : Fin 4) :
    cubeRestrict P (upperCube c) 7 = solCoord P 15 := by
  fin_cases c <;> rfl

/-- Any two cleared upper coefficient pairs are parallel, as a polynomial identity. -/
theorem upper_cross [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {F1 F0 : MvPolynomial (Fin 4) K}
    {A B : Fin 3 → MvPolynomial (Fin 4) K} (hform : P = OneSlotAdditiveForm.rule F1 F0 A B)
    (c e : Fin 4) :
    upper F1 A (lower F1 A) (lower F0 B) c * upper F0 B (lower F1 A) (lower F0 B) e =
      upper F1 A (lower F1 A) (lower F0 B) e * upper F0 B (lower F1 A) (lower F0 B) c := by
  have h := upper_eq hMA hGA hform c
  have h' := upper_eq hMA hGA hform e
  rw [cubeRestrict_top] at h h'
  apply toRat_injective
  simp only [map_mul]
  exact parallel_of_common_zero h h'

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotAdditiveCube
