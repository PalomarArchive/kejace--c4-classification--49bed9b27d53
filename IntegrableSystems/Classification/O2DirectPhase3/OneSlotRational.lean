/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2Direct.RationalSupport
public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotPolynomial

/-!
# Rational coefficient identities for the affine one-slot family

This module develops the first-order input of the reviewed dossier §10.8.
All rational identities are derived from actual generic cube equations.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotRational

open Function Finset MvPolynomial O2Direct RationalSupport OneSlotNormalized

noncomputable section

variable {K : Type*} [Field K]

/-- The base-coordinate embedding for a generic three-cube. -/
def baseEmb (c : Fin 8) : Fin 4 ↪ Fin 11 :=
  ⟨baseOnCube c, by fin_cases c <;> decide⟩

/-- A rational base function evaluated at one of the eight cube bases. -/
def atCube (c : Fin 8) : RatF (Fin 4) K →ₐ[K] RatF (Fin 11) K := ratRename (baseEmb c)

/-- The solved coefficient `-G/A` in the four base variables. -/
def ratio (A G : MvPolynomial (Fin 4) K) : RatF (Fin 4) K := -toRat G / toRat A

/-- Evaluation of the rational coefficient uses the same explicit polynomial renamings. -/
theorem atCube_ratio (c : Fin 8) (A G : MvPolynomial (Fin 4) K) :
    atCube c (ratio A G) = -toRat (rename (baseOnCube c) G) /
      toRat (rename (baseOnCube c) A) := by
  simp only [atCube, ratio, map_div₀, map_neg, ratRename_toRat]
  rfl

/-- Cube evaluation is injective on rational base functions. -/
theorem atCube_injective (c : Fin 8) : Function.Injective (atCube (K := K) c) :=
  ratRename_injective (baseEmb c)

/-- Partial derivatives commute with evaluation at an included base coordinate. -/
theorem pderivFrac_atCube (c : Fin 8) (i : Fin 4) (r : RatF (Fin 4) K) :
    pderivFrac (baseOnCube c i) (atCube c r) = atCube c (pderivFrac i r) :=
  pderivFrac_ratRename (baseEmb c) i r

/-- An initial coordinate absent from a cube base does not occur in an evaluated base function. -/
theorem pderivFrac_atCube_omitted (c : Fin 8) {j : Fin 11}
    (hj : ∀ i, baseOnCube c i ≠ j) (r : RatF (Fin 4) K) :
    pderivFrac j (atCube c r) = 0 := by
  apply pderivFrac_ratRename_omitted (baseEmb c)
  rintro ⟨i, hi⟩
  exact hj i hi

/-- The affine base-coefficient equation on each actual generic cube. -/
theorem cube_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (c : Fin 8) :
    toRat (rename (baseOnCube c) A) * cubeRestrict P c 7 + toRat (rename (baseOnCube c) B) +
      toRat (rename (baseOnCube c) G4) * cubeRestrict P c 4 +
      toRat (rename (baseOnCube c) G5) * cubeRestrict P c 5 +
      toRat (rename (baseOnCube c) G6) * cubeRestrict P c 6 = 0 := by
  have h := aeval_cubeRestrict_eq_zero hMA hGA c
  conv_lhs at h => arg 2; rw [hform]
  simpa only [OneSlotPolynomial.rule, map_add, map_mul, aeval_base, aeval_X] using h

/-- Solving the generic cube equation gives its rational affine coefficient formula. -/
theorem cube_solve [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0) (c : Fin 8) :
    cubeRestrict P c 7 = atCube c (ratio A B) + atCube c (ratio A G4) * cubeRestrict P c 4 +
      atCube c (ratio A G5) * cubeRestrict P c 5 + atCube c (ratio A G6) * cubeRestrict P c 6 := by
  have h := cube_eq hMA hGA hform c
  have hn : toRat (rename (baseOnCube c) A) ≠ 0 := by
    apply toRat_ne_zero_iff.mpr
    intro h0
    exact hA (rename_injective _ (show Function.Injective (baseOnCube c) by fin_cases c <;> decide)
      (by simpa using h0))
  simp only [atCube_ratio]
  field_simp
  linear_combination h

/-- Lower three-cubes as indices among all eight cubes. -/
def lowerCube (l : Fin 4) : Fin 8 := ⟨l.val, by omega⟩

/-- Solved output coordinate of a lower cube. -/
def lowerCoord (l : Fin 4) : Fin 16 := ⟨11 + l.val, by omega⟩

/-- The three initial face coordinates entering a lower cube. -/
def lowerInputs : Fin 4 → Fin 3 → Fin 11 :=
  ![![5, 6, 8], ![5, 7, 9], ![6, 7, 10], ![8, 9, 10]]

private theorem cubeRestrict_lower_output (P : MvPolynomial (Fin 8) K) (l : Fin 4) :
    cubeRestrict P (lowerCube l) 7 = solCoord P (lowerCoord l) := by
  fin_cases l <;> rfl

private theorem cubeRestrict_lower_input (P : MvPolynomial (Fin 8) K) (l : Fin 4) (k : Fin 3) :
    cubeRestrict P (lowerCube l) ⟨4 + k.val, by omega⟩ = toRat (X (lowerInputs l k)) := by
  fin_cases l <;> fin_cases k <;> rfl

/-- The lower solve written entirely in the initial coordinates. -/
theorem lower_solve [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0) (l : Fin 4) :
    solCoord P (lowerCoord l) = atCube (lowerCube l) (ratio A B) +
      atCube (lowerCube l) (ratio A G4) * toRat (X (lowerInputs l 0)) +
      atCube (lowerCube l) (ratio A G5) * toRat (X (lowerInputs l 1)) +
      atCube (lowerCube l) (ratio A G6) * toRat (X (lowerInputs l 2)) := by
  have h := cube_solve hMA hGA hform hA (lowerCube l)
  have h4 := cubeRestrict_lower_input P l 0
  have h5 := cubeRestrict_lower_input P l 1
  have h6 := cubeRestrict_lower_input P l 2
  norm_num at h4 h5 h6
  rw [cubeRestrict_lower_output, h4, h5, h6] at h
  exact h

/-- All lower base coefficients omit every initial face coordinate. -/
theorem pderivFrac_atCube_lower (l : Fin 4) {j : Fin 11} (hj : 5 ≤ j)
    (r : RatF (Fin 4) K) : pderivFrac j (atCube (lowerCube l) r) = 0 := by
  apply pderivFrac_atCube_omitted
  intro i
  have hi : baseOnCube (lowerCube l) i < 5 := by fin_cases l <;> fin_cases i <;> decide
  exact ne_of_lt (hi.trans_le hj)

/-- Differentiating a lower solve in a face coordinate reads off its rational coefficient. -/
theorem lower_derivative [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0)
    (l : Fin 4) {j : Fin 11} (hj : 5 ≤ j) :
    pderivFrac j (solCoord P (lowerCoord l)) =
      atCube (lowerCube l) (ratio A G4) * (if lowerInputs l 0 = j then 1 else 0) +
      atCube (lowerCube l) (ratio A G5) * (if lowerInputs l 1 = j then 1 else 0) +
      atCube (lowerCube l) (ratio A G6) * (if lowerInputs l 2 = j then 1 else 0) := by
  rw [lower_solve hMA hGA hform hA l]
  simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_X, pderivFrac_atCube_lower l hj,
    zero_mul, zero_add]


/-- Upper three-cubes as indices among all eight cubes. -/
def upperCube (i : Fin 4) : Fin 8 := ⟨4 + i.val, by omega⟩

private theorem cubeRestrict_upper_output (P : MvPolynomial (Fin 8) K) (i : Fin 4) :
    cubeRestrict P (upperCube i) 7 = solCoord P 15 := by
  fin_cases i <;> rfl

private theorem cubeRestrict_upper_input (P : MvPolynomial (Fin 8) K) (i : Fin 4) (k : Fin 3) :
    cubeRestrict P (upperCube i) ⟨4 + k.val, by omega⟩ =
      solCoord P (lowerCoord (upperLow i k)) := by
  fin_cases i <;> fin_cases k <;> rfl

/-- The upper solve written using its three lower outputs. -/
theorem upper_solve [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0) (i : Fin 4) :
    solCoord P 15 = atCube (upperCube i) (ratio A B) +
      atCube (upperCube i) (ratio A G4) * solCoord P (lowerCoord (upperLow i 0)) +
      atCube (upperCube i) (ratio A G5) * solCoord P (lowerCoord (upperLow i 1)) +
      atCube (upperCube i) (ratio A G6) * solCoord P (lowerCoord (upperLow i 2)) := by
  have h := cube_solve hMA hGA hform hA (upperCube i)
  have h4 := cubeRestrict_upper_input P i 0
  have h5 := cubeRestrict_upper_input P i 1
  have h6 := cubeRestrict_upper_input P i 2
  norm_num at h4 h5 h6
  rw [cubeRestrict_upper_output, h4, h5, h6] at h
  exact h

/-- Differentiating an upper solve in a coordinate absent from its base differentiates only
its three lower solved entries. -/
theorem upper_derivative [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0)
    (i : Fin 4) {j : Fin 11} (hj : ∀ s, baseOnCube (upperCube i) s ≠ j) :
    pderivFrac j (solCoord P 15) =
      atCube (upperCube i) (ratio A G4) * pderivFrac j (solCoord P (lowerCoord (upperLow i 0))) +
      atCube (upperCube i) (ratio A G5) * pderivFrac j (solCoord P (lowerCoord (upperLow i 1))) +
      atCube (upperCube i) (ratio A G6) * pderivFrac j (solCoord P (lowerCoord (upperLow i 2))) := by
  rw [upper_solve hMA hGA hform hA i]
  simp only [pderivFrac_add, pderivFrac_mul, pderivFrac_atCube_omitted (upperCube i) hj,
    zero_mul, zero_add]

/-- The full first-order top derivative in an upper cube, expressed only in base coefficients. -/
theorem top_derivative [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0)
    (i : Fin 4) {j : Fin 11} (hj : 5 ≤ j)
    (hbase : ∀ s, baseOnCube (upperCube i) s ≠ j) :
    pderivFrac j (solCoord P 15) =
      atCube (upperCube i) (ratio A G4) *
        (atCube (lowerCube (upperLow i 0)) (ratio A G4) * (if lowerInputs (upperLow i 0) 0 = j then 1 else 0) +
         atCube (lowerCube (upperLow i 0)) (ratio A G5) * (if lowerInputs (upperLow i 0) 1 = j then 1 else 0) +
         atCube (lowerCube (upperLow i 0)) (ratio A G6) * (if lowerInputs (upperLow i 0) 2 = j then 1 else 0)) +
      atCube (upperCube i) (ratio A G5) *
        (atCube (lowerCube (upperLow i 1)) (ratio A G4) * (if lowerInputs (upperLow i 1) 0 = j then 1 else 0) +
         atCube (lowerCube (upperLow i 1)) (ratio A G5) * (if lowerInputs (upperLow i 1) 1 = j then 1 else 0) +
         atCube (lowerCube (upperLow i 1)) (ratio A G6) * (if lowerInputs (upperLow i 1) 2 = j then 1 else 0)) +
      atCube (upperCube i) (ratio A G6) *
        (atCube (lowerCube (upperLow i 2)) (ratio A G4) * (if lowerInputs (upperLow i 2) 0 = j then 1 else 0) +
         atCube (lowerCube (upperLow i 2)) (ratio A G5) * (if lowerInputs (upperLow i 2) 1 = j then 1 else 0) +
         atCube (lowerCube (upperLow i 2)) (ratio A G6) * (if lowerInputs (upperLow i 2) 2 = j then 1 else 0)) := by
  rw [upper_derivative hMA hGA hform hA i hbase]
  rw [lower_derivative hMA hGA hform hA _ hj, lower_derivative hMA hGA hform hA _ hj,
    lower_derivative hMA hGA hform hA _ hj]


/-- The first-order path comparison involving coefficients four and six. -/
theorem two_path_four_six [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0) :
    atCube 4 (ratio A G4) * atCube 0 (ratio A G6) =
      atCube 7 (ratio A G6) * atCube 3 (ratio A G4) := by
  have h1 := top_derivative hMA hGA hform hA 0 (j := 8) (by decide) (by decide)
  have h2 := top_derivative hMA hGA hform hA 3 (j := 8) (by decide) (by decide)
  norm_num [upperCube, lowerCube, upperLow, lowerInputs] at h1 h2
  exact h1.symm.trans h2

/-- The first-order path comparison involving coefficients five and six. -/
theorem two_path_five_six [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0) :
    atCube 4 (ratio A G5) * atCube 1 (ratio A G6) =
      atCube 6 (ratio A G6) * atCube 3 (ratio A G5) := by
  have h1 := top_derivative hMA hGA hform hA 0 (j := 9) (by decide) (by decide)
  have h2 := top_derivative hMA hGA hform hA 2 (j := 9) (by decide) (by decide)
  norm_num [upperCube, lowerCube, upperLow, lowerInputs] at h1 h2
  exact h1.symm.trans h2

/-- Two independent paths for the first face-coordinate derivative. -/
theorem top_derivative_five [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0) :
    pderivFrac 5 (solCoord P 15) = atCube 6 (ratio A G4) * atCube 0 (ratio A G4) := by
  have h := top_derivative hMA hGA hform hA 2 (j := 5) (by decide) (by decide)
  simpa [upperCube, lowerCube, upperLow, lowerInputs] using h

/-- The complementary face-coordinate derivative, used in the mixed second-order step. -/
theorem top_derivative_ten [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0) :
    pderivFrac 10 (solCoord P 15) = atCube 4 (ratio A G6) * atCube 2 (ratio A G6) := by
  have h := top_derivative hMA hGA hform hA 0 (j := 10) (by decide) (by decide)
  simpa [upperCube, lowerCube, upperLow, lowerInputs] using h

/-- A nonzero numerator and denominator give a nonzero solved coefficient. -/
theorem ratio_ne_zero {A G : MvPolynomial (Fin 4) K} (hA : A ≠ 0) (hG : G ≠ 0) :
    ratio A G ≠ 0 := div_ne_zero (neg_ne_zero.mpr (toRat_ne_zero_iff.mpr hG))
      (toRat_ne_zero_iff.mpr hA)

/-- Full support and multi-affinity make every recovered coefficient nonzero. -/
theorem baseCoefficient_ne_zero_of_fullSupport {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) {F : MvPolynomial (Fin 4) K} {j : Fin 8}
    (hd : pderiv j P = rename baseSlots F) : F ≠ 0 := by
  intro hF
  have hp : pderiv j P = 0 := by rw [hd, hF, map_zero]
  have heq : P = evalVarZero j P := by
    simpa [hp] using eq_pderiv_mul_X_add_of_deg_le_one (hMA j)
  have hnot := notMem_vars_evalVarZero (K := K) j P
  rw [← heq, hvars] at hnot
  exact hnot (mem_univ j)


/-- Nonzero rational base functions stay nonzero on every cube base. -/
theorem atCube_ne_zero (c : Fin 8) {r : RatF (Fin 4) K} (hr : r ≠ 0) : atCube c r ≠ 0 := by
  intro h
  exact hr (atCube_injective c (by simpa using h))

/-- The four-six path identity removes slots one and two from the fourth coefficient. -/
theorem derivative_four_of_two_path {r4 r6 : RatF (Fin 4) K} (hr6 : r6 ≠ 0)
    (h : atCube 4 r4 * atCube 0 r6 = atCube 7 r6 * atCube 3 r4)
    {i : Fin 4} (hi : i = 1 ∨ i = 2) : pderivFrac i r4 = 0 := by
  have h0 := pderivFrac_atCube_omitted 0 (j := baseOnCube 4 i)
    (by rcases hi with rfl | rfl <;> decide) r6
  have h7 := pderivFrac_atCube_omitted 7 (j := baseOnCube 4 i)
    (by rcases hi with rfl | rfl <;> decide) r6
  have h3 := pderivFrac_atCube_omitted 3 (j := baseOnCube 4 i)
    (by rcases hi with rfl | rfl <;> decide) r4
  have hd := congrArg (pderivFrac (baseOnCube 4 i)) h
  rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_atCube, h0, h7, h3] at hd
  simp only [zero_mul, mul_zero, add_zero] at hd
  have hz := (mul_eq_zero.mp hd).resolve_right (atCube_ne_zero 0 hr6)
  exact atCube_injective 4 (by simpa using hz)

/-- The four-six path identity removes slots two and three from the sixth coefficient. -/
theorem derivative_six_of_two_path {r4 r6 : RatF (Fin 4) K} (hr4 : r4 ≠ 0)
    (h : atCube 4 r4 * atCube 0 r6 = atCube 7 r6 * atCube 3 r4)
    {i : Fin 4} (hi : i = 2 ∨ i = 3) : pderivFrac i r6 = 0 := by
  have h4 := pderivFrac_atCube_omitted 4 (j := baseOnCube 7 i)
    (by rcases hi with rfl | rfl <;> decide) r4
  have h0 := pderivFrac_atCube_omitted 0 (j := baseOnCube 7 i)
    (by rcases hi with rfl | rfl <;> decide) r6
  have h3 := pderivFrac_atCube_omitted 3 (j := baseOnCube 7 i)
    (by rcases hi with rfl | rfl <;> decide) r4
  have hd := congrArg (pderivFrac (baseOnCube 7 i)) h
  rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_atCube, h4, h0, h3] at hd
  simp only [zero_mul, mul_zero, add_zero] at hd
  have hz := (mul_eq_zero.mp hd.symm).resolve_right (atCube_ne_zero 3 hr4)
  exact atCube_injective 7 (by simpa using hz)

/-- The five-six path identity removes slots one and three from the fifth coefficient. -/
theorem derivative_five_of_two_path {r5 r6 : RatF (Fin 4) K} (hr6 : r6 ≠ 0)
    (h : atCube 4 r5 * atCube 1 r6 = atCube 6 r6 * atCube 3 r5)
    {i : Fin 4} (hi : i = 1 ∨ i = 3) : pderivFrac i r5 = 0 := by
  have h1 := pderivFrac_atCube_omitted 1 (j := baseOnCube 4 i)
    (by rcases hi with rfl | rfl <;> decide) r6
  have h6 := pderivFrac_atCube_omitted 6 (j := baseOnCube 4 i)
    (by rcases hi with rfl | rfl <;> decide) r6
  have h3 := pderivFrac_atCube_omitted 3 (j := baseOnCube 4 i)
    (by rcases hi with rfl | rfl <;> decide) r5
  have hd := congrArg (pderivFrac (baseOnCube 4 i)) h
  rw [pderivFrac_mul, pderivFrac_mul, pderivFrac_atCube, h1, h6, h3] at hd
  simp only [zero_mul, mul_zero, add_zero] at hd
  have hz := (mul_eq_zero.mp hd).resolve_right (atCube_ne_zero 1 hr6)
  exact atCube_injective 4 (by simpa using hz)

/-- Actual generic agreement forces the three solved lower coefficients to have the
expected two-variable derivative supports. -/
theorem coefficient_derivative_support [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K} (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) :
    (∀ i : Fin 4, i ≠ 0 → i ≠ 3 → pderivFrac i (ratio A G4) = 0) ∧
    (∀ i : Fin 4, i ≠ 0 → i ≠ 2 → pderivFrac i (ratio A G5) = 0) ∧
    (∀ i : Fin 4, i ≠ 0 → i ≠ 1 → pderivFrac i (ratio A G6) = 0) := by
  have hd := OneSlotPolynomial.pderiv_rule A B G4 G5 G6
  rw [← hform] at hd
  have hA := baseCoefficient_ne_zero_of_fullSupport hMA hvars hd.1
  have hr4 := ratio_ne_zero hA (baseCoefficient_ne_zero_of_fullSupport hMA hvars hd.2.1)
  have hr6 := ratio_ne_zero hA (baseCoefficient_ne_zero_of_fullSupport hMA hvars hd.2.2.2)
  have h46 := two_path_four_six hMA hGA hform hA
  have h56 := two_path_five_six hMA hGA hform hA
  refine ⟨?_, ?_, ?_⟩
  · intro i hi0 hi3
    exact derivative_four_of_two_path hr6 h46 (by omega)
  · intro i hi0 hi2
    exact derivative_five_of_two_path hr6 h56 (by omega)
  · intro i hi0 hi1
    exact derivative_six_of_two_path hr4 h46 (by omega)


/-- The first and fourth base variables as a two-coordinate embedding. -/
def pair03 : Fin 2 ↪ Fin 4 := ⟨![0, 3], by decide⟩

/-- The first and third base variables as a two-coordinate embedding. -/
def pair02 : Fin 2 ↪ Fin 4 := ⟨![0, 2], by decide⟩

/-- The first and second base variables as a two-coordinate embedding. -/
def pair01 : Fin 2 ↪ Fin 4 := ⟨![0, 1], by decide⟩

/-- In characteristic zero the derivative support statements give actual rational
functions of the indicated two variables. -/
theorem coefficient_two_variable_forms [Infinite K] [CharZero K]
    {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) :
    ∃ r4 r5 r6 : RatF (Fin 2) K,
      ratio A G4 = ratRename pair03 r4 ∧ ratio A G5 = ratRename pair02 r5 ∧
      ratio A G6 = ratRename pair01 r6 := by
  obtain ⟨h4, h5, h6⟩ := coefficient_derivative_support hMA hvars hGA hform
  obtain ⟨r4, hr4⟩ := exists_ratRename_of_derivatives_eq_zero pair03 (r := ratio A G4) (by
    intro j hj
    exact h4 j (fun h ↦ hj ⟨0, h.symm⟩) (fun h ↦ hj ⟨1, h.symm⟩))
  obtain ⟨r5, hr5⟩ := exists_ratRename_of_derivatives_eq_zero pair02 (r := ratio A G5) (by
    intro j hj
    exact h5 j (fun h ↦ hj ⟨0, h.symm⟩) (fun h ↦ hj ⟨1, h.symm⟩))
  obtain ⟨r6, hr6⟩ := exists_ratRename_of_derivatives_eq_zero pair01 (r := ratio A G6) (by
    intro j hj
    exact h6 j (fun h ↦ hj ⟨0, h.symm⟩) (fun h ↦ hj ⟨1, h.symm⟩))
  exact ⟨r4, r5, r6, hr4.symm, hr5.symm, hr6.symm⟩

/-- Equality of the two mixed top derivatives gives the second-order coefficient identity
used after multiplicative separation in dossier §10.8. -/
theorem mixed_coefficient_identity [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = OneSlotPolynomial.rule A B G4 G5 G6) (hA : A ≠ 0) :
    atCube 6 (pderivFrac 3 (ratio A G4)) * atCube 0 (ratio A G4) =
      atCube 4 (pderivFrac 1 (ratio A G6)) * atCube 2 (ratio A G6) := by
  have h5 := congrArg (pderivFrac 10) (top_derivative_five hMA hGA hform hA)
  have h10 := congrArg (pderivFrac 5) (top_derivative_ten hMA hGA hform hA)
  rw [pderivFrac_comm 10 5] at h5
  have h6 : pderivFrac 10 (atCube 6 (ratio A G4)) = atCube 6 (pderivFrac 3 (ratio A G4)) :=
    pderivFrac_atCube 6 3 _
  have h4 : pderivFrac 5 (atCube 4 (ratio A G6)) = atCube 4 (pderivFrac 1 (ratio A G6)) :=
    pderivFrac_atCube 4 1 _
  have h0 := pderivFrac_atCube_omitted 0 (j := 10) (by decide) (ratio A G4)
  have h2 := pderivFrac_atCube_omitted 2 (j := 5) (by decide) (ratio A G6)
  simp only [pderivFrac_mul, h6, h4, h0, h2, mul_zero, add_zero] at h5 h10
  exact h5.symm.trans h10

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotRational
