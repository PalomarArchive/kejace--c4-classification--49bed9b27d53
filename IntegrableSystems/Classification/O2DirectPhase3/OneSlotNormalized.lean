/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBOneSlot

/-!
# The normalized one-slot endgame

This module develops the last polynomial comparison in dossier §10.8, case
`e ≠ 0`, after the rule has the form
`X₀ X₇ + F(X₀,X₁,X₂,X₃) - k₄ X₃ X₄ - k₅ X₂ X₅ - k₆ X₁ X₆`.
The preceding reduction to that form is a separate obligation. The ordinary
argument is reviewed in `o2-branchB-oneslot-20261129`, draft 0 and cross review.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotNormalized

open Function Finset MvPolynomial O2Direct FirstOrderStarCycle

noncomputable section

variable {K : Type*} [Field K]

/-- The four base variables as local cube slots. -/
def baseSlots : Fin 4 → Fin 8 := ![0, 1, 2, 3]

/-- Initial-coordinate maps of the four base variables on the eight three-cubes. -/
def baseOnCube : Fin 8 → Fin 4 → Fin 11 :=
  ![![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 3, 4], ![0, 2, 3, 4],
    ![1, 5, 6, 7], ![2, 5, 8, 9], ![3, 6, 8, 10], ![4, 7, 9, 10]]

/-- The polynomial family at the final normalization step of the one-slot proof. -/
def rule (F : MvPolynomial (Fin 4) K) (k4 k5 k6 : K) : MvPolynomial (Fin 8) K :=
  X 0 * X 7 + rename baseSlots F - C k4 * X 3 * X 4 -
    C k5 * X 2 * X 5 - C k6 * X 1 * X 6

/-- The base variables on every three-cube are unsolved initial coordinates. -/
theorem cubeRestrict_base (P : MvPolynomial (Fin 8) K) (c : Fin 8) (s : Fin 4) :
    cubeRestrict P c (baseSlots s) = toRat (X (baseOnCube c s)) := by
  fin_cases c <;> fin_cases s <;> rfl

/-- Evaluation of the base polynomial on a cube is its renamed polynomial in the initial data. -/
theorem aeval_base (P : MvPolynomial (Fin 8) K) (c : Fin 8)
    (F : MvPolynomial (Fin 4) K) :
    aeval (cubeRestrict P c) (rename baseSlots F) = toRat (rename (baseOnCube c) F) := by
  rw [aeval_rename, toRat_rename]
  congr 2
  funext s
  exact cubeRestrict_base P c s

/-- Numerators of the four lower solved values, with common denominator `X₀`. -/
def lowerNumer (F : MvPolynomial (Fin 4) K) (k4 k5 k6 : K) :
    Fin 4 → MvPolynomial (Fin 11) K :=
  ![C k4 * X 3 * X 5 + C k5 * X 2 * X 6 + C k6 * X 1 * X 8 - rename (baseOnCube 0) F,
    C k4 * X 4 * X 5 + C k5 * X 2 * X 7 + C k6 * X 1 * X 9 - rename (baseOnCube 1) F,
    C k4 * X 4 * X 6 + C k5 * X 3 * X 7 + C k6 * X 1 * X 10 - rename (baseOnCube 2) F,
    C k4 * X 4 * X 8 + C k5 * X 3 * X 9 + C k6 * X 2 * X 10 - rename (baseOnCube 3) F]

/-- The first two upper solves compared after clearing their known denominators. -/
def topCross (F : MvPolynomial (Fin 4) K) (k4 k5 k6 : K) : MvPolynomial (Fin 11) K :=
  X 2 * (C k4 * X 7 * lowerNumer F k4 k5 k6 0 +
      C k5 * X 6 * lowerNumer F k4 k5 k6 1 + C k6 * X 5 * lowerNumer F k4 k5 k6 2 -
      X 0 * rename (baseOnCube 4) F) -
    X 1 * (C k4 * X 9 * lowerNumer F k4 k5 k6 0 +
      C k5 * X 8 * lowerNumer F k4 k5 k6 1 + C k6 * X 5 * lowerNumer F k4 k5 k6 3 -
      X 0 * rename (baseOnCube 5) F)

private theorem toRat_C_eq (c : K) :
    toRat (C c : MvPolynomial (Fin 11) K) = algebraMap K (RatF (Fin 11) K) c :=
  (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (RatF (Fin 11) K) c).symm

/-- The generic solution satisfies the normalized polynomial equation on every cube. -/
theorem cube_eq [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {F : MvPolynomial (Fin 4) K} {k4 k5 k6 : K}
    (hform : P = rule F k4 k5 k6) (c : Fin 8) :
    cubeRestrict P c 0 * cubeRestrict P c 7 + toRat (rename (baseOnCube c) F) -
      toRat (C k4) * cubeRestrict P c 3 * cubeRestrict P c 4 -
      toRat (C k5) * cubeRestrict P c 2 * cubeRestrict P c 5 -
      toRat (C k6) * cubeRestrict P c 1 * cubeRestrict P c 6 = 0 := by
  have h := aeval_cubeRestrict_eq_zero hMA hGA c
  conv_lhs at h => arg 2; rw [hform]
  simpa only [rule, map_sub, map_add, map_mul, aeval_X, aeval_C, aeval_base, toRat_C_eq] using h

/-- Agreement gives the displayed polynomial comparison without any main-classification input. -/
theorem topCross_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {F : MvPolynomial (Fin 4) K} {k4 k5 k6 : K}
    (hform : P = rule F k4 k5 k6) : topCross F k4 k5 k6 = 0 := by
  apply toRat_injective
  rw [toRat_zero]
  have h0 := cube_eq hMA hGA hform 0
  have h1 := cube_eq hMA hGA hform 1
  have h2 := cube_eq hMA hGA hform 2
  have h3 := cube_eq hMA hGA hform 3
  have h4 := cube_eq hMA hGA hform 4
  have h5 := cube_eq hMA hGA hform 5
  norm_num [cubeRestrict, cubeVertex, solCoord] at h0 h1 h2 h3 h4 h5
  simp only [topCross, lowerNumer, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    toRat_sub, toRat_add, toRat_mul]
  linear_combination
    toRat (X 0) * (toRat (X 1) * h5 - toRat (X 2) * h4) -
    toRat (C k4) * (toRat (X 2) * toRat (X 7) - toRat (X 1) * toRat (X 9)) * h0 -
    toRat (C k5) * (toRat (X 2) * toRat (X 6) - toRat (X 1) * toRat (X 8)) * h1 -
    toRat (C k6) * toRat (X 2) * toRat (X 5) * h2 +
    toRat (C k6) * toRat (X 1) * toRat (X 5) * h3

private theorem baseOnCube_injective (c : Fin 8) : Function.Injective (baseOnCube c) := by
  fin_cases c <;> decide

private theorem pderiv_rename_omitted {j : Fin 11} {f : Fin 4 → Fin 11}
    (hf : ∀ s, f s ≠ j) (F : MvPolynomial (Fin 4) K) : pderiv j (rename f F) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename f F h)
  exact hf s hs

/-- The polynomial identity of dossier §10.8 after differentiating in `x₁₃`. -/
def endIdentity (F : MvPolynomial (Fin 4) K) (k4 k5 k6 : K) : MvPolynomial (Fin 11) K :=
  -X 0 * rename (baseOnCube 4) (pderiv 2 F) - C k5 * rename (baseOnCube 1) F +
    C (k5 * (k4 + k5)) * X 2 * X 7 + C (k4 * (k5 + k6)) * X 4 * X 5 +
    C (k5 * (k6 - k4)) * X 1 * X 9

/-- Differentiating the upper comparison leaves the endgame identity times `X₂`. -/
theorem pderiv_topCross (F : MvPolynomial (Fin 4) K) (k4 k5 k6 : K) :
    pderiv 6 (topCross F k4 k5 k6) = X 2 * endIdentity F k4 k5 k6 := by
  have h0 := pderiv_rename_omitted (j := 6) (f := baseOnCube 0) (by decide) F
  have h1 := pderiv_rename_omitted (j := 6) (f := baseOnCube 1) (by decide) F
  have h2 := pderiv_rename_omitted (j := 6) (f := baseOnCube 2) (by decide) F
  have h3 := pderiv_rename_omitted (j := 6) (f := baseOnCube 3) (by decide) F
  have h4 : pderiv 6 (rename (baseOnCube 4) F) = rename (baseOnCube 4) (pderiv 2 F) :=
    pderiv_rename (baseOnCube_injective 4) 2 F
  have h5 := pderiv_rename_omitted (j := 6) (f := baseOnCube 5) (by decide) F
  simp [topCross, lowerNumer, endIdentity, Derivation.leibniz, smul_eq_mul, h0, h1, h2, h3, h4, h5]
  ring

/-- The endgame identity follows from actual generic agreement. -/
theorem endIdentity_eq_zero [Infinite K] {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hGA : GenericAgree (evalP P)) {F : MvPolynomial (Fin 4) K} {k4 k5 k6 : K}
    (hform : P = rule F k4 k5 k6) : endIdentity F k4 k5 k6 = 0 := by
  have h := congrArg (pderiv 6) (topCross_eq_zero hMA hGA hform)
  rw [pderiv_topCross, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (X_ne_zero (2 : Fin 11))

private theorem pderiv_nine_endIdentity (F : MvPolynomial (Fin 4) K) (k4 k5 k6 : K) :
    pderiv 9 (endIdentity F k4 k5 k6) = C (k5 * (k6 - k4)) * X 1 := by
  have h4 := pderiv_rename_omitted (j := 9) (f := baseOnCube 4) (by decide) (pderiv 2 F)
  have h1 := pderiv_rename_omitted (j := 9) (f := baseOnCube 1) (by decide) F
  simp [endIdentity, Derivation.leibniz, smul_eq_mul, h4, h1]

private theorem pderiv_two_endIdentity (F : MvPolynomial (Fin 4) K) (k4 k5 k6 : K) :
    pderiv 2 (endIdentity F k4 k5 k6) =
      -C k5 * rename (baseOnCube 1) (pderiv 2 F) + C (k5 * (k4 + k5)) * X 7 := by
  have h4 := pderiv_rename_omitted (j := 2) (f := baseOnCube 4) (by decide) (pderiv 2 F)
  have h1 : pderiv 2 (rename (baseOnCube 1) F) = rename (baseOnCube 1) (pderiv 2 F) :=
    pderiv_rename (baseOnCube_injective 1) 2 F
  simp [endIdentity, Derivation.leibniz, smul_eq_mul, h4, h1]
  ring

/-- The endgame identity with nonzero middle coefficient forces the Miwa parameters
and the vanishing of the entire base polynomial. No degree bound on `F` is needed. -/
theorem classify_endIdentity {F : MvPolynomial (Fin 4) K} {k4 k5 k6 : K}
    (hk5 : k5 ≠ 0) (h : endIdentity F k4 k5 k6 = 0) :
    F = 0 ∧ k5 = -k4 ∧ k6 = k4 := by
  have h9 := congrArg (pderiv 9) h
  rw [pderiv_nine_endIdentity, map_zero] at h9
  have hc6 : k5 * (k6 - k4) = 0 :=
    C_eq_zero.mp ((mul_eq_zero.mp h9).resolve_right (X_ne_zero (1 : Fin 11)))
  have hk6 : k6 = k4 := sub_eq_zero.mp ((mul_eq_zero.mp hc6).resolve_left hk5)
  have h2 := congrArg (pderiv 2) h
  rw [pderiv_two_endIdentity, map_zero] at h2
  have h27 := congrArg (pderiv 7) h2
  have h17 := pderiv_rename_omitted (j := 7) (f := baseOnCube 1) (by decide) (pderiv 2 F)
  simp [Derivation.leibniz, smul_eq_mul, h17] at h27
  have hsumpoly : (C (k4 + k5) : MvPolynomial (Fin 11) K) = 0 :=
    by simpa only [map_add] using h27.resolve_left hk5
  have hsum : k4 + k5 = 0 := C_eq_zero.mp hsumpoly
  have hk5' : k5 = -k4 := by linear_combination hsum
  simp only [hsum, mul_zero, C_0, zero_mul, add_zero, neg_mul, neg_eq_zero] at h2
  have hd2 : pderiv 2 F = 0 := rename_injective _ (baseOnCube_injective 1)
    (by simpa using (mul_eq_zero.mp h2).resolve_left (C_ne_zero.mpr hk5))
  have hsum6 : k5 + k6 = 0 := by rw [hk6, add_comm, hsum]
  simp only [endIdentity, hd2, map_zero, mul_zero, zero_sub, hsum, hsum6,
    sub_eq_zero.mpr hk6, zero_mul, add_zero, neg_eq_zero] at h
  have hF : F = 0 := rename_injective _ (baseOnCube_injective 1)
    (by simpa using (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr hk5))
  exact ⟨hF, hk5', hk6⟩

/-- The normalized generically agreeing family is precisely on the Miwa parameter locus. -/
theorem parameters_of_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hGA : GenericAgree (evalP P)) {F : MvPolynomial (Fin 4) K}
    {k4 k5 k6 : K} (hform : P = rule F k4 k5 k6) (hk5 : k5 ≠ 0) :
    F = 0 ∧ k5 = -k4 ∧ k6 = k4 :=
  classify_endIdentity hk5 (endIdentity_eq_zero hMA hGA hform)

/-- Full support makes the middle coefficient nonzero in the normalized family. -/
theorem middle_ne_zero_of_fullSupport {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) {F : MvPolynomial (Fin 4) K}
    {k4 k5 k6 : K} (hform : P = rule F k4 k5 k6) : k5 ≠ 0 := by
  intro hk5
  have hF : pderiv 5 (rename baseSlots F) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename baseSlots F h)
    exact (show ∀ s, baseSlots s ≠ 5 by decide) s hs
  have hd : pderiv 5 P = 0 := by
    rw [hform]
    simp [rule, hk5, Derivation.leibniz, smul_eq_mul, hF]
  have heq : P = evalVarZero 5 P := by
    simpa [hd] using eq_pderiv_mul_X_add_of_deg_le_one (hMA 5)
  have hnot := notMem_vars_evalVarZero (K := K) 5 P
  rw [← heq, hvars] at hnot
  exact hnot (mem_univ 5)

/-- The normalized full-support agreeing rule has the Miwa polynomial form. -/
theorem eq_miwa_of_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {F : MvPolynomial (Fin 4) K} {k4 k5 k6 : K} (hform : P = rule F k4 k5 k6) :
    P = X 0 * X 7 - C k4 * (X 3 * X 4 - X 2 * X 5 + X 1 * X 6) := by
  obtain ⟨hF, hk5, hk6⟩ := parameters_of_genericAgree hMA hGA hform
    (middle_ne_zero_of_fullSupport hMA hvars hform)
  rw [hform, hF, hk5, hk6, rule, map_zero, add_zero, map_neg]
  ring

/-- Removing the base polynomial leaves a rule of total degree at most two. -/
theorem rule_zero_totalDegree_le_two (k4 k5 k6 : K) :
    (rule (0 : MvPolynomial (Fin 4) K) k4 k5 k6).totalDegree ≤ 2 := by
  have hXX (i j : Fin 8) : (X i * X j : MvPolynomial (Fin 8) K).totalDegree ≤ 2 := by
    simpa using totalDegree_mul (X i : MvPolynomial (Fin 8) K) (X j)
  have hCXX (c : K) (i j : Fin 8) : (C c * X i * X j).totalDegree ≤ 2 := by
    rw [mul_assoc]
    exact (totalDegree_mul _ _).trans (by simpa using hXX i j)
  simp only [rule, map_zero, add_zero]
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le (hXX 0 7) (hCXX k4 3 4)))
      (hCXX k5 2 5))) (hCXX k6 1 6))

/-- The normalized full-support agreeing family satisfies the low-degree closing condition. -/
theorem totalDegree_le_two_of_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {F : MvPolynomial (Fin 4) K} {k4 k5 k6 : K} (hform : P = rule F k4 k5 k6) :
    P.totalDegree ≤ 2 := by
  obtain ⟨hF, _, _⟩ := parameters_of_genericAgree hMA hGA hform
    (middle_ne_zero_of_fullSupport hMA hvars hform)
  rw [hform, hF]
  exact rule_zero_totalDegree_le_two k4 k5 k6

/-- The normalized case enters the direct classification through its verified
degree-two bound. The preceding normalization is not assumed to have been proved. -/
theorem irrClass_of_genericAgree [Infinite K] (h2 : (2 : K) ≠ 0)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {F : MvPolynomial (Fin 4) K} {k4 k5 k6 : K} (hform : P = rule F k4 k5 k6) :
    O2Thm5Statement.IrrClass P :=
  O2DirectPhase2.irrClass_of_totalDegree_le_two h2 hirr hMA
    (totalDegree_le_two_of_genericAgree hMA hvars hGA hform) hvars hGA

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotNormalized
