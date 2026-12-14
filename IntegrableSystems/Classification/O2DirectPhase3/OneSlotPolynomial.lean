/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotConstant

/-!
# Polynomial normalization of the one-slot endgame

This module formalizes the divisibility and multi-affine degree step in dossier
§10.8, case `e ≠ 0`, after the three coefficient ratios have been normalized.
The preceding rational separation and common translation remain separate.
The ordinary argument was reviewed in `o2-branchB-oneslot-20261129`, draft 0.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPolynomial

open Function Finset MvPolynomial O2Direct OneSlotNormalized

noncomputable section

variable {K : Type*} [Field K]

/-- One nonzero normalized ratio forces the base variable to divide the top coefficient. -/
theorem base_dvd_slope {A G : MvPolynomial (Fin 4) K} {k : K} (hk : k ≠ 0)
    {i : Fin 4} (hi : i ≠ 0) (h : X 0 * G = C (-k) * X i * A) : X 0 ∣ A := by
  have hd : X 0 ∣ C (-k) * (X i * A) := by
    rw [← mul_assoc, ← h]
    exact dvd_mul_right _ _
  have hn : ¬ (X 0 : MvPolynomial (Fin 4) K) ∣ C (-k) := by
    rintro ⟨Q, hQ⟩
    have h0 := congrArg constantCoeff hQ
    simp at h0
    exact hk h0
  have ha := (X_dvd_mul_iff.mp hd).resolve_left hn
  exact (X_dvd_mul_iff.mp ha).resolve_left (by simpa using hi.symm)

/-- A multi-affine nonzero product `c Xᵢ G` has a factor `G` independent of `Xᵢ`. -/
theorem degreeOf_factor_eq_zero {G : MvPolynomial (Fin 4) K} (hG : G ≠ 0)
    {c : K} (hc : c ≠ 0) (i : Fin 4) (h : (C c * X i * G).degreeOf i ≤ 1) :
    G.degreeOf i = 0 := by
  have hC : (C c : MvPolynomial (Fin 4) K) ≠ 0 := by simpa
  rw [degreeOf_mul_eq (mul_ne_zero hC (X_ne_zero i)) hG,
    degreeOf_mul_eq hC (X_ne_zero i), degreeOf_C, degreeOf_X_self] at h
  omega

/-- A polynomial independent of every variable is its constant coefficient. -/
theorem eq_C_of_degreeOf_eq_zero {G : MvPolynomial (Fin 4) K}
    (hG : ∀ i, G.degreeOf i = 0) : G = C (G.coeff 0) := by
  apply vars_eq_empty_iff_eq_C.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact (mem_vars_iff_degreeOf_ne_zero.mp hi) (hG i)

/-- The three normalized coefficient ratios and multi-affinity force a single
nonzero scalar factor. No generic-agreement input is needed for this algebraic step. -/
theorem coefficients_eq {A G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hA : A ≠ 0) (hMA : ∀ i, A.degreeOf i ≤ 1)
    (h4MA : G4.degreeOf 3 ≤ 1) (h5MA : G5.degreeOf 2 ≤ 1) (h6MA : G6.degreeOf 1 ≤ 1)
    {k4 k5 k6 : K} (hk4 : k4 ≠ 0) (hk5 : k5 ≠ 0) (hk6 : k6 ≠ 0)
    (h4 : X 0 * G4 = C (-k4) * X 3 * A)
    (h5 : X 0 * G5 = C (-k5) * X 2 * A)
    (h6 : X 0 * G6 = C (-k6) * X 1 * A) :
    ∃ c : K, c ≠ 0 ∧ A = C c * X 0 ∧
      G4 = C (-(c * k4)) * X 3 ∧ G5 = C (-(c * k5)) * X 2 ∧
      G6 = C (-(c * k6)) * X 1 := by
  obtain ⟨G, hAG⟩ := base_dvd_slope hk4 (by decide) h4
  have hG : G ≠ 0 := by intro h; simp [hAG, h] at hA
  have h4G : G4 = C (-k4) * X 3 * G := by
    apply mul_left_cancel₀ (X_ne_zero (0 : Fin 4))
    rw [h4, hAG]
    ring
  have h5G : G5 = C (-k5) * X 2 * G := by
    apply mul_left_cancel₀ (X_ne_zero (0 : Fin 4))
    rw [h5, hAG]
    ring
  have h6G : G6 = C (-k6) * X 1 * G := by
    apply mul_left_cancel₀ (X_ne_zero (0 : Fin 4))
    rw [h6, hAG]
    ring
  have hG0 : G.degreeOf 0 = 0 := by
    have h := hMA 0
    rw [hAG, degreeOf_mul_eq (X_ne_zero (0 : Fin 4)) hG, degreeOf_X_self] at h
    omega
  have hG3 := degreeOf_factor_eq_zero hG (neg_ne_zero.mpr hk4) 3 (h4G ▸ h4MA)
  have hG2 := degreeOf_factor_eq_zero hG (neg_ne_zero.mpr hk5) 2 (h5G ▸ h5MA)
  have hG1 := degreeOf_factor_eq_zero hG (neg_ne_zero.mpr hk6) 1 (h6G ▸ h6MA)
  obtain ⟨c, hGc⟩ : ∃ c : K, G = C c :=
    ⟨G.coeff 0, eq_C_of_degreeOf_eq_zero (by intro i; fin_cases i <;> assumption)⟩
  have hc : c ≠ 0 := by intro h; simp [hGc, h] at hG
  refine ⟨c, hc, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hAG, h4G, h5G, h6G, hGc, map_neg, map_mul] <;> ring


/-- The affine-in-the-last-four-slots family, expressed using base coefficients. -/
def rule (A B G4 G5 G6 : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 8) K :=
  rename baseSlots A * X 7 + rename baseSlots B + rename baseSlots G4 * X 4 +
    rename baseSlots G5 * X 5 + rename baseSlots G6 * X 6

private theorem pderiv_base (i : Fin 8) (hi : 4 ≤ i) (F : MvPolynomial (Fin 4) K) :
    pderiv i (rename baseSlots F) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (vars_rename baseSlots F h)
  have hb : baseSlots s < 4 := by fin_cases s <;> decide
  exact (ne_of_lt (hb.trans_le hi)) hs

/-- Differentiation recovers the four base coefficients. -/
theorem pderiv_rule (A B G4 G5 G6 : MvPolynomial (Fin 4) K) :
    pderiv 7 (rule A B G4 G5 G6) = rename baseSlots A ∧
    pderiv 4 (rule A B G4 G5 G6) = rename baseSlots G4 ∧
    pderiv 5 (rule A B G4 G5 G6) = rename baseSlots G5 ∧
    pderiv 6 (rule A B G4 G5 G6) = rename baseSlots G6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [rule, Derivation.leibniz, smul_eq_mul, pderiv_base 7 (by decide),
      pderiv_base 4 (by decide), pderiv_base 5 (by decide), pderiv_base 6 (by decide)]

/-- Every coefficient obtained by differentiation inherits the relevant degree bound. -/
theorem coefficient_degree_le {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    {F : MvPolynomial (Fin 4) K} {j : Fin 8} (hF : pderiv j P = rename baseSlots F)
    (i : Fin 4) : F.degreeOf i ≤ 1 := by
  rw [← degreeOf_rename_of_injective (show Function.Injective baseSlots by decide) i, ← hF]
  exact (degreeOf_pderiv_le_self j (baseSlots i) P).trans (hMA _)

/-- Full support makes the coefficient of the top variable nonzero. -/
theorem slope_ne_zero_of_fullSupport {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = rule A B G4 G5 G6) : A ≠ 0 := by
  intro hA
  have hd : pderiv 7 P = 0 := by
    rw [hform, (pderiv_rule A B G4 G5 G6).1, hA, map_zero]
  have heq : P = evalVarZero 7 P := by
    simpa [hd] using eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)
  have hnot := notMem_vars_evalVarZero (K := K) 7 P
  rw [← heq, hvars] at hnot
  exact hnot (mem_univ 7)

/-- The normalized coefficient ratios give the Miwa endgame shape up to a nonzero scalar. -/
theorem eq_scaled_normalized {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (hvars : P.vars = univ) {A B G4 G5 G6 : MvPolynomial (Fin 4) K}
    (hform : P = rule A B G4 G5 G6) {k4 k5 k6 : K}
    (hk4 : k4 ≠ 0) (hk5 : k5 ≠ 0) (hk6 : k6 ≠ 0)
    (h4 : X 0 * G4 = C (-k4) * X 3 * A)
    (h5 : X 0 * G5 = C (-k5) * X 2 * A)
    (h6 : X 0 * G6 = C (-k6) * X 1 * A) :
    ∃ c : K, c ≠ 0 ∧ P = C c * OneSlotNormalized.rule (C c⁻¹ * B) k4 k5 k6 := by
  have hd := pderiv_rule A B G4 G5 G6
  rw [← hform] at hd
  obtain ⟨c, hc, hAc, hG4c, hG5c, hG6c⟩ := coefficients_eq
    (slope_ne_zero_of_fullSupport hMA hvars hform) (coefficient_degree_le hMA hd.1)
    (coefficient_degree_le hMA hd.2.1 3) (coefficient_degree_le hMA hd.2.2.1 2)
    (coefficient_degree_le hMA hd.2.2.2 1) hk4 hk5 hk6 h4 h5 h6
  refine ⟨c, hc, ?_⟩
  have hC : (C c : MvPolynomial (Fin 8) K) * C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  simp only [hform, rule, OneSlotNormalized.rule, hAc, hG4c, hG5c, hG6c,
    map_mul, map_neg, rename_C, rename_X]
  norm_num [baseSlots]
  linear_combination -(rename ![(0 : Fin 8), 1, 2, 3] B) * hC


/-- Once the coefficient ratios are normalized, actual generic agreement gives the
low-degree closing condition. The rational separation and common translation are not assumed proved. -/
theorem totalDegree_le_two_of_normalizedRatios [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K} (hform : P = rule A B G4 G5 G6)
    {k4 k5 k6 : K} (hk4 : k4 ≠ 0) (hk5 : k5 ≠ 0) (hk6 : k6 ≠ 0)
    (h4 : X 0 * G4 = C (-k4) * X 3 * A)
    (h5 : X 0 * G5 = C (-k5) * X 2 * A)
    (h6 : X 0 * G6 = C (-k6) * X 1 * A) : P.totalDegree ≤ 2 := by
  obtain ⟨c, hc, hP⟩ := eq_scaled_normalized hMA hvars hform hk4 hk5 hk6 h4 h5 h6
  let Q := OneSlotNormalized.rule (C c⁻¹ * B) k4 k5 k6
  have hQ : Q = C c⁻¹ * P := by
    rw [hP, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  have hQMA : PolyMA Q := by
    rw [hQ]
    exact fun i ↦ (degreeOf_C_mul_le P i c⁻¹).trans (hMA i)
  have hQvars : Q.vars = univ := by rw [hQ, vars_C_mul_eq (inv_ne_zero hc), hvars]
  have hQGA : GenericAgree (evalP Q) := by
    rw [hQ]
    exact (genericAgree_C_mul_iff hMA (inv_ne_zero hc)).mpr hGA
  have hdQ := OneSlotNormalized.totalDegree_le_two_of_genericAgree hQMA hQvars hQGA rfl
  rw [hP]
  exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hdQ)

/-- The direct low-degree classification now applies under the explicit normalized-ratio hypotheses. -/
theorem irrClass_of_normalizedRatios [Infinite K] (h2 : (2 : K) ≠ 0)
    {P : MvPolynomial (Fin 8) K} (hirr : Irreducible P) (hMA : PolyMA P)
    (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K} (hform : P = rule A B G4 G5 G6)
    {k4 k5 k6 : K} (hk4 : k4 ≠ 0) (hk5 : k5 ≠ 0) (hk6 : k6 ≠ 0)
    (h4 : X 0 * G4 = C (-k4) * X 3 * A)
    (h5 : X 0 * G5 = C (-k5) * X 2 * A)
    (h6 : X 0 * G6 = C (-k6) * X 1 * A) : O2Thm5Statement.IrrClass P :=
  O2DirectPhase2.irrClass_of_totalDegree_le_two h2 hirr hMA
    (totalDegree_le_two_of_normalizedRatios hMA hvars hGA hform hk4 hk5 hk6 h4 h5 h6) hvars hGA


/-- A polynomial supported in the four base slots comes from four variables. -/
theorem exists_base_of_no_high_vars {P : MvPolynomial (Fin 8) K}
    (hP : ∀ j : Fin 8, 4 ≤ j → j ∉ P.vars) :
    ∃ F : MvPolynomial (Fin 4) K, rename baseSlots F = P := by
  apply exists_rename_eq_of_vars_subset_range P baseSlots (by decide)
  intro j hj
  have hj4 : j < 4 := lt_of_not_ge (fun h ↦ hP j h hj)
  exact (show ∀ j : Fin 8, j < 4 → ∃ s, baseSlots s = j by decide) j hj4

/-- The derivative definition `Affine4567` really gives the five-coefficient polynomial form.
This representation uses characteristic zero only when passing from a vanishing derivative to
absence of the corresponding variable. -/
theorem exists_rule_of_affine4567 [CharZero K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hAff : Affine4567 P) :
    ∃ A B G4 G5 G6 : MvPolynomial (Fin 4) K, P = rule A B G4 G5 G6 := by
  obtain ⟨A, hA⟩ := exists_base_of_no_high_vars
    (fun j hj ↦ notMem_vars_pderiv_of_affine4567 hMA hAff (j := 7) (by decide) hj)
  obtain ⟨G4, hG4⟩ := exists_base_of_no_high_vars
    (fun j hj ↦ notMem_vars_pderiv_of_affine4567 hMA hAff (j := 4) (by decide) hj)
  obtain ⟨G5, hG5⟩ := exists_base_of_no_high_vars
    (fun j hj ↦ notMem_vars_pderiv_of_affine4567 hMA hAff (j := 5) (by decide) hj)
  obtain ⟨G6, hG6⟩ := exists_base_of_no_high_vars
    (fun j hj ↦ notMem_vars_pderiv_of_affine4567 hMA hAff (j := 6) (by decide) hj)
  let R := P - rule A 0 G4 G5 G6
  have hd := pderiv_rule A 0 G4 G5 G6
  have hR : ∀ j : Fin 8, 4 ≤ j → j ∉ R.vars := by
    intro j hj
    apply notMem_vars_of_pderiv_eq_zero
    change pderiv j (P - rule A 0 G4 G5 G6) = 0
    rw [map_sub]
    have hjcases : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjcases with rfl | rfl | rfl | rfl
    · rw [hd.2.1, hG4, sub_self]
    · rw [hd.2.2.1, hG5, sub_self]
    · rw [hd.2.2.2, hG6, sub_self]
    · rw [hd.1, hA, sub_self]
  obtain ⟨B, hB⟩ := exists_base_of_no_high_vars hR
  refine ⟨A, B, G4, G5, G6, ?_⟩
  change rename baseSlots B = P - rule A 0 G4 G5 G6 at hB
  simp only [rule, map_zero, add_zero] at hB ⊢
  linear_combination -hB


/-- Constant coefficient ratios place the general five-coefficient form in the checked E2 case. -/
theorem escapeE2_of_constantRatios [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (hvars : P.vars = univ) (hGA : GenericAgree (evalP P))
    {A B G4 G5 G6 : MvPolynomial (Fin 4) K} (hform : P = rule A B G4 G5 G6)
    {c4 c5 c6 : K} (h4 : G4 = C (-c4) * A) (h5 : G5 = C (-c5) * A)
    (h6 : G6 = C (-c6) * A) : EscapeE2 P := by
  apply OneSlotConstant.escapeE2_of_genericAgree hMA hvars hGA
    (A := A) (B := B) (c4 := c4) (c5 := c5) (c6 := c6)
  rw [hform, h4, h5, h6]
  simp only [rule, OneSlotConstant.rule, map_mul, map_neg, rename_C]
  ring

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPolynomial
