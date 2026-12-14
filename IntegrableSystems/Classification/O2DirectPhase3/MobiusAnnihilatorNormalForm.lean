/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.BranchBFactorAlg
public import IntegrableSystems.Classification.O2DirectPhase3.MobiusGraphFactor

/-!
# Polynomial normal forms from a Möbius annihilator

This is the algebraic step of the reviewed private-graph Lemma 8(b).
The determinant of the Möbius coefficient matrix supplies a constant
Bézout identity. A second derivative removes the input variable from
the multiplier, without choosing rational lifts from a quotient field.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.MobiusNormalForm

open Function Finset MvPolynomial O2Direct
open MobiusGraphFactor FaceLemmaAux O2MainConditional O2Thm5Statement O2ListLevelTwist ParityPencil

noncomputable section

variable {K : Type*} [Field K]

/-- The numerator of the Möbius map, evaluated at one cube slot. -/
def numerator (m : K × K × K × K) (i : Fin 8) : MvPolynomial (Fin 8) K :=
  C m.1 * X i + C m.2.1

/-- The denominator of the Möbius map, evaluated at one cube slot. -/
def denominator (m : K × K × K × K) (i : Fin 8) : MvPolynomial (Fin 8) K :=
  C m.2.2.1 * X i + C m.2.2.2

/-- The cleared equation for the root on slots 3 and 7. -/
def annihilator (P : MvPolynomial (Fin 8) K) (m : K × K × K × K) :
    MvPolynomial (Fin 8) K :=
  denominator m 3 * evalVarZero 7 P + numerator m 3 * pderiv 7 P

/-- The polynomial graph multiplier with slot 3 set to zero. -/
def multiplier (P : MvPolynomial (Fin 8) K) (m : K × K × K × K) :
    MvPolynomial (Fin 8) K :=
  C (gdet m)⁻¹ * (C m.1 * evalVarZero 3 (pderiv 7 P) +
    C m.2.2.1 * evalVarZero 3 (evalVarZero 7 P))

private theorem dvd_pderiv_of_notMem {h Q : MvPolynomial (Fin 8) K}
    {i : Fin 8} (hi : i ∉ h.vars) (hd : h ∣ Q) : h ∣ pderiv i Q := by
  obtain ⟨R, rfl⟩ := hd
  rw [pderiv_mul, pderiv_eq_zero_of_notMem_vars hi, zero_mul, zero_add]
  exact dvd_mul_right _ _

/-- The second input derivative extracts twice the leading Bézout combination. -/
theorem second_pderiv_annihilator {P : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) (m : K × K × K × K) :
    pderiv 3 (pderiv 3 (annihilator P m)) =
      C (2 : K) * (C m.1 * pderiv 3 (pderiv 7 P) +
        C m.2.2.1 * pderiv 3 (evalVarZero 7 P)) := by
  have ha : (pderiv 7 P).degreeOf 3 ≤ 1 :=
    (degreeOf_pderiv_le_self 7 3 P).trans (hMA 3)
  have hb : (evalVarZero 7 P).degreeOf 3 ≤ 1 := by
    rw [evalVarZero_eq_evalSetZero]
    exact (degreeOf_evalSetZero_le _ _ _).trans (hMA 3)
  have ha' := pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one ha)
  have hb' := pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_deg_le_one hb)
  simp only [annihilator, numerator, denominator, map_add, pderiv_mul, pderiv_C,
    pderiv_X_self, ha', hb', map_ofNat, map_zero, Derivation.map_one_eq_zero]
  ring

/-- A constant-coefficient Bézout identity gives the graph decomposition before slicing. -/
theorem pencil_identity (A B : MvPolynomial (Fin 8) K)
    {m : K × K × K × K} (hm : gdet m ≠ 0) :
    A * X 7 + B =
      (C (gdet m)⁻¹ * (C m.1 * A + C m.2.2.1 * B)) * mobGraph m 3 7 +
      C (gdet m)⁻¹ * (C m.1 - C m.2.2.1 * X 7) *
        (denominator m 3 * B + numerator m 3 * A) := by
  have hc : C (gdet m) * C (gdet m)⁻¹ = (1 : MvPolynomial (Fin 8) K) := by
    rw [← map_mul, mul_inv_cancel₀ hm, map_one]
  calc
    A * X 7 + B = C (gdet m) * C (gdet m)⁻¹ * (A * X 7 + B) := by rw [hc, one_mul]
    _ = _ := by
      simp only [gdet, mobGraph, numerator, denominator, map_sub, map_mul]
      ring

private theorem vars_scalar_mul_subset (c : K) (Q : MvPolynomial (Fin 8) K) :
    (C c * Q).vars ⊆ Q.vars := by
  simpa only [vars_C, empty_union] using vars_mul (C c) Q

/-- The explicit multiplier omits both graph slots. -/
theorem multiplier_vars_subset {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (m : K × K × K × K) : (multiplier P m).vars ⊆ {0, 1, 2, 4, 5, 6} := by
  have hs : (multiplier P m).vars ⊆
      (evalVarZero 3 (pderiv 7 P)).vars ∪ (evalVarZero 3 (evalVarZero 7 P)).vars := by
    apply (vars_scalar_mul_subset _ _).trans
    exact (vars_add_subset _ _).trans
      (union_subset_union (vars_scalar_mul_subset _ _) (vars_scalar_mul_subset _ _))
  intro i hi
  rcases mem_union.mp (hs hi) with hi | hi
  · have hi3 : i ≠ 3 := by
      intro he
      subst i
      exact notMem_vars_evalVarZero 3 (pderiv 7 P) hi
    have hi7 : i ≠ 7 := by
      intro he
      subst i
      exact notMem_vars_pderiv_of_deg_le_one (hMA 7)
        (vars_evalVarZero_subset 3 (pderiv 7 P) hi)
    exact (by decide : ∀ i : Fin 8, i ≠ 3 → i ≠ 7 →
      i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8))) i hi3 hi7
  · have hi3 : i ≠ 3 := by
      intro he
      subst i
      exact notMem_vars_evalVarZero 3 (evalVarZero 7 P) hi
    have hi7 : i ≠ 7 := by
      intro he
      subst i
      exact notMem_vars_evalVarZero 7 P (vars_evalVarZero_subset 3 (evalVarZero 7 P) hi)
    exact (by decide : ∀ i : Fin 8, i ≠ 3 → i ≠ 7 →
      i ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 8))) i hi3 hi7

/-- Taking the explicit multiplier preserves separate affinity. -/
theorem multiplier_polyMA {P : MvPolynomial (Fin 8) K} (hMA : PolyMA P)
    (m : K × K × K × K) : PolyMA (multiplier P m) := by
  intro i
  have hz (j : Fin 8) (Q : MvPolynomial (Fin 8) K) :
      (evalVarZero j Q).degreeOf i ≤ Q.degreeOf i := by
    rw [evalVarZero_eq_evalSetZero]
    exact degreeOf_evalSetZero_le _ _ _
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_add_le _ _ _).trans
  exact max_le
    ((degreeOf_C_mul_le _ _ _).trans
      ((hz 3 _).trans ((degreeOf_pderiv_le_self 7 i P).trans (hMA i))))
    ((degreeOf_C_mul_le _ _ _).trans ((hz 3 _).trans ((hz 7 P).trans (hMA i))))

variable [CharZero K]

/-- An absent input in the divisor lets the multiplier be chosen independent of that input. -/
theorem exists_remainder {P h : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {m : K × K × K × K} (hm : gdet m ≠ 0)
    (h3 : (3 : Fin 8) ∉ h.vars) (hd : h ∣ annihilator P m) :
    ∃ G : MvPolynomial (Fin 8) K,
      P = multiplier P m * mobGraph m 3 7 + h * G := by
  have hdd := dvd_pderiv_of_notMem h3 (dvd_pderiv_of_notMem h3 hd)
  rw [second_pderiv_annihilator hMA m] at hdd
  have htwo : IsUnit (C (2 : K) : MvPolynomial (Fin 8) K) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : K) ≠ 0)).map C
  have hlead := htwo.dvd_mul_left.mp hdd
  let T := C (gdet m)⁻¹ * (C m.1 * pderiv 7 P + C m.2.2.1 * evalVarZero 7 P)
  have hdiff : h ∣ T - multiplier P m := by
    have ha : (pderiv 7 P).degreeOf 3 ≤ 1 :=
      (degreeOf_pderiv_le_self 7 3 P).trans (hMA 3)
    have hb : (evalVarZero 7 P).degreeOf 3 ≤ 1 := by
      rw [evalVarZero_eq_evalSetZero]
      exact (degreeOf_evalSetZero_le _ _ _).trans (hMA 3)
    have he : T - multiplier P m = C (gdet m)⁻¹ * X 3 *
        (C m.1 * pderiv 3 (pderiv 7 P) + C m.2.2.1 * pderiv 3 (evalVarZero 7 P)) := by
      dsimp [T, multiplier]
      linear_combination C (gdet m)⁻¹ * C m.1 *
        (eq_pderiv_mul_X_add_of_deg_le_one ha) + C (gdet m)⁻¹ * C m.2.2.1 *
        (eq_pderiv_mul_X_add_of_deg_le_one hb)
    rw [he]
    exact dvd_mul_of_dvd_right hlead _
  have hid : P - multiplier P m * mobGraph m 3 7 =
      C (gdet m)⁻¹ * (C m.1 - C m.2.2.1 * X 7) * annihilator P m +
        (T - multiplier P m) * mobGraph m 3 7 := by
    have he := pencil_identity (pderiv 7 P) (evalVarZero 7 P) hm
    rw [← eq_pderiv_mul_X_add_of_deg_le_one (hMA 7)] at he
    change P = T * mobGraph m 3 7 +
      C (gdet m)⁻¹ * (C m.1 - C m.2.2.1 * X 7) * annihilator P m at he
    linear_combination he
  have hrem : h ∣ P - multiplier P m * mobGraph m 3 7 := by
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left hdiff _)
  obtain ⟨G, hG⟩ := hrem
  exact ⟨G, by linear_combination hG⟩

/-- The decomposition has polynomial, separately affine coefficients with the
complementary supports needed for the actual face-type normal form. -/
theorem supported_normal_form {P h : MvPolynomial (Fin 8) K}
    (hMA : PolyMA P) {m : K × K × K × K} (hm : gdet m ≠ 0)
    (hh : h ≠ 0) (hs : h.vars ⊆ {0, 4})
    (h0 : (0 : Fin 8) ∈ h.vars) (h4 : (4 : Fin 8) ∈ h.vars)
    (hd : h ∣ annihilator P m) :
    ∃ a G : MvPolynomial (Fin 8) K,
      P = a * mobGraph m 3 7 + h * G ∧
      a.vars ⊆ {0, 1, 2, 4, 5, 6} ∧ G.vars ⊆ {1, 2, 3, 5, 6, 7} ∧
      PolyMA a ∧ PolyMA G := by
  have h3 : (3 : Fin 8) ∉ h.vars := fun hi ↦ by simpa using hs hi
  obtain ⟨G, hG⟩ := exists_remainder hMA hm h3 hd
  let a := multiplier P m
  have has : a.vars ⊆ {0, 1, 2, 4, 5, 6} := multiplier_vars_subset hMA m
  have ham : PolyMA a := multiplier_polyMA hMA m
  have hls : (mobGraph m 3 7).vars ⊆ {3, 7} := vars_mobGraphGen_subset m 3 7
  have hlm : PolyMA (mobGraph m 3 7) :=
    fun i ↦ degreeOf_mobGraphGen_le_one m (by decide : (3 : Fin 8) ≠ 7) i
  have hprod : PolyMA (a * mobGraph m 3 7) := by
    intro i
    apply (degreeOf_mul_le i _ _).trans
    by_cases hi : i ∈ ({3, 7} : Finset (Fin 8))
    · have ha0 : a.degreeOf i = 0 := by
        have hn : i ∉ a.vars := fun hx ↦
          (Finset.disjoint_left.mp
            (by decide : Disjoint ({3, 7} : Finset (Fin 8)) {0, 1, 2, 4, 5, 6}))
              hi (has hx)
        simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using hn
      rw [ha0, zero_add]
      exact hlm i
    · have hl0 : (mobGraph m 3 7).degreeOf i = 0 :=
        by simpa only [mem_vars_iff_degreeOf_ne_zero, not_not] using
          (show i ∉ (mobGraph m 3 7).vars from fun hx ↦ hi (hls hx))
      rw [hl0, add_zero]
      exact ham i
  have hgm : PolyMA (h * G) := by
    have he : h * G = P - a * mobGraph m 3 7 := by linear_combination -hG
    rw [he]
    exact fun i ↦ (degreeOf_sub_le i _ _).trans (max_le (hMA i) (hprod i))
  by_cases hz : G = 0
  · exact ⟨a, G, hG, has, by simp [hz], ham, fun i ↦ by simp [hz]⟩
  have hdeg (i : Fin 8) : h.degreeOf i + G.degreeOf i ≤ 1 := by
    rw [← degreeOf_mul_eq hh hz]
    exact hgm i
  have hg0 : (0 : Fin 8) ∉ G.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, not_not]
    have hp := mem_vars_iff_degreeOf_ne_zero.mp h0
    have := hdeg 0
    omega
  have hg4 : (4 : Fin 8) ∉ G.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, not_not]
    have hp := mem_vars_iff_degreeOf_ne_zero.mp h4
    have := hdeg 4
    omega
  refine ⟨a, G, hG, has, ?_, ham, fun i ↦ by have := hdeg i; omega⟩
  intro i hi
  exact (by decide : ∀ i : Fin 8, i ≠ 0 → i ≠ 4 →
    i ∈ ({1, 2, 3, 5, 6, 7} : Finset (Fin 8))) i
      (fun he ↦ hg0 (he ▸ hi)) (fun he ↦ hg4 (he ▸ hi))

end

end IntegrableSystems.CubeType.O2DirectPhase3.MobiusNormalForm
