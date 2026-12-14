/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FieldSpecializationRelations
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Degree bounds survive descent of a rational-function representation

Specializing the coefficients of an existing bounded pair preserves its
cross relation with a base-field pair and cannot introduce new monomials.
Thus no theorem about preserving coprimality under extension is needed to
obtain a bounded pair over the base field.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization

open MvPolynomial

noncomputable section

variable {K F ι : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

/-- Specialize a representation while preserving a fixed base quotient. -/
theorem exists_pair_preserving_cross (a b : MvPolynomial ι F) (hb : b ≠ 0)
    (u v : MvPolynomial ι K)
    (hcross : map (algebraMap K F) v * a = map (algebraMap K F) u * b) :
    ∃ a₀ b₀ : MvPolynomial ι K, b₀ ≠ 0 ∧
      a₀.support ⊆ a.support ∧ b₀.support ⊆ b.support ∧ v * a₀ = u * b₀ := by
  obtain ⟨a₀, b₀, hb₀, ha, hb', hrel⟩ :=
    exists_preserving_relations_support (K := K) a b hb
  refine ⟨a₀, b₀, hb₀, ha, hb', ?_⟩
  have h := hrel (C v * X 0 - C u * X 1) (by
    simpa only [map_sub, map_mul, eval₂Hom_C, eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, sub_eq_zero] using hcross)
  simpa only [map_sub, map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.id_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, sub_eq_zero] using h

/-- The specialized pair inherits arbitrary separate degree bounds. -/
theorem exists_pair_preserving_cross_degrees (a b : MvPolynomial ι F) (hb : b ≠ 0)
    (u v : MvPolynomial ι K)
    (hcross : map (algebraMap K F) v * a = map (algebraMap K F) u * b)
    (da db : ι → ℕ) (ha : ∀ i, a.degreeOf i ≤ da i) (hbdeg : ∀ i, b.degreeOf i ≤ db i) :
    ∃ a₀ b₀ : MvPolynomial ι K, b₀ ≠ 0 ∧
      (∀ i, a₀.degreeOf i ≤ da i) ∧ (∀ i, b₀.degreeOf i ≤ db i) ∧ v * a₀ = u * b₀ := by
  obtain ⟨a₀, b₀, hb₀, hsa, hsb, hcross₀⟩ := exists_pair_preserving_cross a b hb u v hcross
  refine ⟨a₀, b₀, hb₀, ?_, ?_, hcross₀⟩
  · intro i
    exact (degreeOf_le_iff.mpr fun d hd ↦ monomial_le_degreeOf i (hsa hd)).trans (ha i)
  · intro i
    exact (degreeOf_le_iff.mpr fun d hd ↦ monomial_le_degreeOf i (hsb hd)).trans (hbdeg i)

end

end IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization
