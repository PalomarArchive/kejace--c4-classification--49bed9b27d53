/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Nullstellensatz

/-!
# Specialization of a finite coefficient algebra

The weak Nullstellensatz gives a specialization of any nontrivial finite-type
algebra over an algebraically closed field back to that field. Units survive.
This is a standard algebraic ingredient for the proposed alternative descent
in `docs/conjectures/o2-algebraic-descent-specialization-astra-20261201.md`;
no rational-function descent or O2 conclusion is asserted in this module.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization

noncomputable section

variable (K S : Type*) [Field K] [IsAlgClosed K] [CommRing S] [Nontrivial S]
  [Algebra K S] [Algebra.FiniteType K S]

/-- A nontrivial finite coefficient algebra over an algebraically closed
field admits a specialization fixing that field. -/
theorem exists_algHom : Nonempty (S →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let : m.IsMaximal := hm
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite K (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ m)
  exact ⟨(IsAlgClosed.lift : (S ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)⟩

/-- Every protected coefficient that is a unit remains nonzero after
specialization, so adjoining its inverse protects a polynomial denominator. -/
theorem exists_algHom_preserving_units :
    ∃ σ : S →ₐ[K] K, ∀ s : S, IsUnit s → σ s ≠ 0 := by
  obtain ⟨σ⟩ := exists_algHom K S
  exact ⟨σ, fun s hs ↦ (hs.map σ).ne_zero⟩

/-- Two polynomials over any extension of an algebraically closed field
can be lifted to a finite coefficient algebra and specialized back. A
chosen nonzero denominator polynomial remains nonzero. -/
theorem exists_polynomial_specialization (F ι : Type*) [Field F] [Algebra K F]
    (a b : MvPolynomial ι F) (hb : b ≠ 0) :
    ∃ S : Subalgebra K F, S.FG ∧
      ∃ (a' b' : MvPolynomial ι S) (σ : S →ₐ[K] K),
        MvPolynomial.map (algebraMap S F) a' = a ∧
        MvPolynomial.map (algebraMap S F) b' = b ∧
        MvPolynomial.map σ.toRingHom b' ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero hb
  let gens : Finset F := a.coeffs ∪ b.coeffs ∪ { (b.coeff d)⁻¹ }
  let S : Subalgebra K F := Algebra.adjoin K (gens : Set F)
  have hfg : S.FG := ⟨gens, rfl⟩
  let : Algebra.FiniteType K S := (Subalgebra.fg_iff_finiteType S).mp hfg
  have ha : a ∈ Set.range (MvPolynomial.map (algebraMap S F)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset, Subalgebra.setRange_algebraMap]
    intro c hc
    exact Algebra.subset_adjoin (by
      simp only [gens, Finset.mem_coe, Finset.mem_union, Finset.mem_singleton]
      exact Or.inl (Or.inl hc))
  have hb' : b ∈ Set.range (MvPolynomial.map (algebraMap S F)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset, Subalgebra.setRange_algebraMap]
    intro c hc
    exact Algebra.subset_adjoin (by
      simp only [gens, Finset.mem_coe, Finset.mem_union, Finset.mem_singleton]
      exact Or.inl (Or.inr hc))
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb'
  have hcoeff : (b'.coeff d : F) = b.coeff d := by
    have h := congrArg (fun p : MvPolynomial ι F ↦ p.coeff d) hb'
    simpa only [MvPolynomial.coeff_map, Subalgebra.algebraMap_apply] using h
  have hinv : (b.coeff d)⁻¹ ∈ S :=
    Algebra.subset_adjoin (by simp [gens])
  have hunit : IsUnit (b'.coeff d) := by
    apply IsUnit.of_mul_eq_one (⟨(b.coeff d)⁻¹, hinv⟩ : S)
    apply Subtype.ext
    change (b'.coeff d : F) * (b.coeff d)⁻¹ = 1
    rw [hcoeff, mul_inv_cancel₀ hd]
  obtain ⟨σ, hσ⟩ := exists_algHom_preserving_units K S
  refine ⟨S, hfg, a', b', σ, ha', hb', ?_⟩
  apply MvPolynomial.ne_zero_iff.mpr
  refine ⟨d, ?_⟩
  rw [MvPolynomial.coeff_map]
  exact hσ (b'.coeff d) hunit

end

end IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization
