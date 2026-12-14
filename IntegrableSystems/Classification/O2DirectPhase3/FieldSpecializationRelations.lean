/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.FieldSpecialization

/-!
# Specialization preserves polynomial relations

The finite coefficient algebra constructed in `FieldSpecialization` preserves
all polynomial identities over the base polynomial ring, while keeping the
second input nonzero. This is a standard Nullstellensatz consequence; it does
not assume or assert an O2 private-root descent.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization

open MvPolynomial

noncomputable section

variable {K F ι : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

/-- A pair specializes while preserving all base relations, a nonzero
denominator and containment of each monomial support. -/
theorem exists_preserving_relations_support (a b : MvPolynomial ι F) (hb : b ≠ 0) :
    ∃ a₀ b₀ : MvPolynomial ι K, b₀ ≠ 0 ∧
      a₀.support ⊆ a.support ∧ b₀.support ⊆ b.support ∧
      ∀ Q : MvPolynomial (Fin 2) (MvPolynomial ι K),
        eval₂Hom (map (algebraMap K F)) ![a, b] Q = 0 →
        eval₂Hom (RingHom.id _) ![a₀, b₀] Q = 0 := by
  classical
  obtain ⟨S, _, a', b', σ, ha, hb', hσ⟩ :=
    exists_polynomial_specialization K F ι a b hb
  let inc : MvPolynomial ι S →+* MvPolynomial ι F := map (algebraMap S F)
  let spec : MvPolynomial ι S →+* MvPolynomial ι K := map σ.toRingHom
  let base : MvPolynomial ι K →+* MvPolynomial ι S := map (algebraMap K S)
  have hinc : inc.comp base = map (algebraMap K F) := by
    ext c i <;> simp [inc, base]
  have hspec : spec.comp base = RingHom.id _ := by
    ext c i <;> simp [spec, base]
  have hinj : Function.Injective (algebraMap S F) := by
    intro x y h
    exact Subtype.ext h
  have hsa : (spec a').support ⊆ a.support := by
    rw [← ha, support_map_of_injective a' hinj]
    exact support_map_subset σ.toRingHom a'
  have hsb : (spec b').support ⊆ b.support := by
    rw [← hb', support_map_of_injective b' hinj]
    exact support_map_subset σ.toRingHom b'
  refine ⟨spec a', spec b', hσ, hsa, hsb, ?_⟩
  intro Q hQ
  have hlift : eval₂Hom base ![a', b'] Q = 0 := by
    apply map_injective (algebraMap S F) (by
      intro x y h
      exact Subtype.ext h)
    change inc (eval₂Hom base ![a', b'] Q) = inc 0
    rw [map_zero, map_eval₂Hom, hinc]
    have hv : (fun i : Fin 2 ↦ inc (![a', b'] i)) = ![a, b] := by
      funext i
      fin_cases i <;> simp [inc, ha, hb']
    rw [hv]
    exact hQ
  have h := congrArg spec hlift
  rw [map_zero, map_eval₂Hom, hspec] at h
  have hv : (fun i : Fin 2 ↦ spec (![a', b'] i)) = ![spec a', spec b'] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h
  exact h

/-- A pair of polynomials over an extension field has a specialization over
the algebraically closed base field preserving every base polynomial relation
and keeping the second polynomial nonzero. -/
theorem exists_preserving_relations (a b : MvPolynomial ι F) (hb : b ≠ 0) :
    ∃ a₀ b₀ : MvPolynomial ι K, b₀ ≠ 0 ∧
      ∀ Q : MvPolynomial (Fin 2) (MvPolynomial ι K),
        eval₂Hom (map (algebraMap K F)) ![a, b] Q = 0 →
        eval₂Hom (RingHom.id _) ![a₀, b₀] Q = 0 := by
  obtain ⟨a₀, b₀, hb₀, _, _, hrel⟩ := exists_preserving_relations_support (K := K) a b hb
  exact ⟨a₀, b₀, hb₀, hrel⟩

end

end IntegrableSystems.CubeType.O2DirectPhase3.FieldSpecialization
