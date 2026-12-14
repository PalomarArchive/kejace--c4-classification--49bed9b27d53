/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.O2DirectPhase3.OneSlotMixedSupport

/-!
# Exclusion of mixed high-pair types

The reviewed Proposition 10.5(a) follows directly from the first Y identity
and the private-fibre Wronskian calculation. We also record the constant-ratio
consequence of all three Y identities in the all-additive case (§10.5(b)).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPairTypes

open Function Finset MvPolynomial O2Direct OneSlotQuadratics OneSlotPairDiscriminants
open OneSlotQuadraticProportional OneSlotMixedSupport OneSlotYPreimages OneSlotClearedPaths
open OneSlotPrivateDiscriminant

noncomputable section

variable {K : Type*} [Field K] [Infinite K] [CharZero K] [IsAlgClosed K]

/-- The first factor of Y1 equates the types of pairs 45 and 46. -/
theorem first_Y1_type {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) : discr (q 0 5) = 0 ↔ discr (q 2 4) = 0 := by
  by_cases hc : ∃ a : K, poly (num q 0 0) = C a * poly (den q 0 0)
  · exact discr_zero_iff (proportional_of_constant_ratio (hF.2.1 0 5) hc)
  · have h45 := actual_Y_incident_multiplicative hirr hMA hvars hGA hF 0 0 hc
      (j := 0) (k := 1) (by decide) (by decide)
    have h46 := actual_Y_incident_multiplicative hirr hMA hvars hGA hF 0 0 hc
      (j := 0) (k := 2) (by decide) (by decide)
    have he := pair_discr_zero_iff hMA hF (j := 0) (k := 1) (by decide)
    change discr (q 0 5) = 0 ↔ discr (q 1 4) = 0 at he
    change discr (q 1 4) ≠ 0 at h45
    change discr (q 2 4) ≠ 0 at h46
    exact iff_of_false (fun h ↦ h45 (he.mp h)) h46

/-- The second factor of Y1 equates the types of pairs 46 and 56. -/
theorem second_Y1_type {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) : discr (q 0 6) = 0 ↔ discr (q 2 5) = 0 := by
  by_cases hc : ∃ a : K, poly (num q 0 1) = C a * poly (den q 0 1)
  · exact discr_zero_iff (proportional_of_constant_ratio (hF.2.1 0 6) hc)
  · have h46 := actual_Y_incident_multiplicative hirr hMA hvars hGA hF 0 1 hc
      (j := 2) (k := 0) (by decide) (by decide)
    have h56 := actual_Y_incident_multiplicative hirr hMA hvars hGA hF 0 1 hc
      (j := 2) (k := 1) (by decide) (by decide)
    have he := pair_discr_zero_iff hMA hF (j := 1) (k := 2) (by decide)
    change discr (q 1 6) = 0 ↔ discr (q 2 5) = 0 at he
    change discr (q 0 6) ≠ 0 at h46
    change discr (q 1 6) ≠ 0 at h56
    exact iff_of_false h46 (fun h ↦ h56 (he.mpr h))

/-- All six directed high-pair factors have the same discriminant status. -/
theorem uniform_pair_type {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) :
    ∀ j k : Fin 3, j ≠ k → (discr (q j (high k)) = 0 ↔ discr (q 0 5) = 0) := by
  have h1 := first_Y1_type hirr hMA hvars hGA hF
  have h2 := second_Y1_type hirr hMA hvars hGA hF
  have h01 := pair_discr_zero_iff hMA hF (j := 0) (k := 1) (by decide)
  have h02 := pair_discr_zero_iff hMA hF (j := 0) (k := 2) (by decide)
  have h12 := pair_discr_zero_iff hMA hF (j := 1) (k := 2) (by decide)
  change discr (q 0 5) = 0 ↔ discr (q 1 4) = 0 at h01
  change discr (q 0 6) = 0 ↔ discr (q 2 4) = 0 at h02
  change discr (q 1 6) = 0 ↔ discr (q 2 5) = 0 at h12
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp only [high] at * <;> tauto

/-- Reviewed Proposition 10.5(a): there are no mixed pair types. -/
theorem pair_type_dichotomy {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) :
    (∀ j k : Fin 3, j ≠ k → discr (q j (high k)) = 0) ∨
      (∀ j k : Fin 3, j ≠ k → discr (q j (high k)) ≠ 0) := by
  have h := uniform_pair_type hirr hMA hvars hGA hF
  by_cases hz : discr (q 0 5) = 0
  · exact Or.inl (fun j k hjk ↦ (h j k hjk).mpr hz)
  · exact Or.inr (fun j k hjk hd ↦ hz ((h j k hjk).mp hd))

/-- A concrete high pair inside each of the six private triples. -/
def privatePair : Fin 3 → Fin 2 → Fin 3 × Fin 3 :=
  ![![(0, 2), (0, 2)], ![(0, 2), (1, 2)], ![(0, 1), (0, 2)]]

theorem privatePair_valid (j : Fin 3) (i : Fin 2) :
    (privatePair j i).1 ≠ (privatePair j i).2 ∧
      high (privatePair j i).1 ∈ privateTriple j i ∧ high (privatePair j i).2 ∈ privateTriple j i := by
  fin_cases j <;> fin_cases i <;> decide

/-- In the all-additive branch every one of the six Y ratios is constant. -/
theorem additive_Y_proportional {P : MvPolynomial (Fin 8) K}
    (hirr : Irreducible P) (hMA : PolyMA P) (hvars : P.vars = univ)
    (hGA : GenericAgree (evalP P)) {c : Fin 3 → K} {q : Fin 3 → Fin 8 → Quad K}
    (hF : Factored P c q) (hA : ∀ j k : Fin 3, j ≠ k → discr (q j (high k)) = 0) :
    ∀ j i, Proportional (num q j i) (den q j i) := by
  intro j i
  apply proportional_of_constant_ratio (hF.2.1 _ _)
  by_contra hnc
  obtain ⟨hne, hfirst, hsecond⟩ := privatePair_valid j i
  have hn := actual_Y_pair_multiplicative hirr hMA hvars hGA hF j i hnc hne hfirst hsecond
  exact hn (hA _ _ hne)

end

end IntegrableSystems.CubeType.O2DirectPhase3.OneSlotPairTypes
