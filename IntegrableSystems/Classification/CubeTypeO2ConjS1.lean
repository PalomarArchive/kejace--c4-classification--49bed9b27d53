module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Defs
public import IntegrableSystems.Classification.CubeTypeO2ConjS1Basic
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ExitData

/-!
# S1 (`ConjS1`): the named Props (O2F-60)

Statement-only skeleton of `docs/formalization/o2-conjS-tickets.md` §7.2. Each `def` is an open
named proposition, not a theorem; later tickets prove them or leave them named.
`conjS1_of` (O2F-63) is proved at the end: S1NoA and S1NoB give ConjS1 (trichotomy, and the corner
reversal for sub-case (C)). `s1NoB_of` (O2F-87) assembles `S1NoB` from `S1_6`, `S1_7`, `S1_8` and the exit normalisation (O2F-65).

Not claimed: any of these propositions.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable

noncomputable section

variable {K : Type*} [Field K]

/-- No irreducible full-support GA rule of order one is in sub-case (A) (Theorem 40, O2F-69). -/
def S1NoA : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
  GenericAgree (evalP R) → OrderOne R → ¬ SubA R

/-- No irreducible full-support GA rule of order one is in sub-case (B) (O2F-87). -/
def S1NoB : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
  GenericAgree (evalP R) → OrderOne R → SubB R → False

/-- Theorem 48.2: all twelve `λ_v`, `λ′_v` nonzero ⇒ (i) upper rule trivial with `ε′₀ = 0`, or
(ii) lower rule trivial and `ε′₀ = ε′₁ = 0`. -/
def Thm48_2 : Prop := ∀ (l l' : Fin 4 → K) (e e' : Fin 3 → K) (κ κ' : Fin 2 → Fin 2 → K),
  (∀ v, lam6 l v ≠ 0) → (∀ v, lam6 l' v ≠ 0) → PairCons (bRule l e κ) (bRule l' e' κ') →
  (e' = 0 ∧ κ' = 0) ∨ (e 1 = 0 ∧ e 2 = 0 ∧ κ = 0 ∧ e' 0 = 0 ∧ e' 1 = 0)

/-- Theorem 55.1: `(λ₄, λ₅) ≠ 0`, `λ′ ≠ 0`, lower pattern not `⊇ {3,4}`, not `⊇ {1,6}` ⇒ (U) or
(L). -/
def Thm55_1 : Prop := ∀ (l l' : Fin 4 → K) (e e' : Fin 3 → K) (κ κ' : Fin 2 → Fin 2 → K),
  (l 2 ≠ 0 ∨ l 3 ≠ 0) → l' ≠ 0 → ¬ (lam6 l 2 = 0 ∧ lam6 l 3 = 0) →
  ¬ (lam6 l 0 = 0 ∧ lam6 l 5 = 0) →
  PairCons (bRule l e κ) (bRule l' e' κ') →
  (e' = 0 ∧ κ' = 0) ∨ ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧
    bRule l e κ = (C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3) + C (l 2) * (X 4 - X 6) +
      C (l 3) * (X 5 - X 6)) * ℓ

/-- Theorem 63.4 (S1.6). -/
def S1_6 : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
  GenericAgree (evalP R) → OrderOne R → ¬ SubC R → ∀ E : ExitData R, E.eD ≠ 0 →
  ¬ (∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v) →
  ¬ (∀ v ∈ ({1, 2, 3} : Finset (Fin 8)), E.ZLo v) → False

/-- Theorem 64.5 (S1.7). -/
def S1_7 : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
  GenericAgree (evalP R) → OrderOne R → ¬ SubC R → ∀ E : ExitData R, E.eD ≠ 0 →
  ¬ (∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v) →
  (∀ v ∈ ({1, 2, 3} : Finset (Fin 8)), E.ZLo v) → False

/-- Corollary 87.6 (S1.8). -/
def S1_8 : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
  GenericAgree (evalP R) → OrderOne R → ¬ SubC R → ∀ E : ExitData R, E.eD ≠ 0 →
  (∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v) → False

/-- Outside sub-case (C) the two sub-cases (A) and (B) are excluded by `S1NoA` and `S1NoB`. -/
theorem false_of_not_subC (hA : S1NoA (K := K)) (hB : S1NoB (K := K)) {R : MvPolynomial (Fin 8) K}
    (hR : PolyMA R) (hI : Irreducible R) (hv : R.vars = Finset.univ) (hG : GenericAgree (evalP R))
    (h1 : OrderOne R) (hC : ¬ SubC R) : False := by
  by_cases hF : FixedExit R
  · exact hB R hR hI hv hG h1 ⟨hF, hC⟩
  · exact hA R hR hI hv hG h1 ⟨hF, hC⟩

/-- **O2F-87.** `S1NoB` from the three exit-pattern Props: after a common map to a finite exit
(O2F-65), split on `Z_up = {1..6}` (`S1_8`), else on `{1,2,3} ⊆ Z_lo` (`S1_7`), else `S1_6`. -/
theorem s1NoB_of [CharZero K] (h6 : S1_6 (K := K)) (h7 : S1_7 (K := K)) (h8 : S1_8 (K := K)) :
    S1NoB (K := K) := by
  intro R hR hI hv hG h1 hB
  have hgood : O2ConjS2.GoodRule R := ⟨hR, hI, hv, hG⟩
  obtain ⟨E⟩ := exitData_of_subB hR h1 hB
  obtain ⟨g, -, hg, h1', hnC', E', hE'⟩ := exists_mob_exit_finite hgood h1 hB.2 E
  obtain ⟨hR', hI', hv', hG'⟩ := hg
  by_cases hU : ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E'.ZUp v
  · exact h8 _ hR' hI' hv' hG' h1' hnC' E' hE' hU
  · by_cases hL : ∀ v ∈ ({1, 2, 3} : Finset (Fin 8)), E'.ZLo v
    · exact h7 _ hR' hI' hv' hG' h1' hnC' E' hE' hU hL
    · exact h6 _ hR' hI' hv' hG' h1' hnC' E' hE' hU hL

/-- **O2F-63.** `ConjS1` from the exclusion of sub-cases (A) and (B): sub-case (C) is moved to
(A) or (B) by the corner reversal (Proposition 24.2 (C)). -/
theorem conjS1_of [Infinite K] (hA : S1NoA (K := K)) (hB : S1NoB (K := K)) :
    ConjS1 (K := K) := by
  intro R hR hI hv hG hα hW
  have h1 : OrderOne R := ⟨hα, hW⟩
  by_cases hC : SubC R
  · have hmem : ∀ v : Fin 8, v ∈ R.vars := fun v ↦ by rw [hv]; exact Finset.mem_univ _
    have hG' := CornerReversal.genericAgree_revPoly hI hR (hmem 0) (hmem 4) (hmem 5) (hmem 6) (hmem 7) hG
    exact false_of_not_subC hA hB (CornerReversal.polyMA_revPoly hR) (CornerReversal.irreducible_revPoly hI)
      (CornerReversal.vars_revPoly_eq_univ hv) hG' (orderOne_revPoly_iff.mpr h1) (not_subC_revPoly hR h1 hC)
  · exact false_of_not_subC hA hB hR hI hv hG h1 hC

end

end IntegrableSystems.CubeType.O2ConjS1
