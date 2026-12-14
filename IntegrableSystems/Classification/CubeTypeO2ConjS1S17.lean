module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16

/-!
# S1.7 (Theorem 64.5): named steps and the assembly (O2F-82)

Jet tower `docs/conjectures/o2-jet-tower.md` §§58, 64 (Propositions 58.1, 58.2, Theorem 58.3,
Lemma 64.1, Propositions 64.2–64.4, Theorem 64.5). Setting `S16Setting` with `E₄` (`{1,2,3} ⊆ Z_lo`).

* `FactorS17 R`: the factor list of Theorem 64.5 (`X₇ − y*`; `γ(X_s)X₇ + δ(X_s)`, `s ∈ {0,4,5,6}`;
  `γ(X₀,X₃)X₇ + δ(X₀,X₃)`; `γ(X₀,X₁)X₇ + δ(X₀,X₁)`), `false_of_factorS17`.
* Named steps (statements only):
  - `Thm64U`: case (U) gives `X₇ − y*` (Proposition 45.2 (2); in `A_s` and `(123, 123)` Propositions
    58.1, 58.2; in `B_s` Proposition 64.2; Lemma 45.1);
  - `Thm64L`: case (L) reduces to the hypotheses of Lemma 56.3 or Theorem 63.1, or gives the
    level-one factor of Proposition 64.3 (Lemma 56.1, Lemma 64.1, the nine equations of Lemma 56.2,
    Lemma 56.5, Proposition 58.2 for the level-one supports, Proposition 64.4 for the `κ`-branch,
    whose conclusion `κ ≡ 0` is the hypothesis of Theorem 63.1).
* **`s1_7_of`** (characteristic zero): `Thm55Excl`, `Thm64U`, `Thm64L`, `Lemma56_3g`, `Thm63_1` give
  `S1_7`. The dichotomy (U)/(L) is `firstPair_UL`; for `Z_lo = {1,2,3,4}`, `{1,2,3,6}` it rests on
  `Thm55Excl` (the classes `(1234, 1234)`, `(1236, 1236)`; exact over `ℚ`).

Not claimed: the named steps.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-- The factors of Theorem 64.5. -/
def FactorS17 (R : MvPolynomial (Fin 8) K) : Prop :=
  LinFactor R ∅ ∨ (∃ s ∈ ({0, 4, 5, 6} : Finset (Fin 8)), LinFactor R {s}) ∨
    LinFactor R {0, 3} ∨ LinFactor R {0, 1}

theorem false_of_factorS17 {R : MvPolynomial (Fin 8) K} (h : FactorS17 R) (hirr : Irreducible R)
    (hfull : R.vars = Finset.univ) : False := by
  rcases h with h | ⟨s, hs, h⟩ | h | h
  · exact false_of_linFactor (by decide) (w := 0) (by decide) (by decide) h hirr hfull
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    all_goals first
      | exact false_of_linFactor (by decide) (w := 2) (by decide) (by decide) h hirr hfull
  · exact false_of_linFactor (by decide) (w := 2) (by decide) (by decide) h hirr hfull
  · exact false_of_linFactor (by decide) (w := 2) (by decide) (by decide) h hirr hfull

/-- **Theorem 64.5, case (U)**: `X₇ − y*` divides `R` (Proposition 45.2 (2); Propositions 58.1, 58.2
in `A_s` and `(123, 123)`; Proposition 64.2 in `B_s`; Lemma 45.1). -/
def Thm64U : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E → E.E4 →
  UpTriv R E → LinFactor R ∅

/-- **Theorem 64.5, case (L)** (Theorem 58.3 (L), Lemma 64.1, Propositions 58.2, 64.3, 64.4): the
hypotheses of Lemma 56.3, or of Theorem 63.1 for a slot `s`, or the factor `γ(X₀,X₃)X₇ + δ(X₀,X₃)`
or its mirror `γ(X₀,X₁)X₇ + δ(X₀,X₁)`. -/
def Thm64L : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E → E.E4 →
  LowLin R E →
  L563Hyp R E ∨ (∃ s ∈ ({4, 5, 6} : Finset (Fin 8)), T631Hyp R E s) ∨
    LinFactor R {0, 3} ∨ LinFactor R {0, 1}

/-- **O2F-82 (assembly).** `S1_7` from the named steps; the first pair dichotomy is `firstPair_UL`. -/
theorem s1_7_of [CharZero K] (h55 : Thm55Excl (K := K)) (hU : Thm64U (K := K))
    (hL : Thm64L (K := K)) (h563 : Lemma56_3g (K := K)) (h631 : Thm63_1 (K := K)) :
    S1_7 (K := K) := by
  intro R hR hI hv hG h1 hC E hD hZU hZL
  have hS : S16Setting R E := ⟨hR, hI, hv, hG, h1, hC, hD, hZU⟩
  suffices hF : FactorS17 R from false_of_factorS17 hF hI hv
  rcases firstPair_UL h55 hR hG h1.1 hC E hD hZU with hUp | hLow
  · exact Or.inl (hU R E hS hZL hUp)
  · rcases hL R E hS hZL hLow with h | ⟨s, hs, h⟩ | h | h
    · exact Or.inr (Or.inl ⟨0, by decide, linFactor_of_l563 h563 hS h⟩)
    · exact Or.inr (Or.inl ⟨s, by simp at hs ⊢; tauto, linFactor_of_t631 h631 hS hs h⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

end

end IntegrableSystems.CubeType.O2ConjS1
