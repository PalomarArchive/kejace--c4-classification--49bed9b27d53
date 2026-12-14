module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1S16

/-!
# S1.6: the singular sub-branches of Propositions 63.2, 63.3 (named Props; lane L58 / L59)

Jet tower `docs/conjectures/o2-jet-tower.md` §§57, 63.

Both Props are stated off the regular conclusions of Theorem 57.1 (L): `¬ L563Hyp` and
`¬ T631Hyp s` for `s ∈ {4, 5, 6}`. In this situation the generic point satisfies the raw escape
equations of the singular face (`esc_of_not_regular`, module `CubeTypeO2ConjS1S16LE`).

* `Prop63_2Sing` (Proposition 63.2): the classes of (σ1), (σ3), `(1, 1236)`, `(16, 1236)` give a factor
  `γ(X₁)X₇ + δ(X₁)`, and `(3, 1234)`, `(34, 1234)` a factor `γ(X₃)X₇ + δ(X₃)`.
* `Prop63_3Sing` (Proposition 63.3, corrected): the classes `(34, 34)` and `(16, 16)` give a factor
  `γ(X₀,X₃,X₄)X₇ + δ(…)`, resp. `γ(X₀,X₁,X₆)X₇ + δ(…)`. (The classes `(4, 34)`, `(6, 16)` are exact and
  proved in `CubeTypeO2ConjS1S16LE`.)

Not claimed: the Props.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-- **Proposition 63.2**, case (L), off the regular conclusions. -/
def Prop63_2Sing : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  LowLin R E → ¬ L563Hyp R E → (∀ s ∈ ({4, 5, 6} : Finset (Fin 8)), ¬ T631Hyp R E s) →
  ((E.ZUpEq {1, 2, 3, 6} ∧ (E.ZLoEq {1} ∨ E.ZLoEq {1, 6}) → LinFactor R {1}) ∧
    (E.ZUpEq {1, 2, 3, 4} ∧ (E.ZLoEq {3} ∨ E.ZLoEq {3, 4}) → LinFactor R {3}))

/-- **Proposition 63.3** (corrected form), case (L), off the regular conclusions. -/
def Prop63_3Sing : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R), S16Setting R E →
  LowLin R E → ¬ L563Hyp R E → (∀ s ∈ ({4, 5, 6} : Finset (Fin 8)), ¬ T631Hyp R E s) →
  ((E.ZUpEq {3, 4} ∧ E.ZLoEq {3, 4} → LinFactor R {0, 3, 4}) ∧
    (E.ZUpEq {1, 6} ∧ E.ZLoEq {1, 6} → LinFactor R {0, 1, 6}))

end

end IntegrableSystems.CubeType.O2ConjS1
