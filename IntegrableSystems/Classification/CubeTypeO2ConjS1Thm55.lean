module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Defs

/-!
# Lemma 55.0 (O2F-75, part)

Jet tower `docs/conjectures/o2-jet-tower.md` §55. The four linear forms `λ_c` on the ten variables
`ξ₁..ξ₄, ξ₁₂, ξ₁₃, ξ₁₄, ξ₂₃, ξ₂₄, ξ₃₄` (indices `0..9`) of the first pair, as coefficient vectors
`cubeForm l c` for the cubes `c = 0, 1, 2, 3 = 123, 124, 134, 234` (`lam6 l = (λ₁, …, λ₆)`):

* `lemma55_0_pair`: if `(λ₄, λ₅) ≠ 0`, two distinct forms are linearly independent (not proportional);
* `lemma55_0_triple`: if `(λ₄, λ₅) ≠ 0`, three forms are dependent only for `{123, 124, 134}` with
  `λ₁ = λ₆ = 0`, and for `{124, 134, 234}` with `λ₃ = λ₄ = 0` (the other two triples are independent).

Not claimed: Theorem 55.1 (the named Prop `Thm55_1` stays open): the bridge from `PairCons` to the
regularity statements along the `H_c` is not formalised here.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1
open MvPolynomial
variable {K : Type*} [Field K]

/-- The coefficient vector of `λ_c` (cube `c`) on the ten variables. -/
def cubeForm (l : Fin 4 → K) : Fin 4 → Fin 10 → K := fun c =>
  match c with
  | 0 => ![lam6 l 0, lam6 l 1, lam6 l 2, 0, lam6 l 3, lam6 l 4, 0, lam6 l 5, 0, 0]
  | 1 => ![lam6 l 0, lam6 l 1, 0, lam6 l 2, lam6 l 3, 0, lam6 l 4, 0, lam6 l 5, 0]
  | 2 => ![lam6 l 0, 0, lam6 l 1, lam6 l 2, 0, lam6 l 3, lam6 l 4, 0, 0, lam6 l 5]
  | 3 => ![0, lam6 l 0, lam6 l 1, lam6 l 2, 0, 0, 0, lam6 l 3, lam6 l 4, lam6 l 5]

theorem lemma55_0_pair {l : Fin 4 → K} (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) {c c' : Fin 4} (h : c ≠ c')
    {a b : K} (hab : a • cubeForm l c + b • cubeForm l c' = 0) : a = 0 ∧ b = 0 := by
  have e := fun x => congrFun hab x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
  have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  fin_cases c <;> fin_cases c' <;> simp [cubeForm, lam6] at h e4 e5 e6 e7 e8 e9 e0 e1 e2 e3 ⊢ <;> grind

theorem lemma55_0_triple {l : Fin 4 → K} (hl : l 2 ≠ 0 ∨ l 3 ≠ 0) {a b d : K}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    (a • cubeForm l 0 + b • cubeForm l 1 + d • cubeForm l 2 = 0 → lam6 l 0 = 0 ∧ lam6 l 5 = 0) ∧
    (a • cubeForm l 0 + b • cubeForm l 1 + d • cubeForm l 3 ≠ 0) ∧
    (a • cubeForm l 0 + b • cubeForm l 2 + d • cubeForm l 3 ≠ 0) ∧
    (a • cubeForm l 1 + b • cubeForm l 2 + d • cubeForm l 3 = 0 → lam6 l 2 = 0 ∧ lam6 l 3 = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have e := fun x => congrFun h x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
    have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
    simp [cubeForm, lam6] at e4 e5 e6 e7 e8 e9 e0 e1 e2 e3
    try simp [lam6]
    grind

end IntegrableSystems.CubeType.O2ConjS1
