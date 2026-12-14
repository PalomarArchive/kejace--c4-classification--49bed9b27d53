module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1
public import IntegrableSystems.Classification.CubeTypeO2ConjS1ExitIndepPar

/-!
# S1 sub-case (A): Lemma 14.1 and Theorem 40 as named Props (tickets O2F-67, O2F-69)

Jet tower `docs/conjectures/o2-jet-tower.md` §14.3 (Lemma 14.1), §§24, 39, 40; gap note
`docs/conjectures/o2-conjS-gaps.md` §§1, 4.

Statement-only. The exit independence that Lemma 14.1 assumed in the paper is now a theorem at every
level point in sub-case (A) (`exitsIndep`, O2F-68), so it is not a hypothesis below.

* `Lemma14_1` (O2F-67): rigid exit on `{X₁ = X₂ = X₃}`. Route (not yet formalised): GA gives
  `crossPoly = 0`; its `ε⁶` coefficient along the data line is `crossAtExit` (O2F-66,
  `coeff_six_aeval_dataLine_crossPoly`); at the points `ξ` of `exitsIndep` the exit pairs are
  `λ_c(ξ)·(t_c, 1)`, so by multihomogeneity of `homog` the upper cross polynomial at
  `(a₁; a₂, a₂, a₂; t-triples)` vanishes for generic `(a, t)`, hence identically; the resulting
  `A(Y)B(Y′) = A(Y′)B(Y)` in independent triples gives `(γ X₇ + δ) ∣ R|_{Π₁}` by a gcd argument.
* `Thm40` (O2F-69, core): sub-case (A) with a nonzero upper pivot on `Π₁` is impossible.
* `PivotNormal` (O2F-69, normalisation): a common Möbius map makes the upper pivot on `Π₁` nonzero
  and keeps GA, irreducibility, full support, order one and sub-case (A) (Prop 24.2 (A), O2F-27).
* `s1NoA_of`: `PivotNormal → Thm40 → S1NoA`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS

noncomputable section

variable {K : Type*} [Field K]

/-- The restriction to `Π₁ = {X₁ = X₂ = X₃}`. -/
def piOne : Fin 8 → Fin 8 := ![0, 1, 1, 1, 4, 5, 6, 7]

/-- **Lemma 14.1** (rigid exit on `{X₁ = X₂ = X₃}`) [named, open]. -/
def Lemma14_1 : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
    GenericAgree (evalP R) → OrderOne R → SubA R → rename piOne (pderiv 7 R) ≠ 0 →
    ∃ γ δ : MvPolynomial (Fin 8) K, (∀ v ∈ γ.vars, v = 0 ∨ v = 1) ∧
      (∀ v ∈ δ.vars, v = 0 ∨ v = 1) ∧ (γ ≠ 0 ∨ δ ≠ 0) ∧ (γ * X 7 + δ) ∣ rename piOne R

/-- **Theorem 40** (sub-case (A) is empty), for a rule with nonzero upper pivot on `Π₁`
[named, open]. -/
def Thm40 : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
    GenericAgree (evalP R) → OrderOne R → SubA R → rename piOne (pderiv 7 R) ≠ 0 → False

/-- **Pivot normalisation** of Prop 24.2 (A) [named, open]. -/
def PivotNormal : Prop :=
  ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R → R.vars = Finset.univ →
    GenericAgree (evalP R) → OrderOne R → SubA R →
    ∃ R' : MvPolynomial (Fin 8) K, PolyMA R' ∧ Irreducible R' ∧ R'.vars = Finset.univ ∧
      GenericAgree (evalP R') ∧ OrderOne R' ∧ SubA R' ∧ rename piOne (pderiv 7 R') ≠ 0

/-- `S1NoA` from the pivot normalisation and Theorem 40. -/
theorem s1NoA_of (hN : PivotNormal (K := K)) (h40 : Thm40 (K := K)) : S1NoA (K := K) := by
  intro R hP hI hV hG hO hA
  obtain ⟨R', hP', hI', hV', hG', hO', hA', hp⟩ := hN R hP hI hV hG hO hA
  exact h40 R' hP' hI' hV' hG' hO' hA' hp

end

end IntegrableSystems.CubeType.O2ConjS1
