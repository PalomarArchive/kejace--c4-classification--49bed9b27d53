module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Pair

/-!
# S1 sub-case (B): linear lower rules (O2F-80), statements

Jet tower `docs/conjectures/o2-jet-tower.md` §56 (Lemmas 56.1, 56.3, 56.4, Theorem 56.6) and §63
(Theorem 63.1). This module only fixes the exact statements as named Props (no proof yet), on the
exit data and the Hessian normal form of `CubeTypeO2ConjS1Pair` (O2F-70).

Split of the remaining work:
* `Lemma56_1`: pointwise algebra on `bRule` (a degree argument for `λ ∣ bRule`); then
  regularity of the quotient in `a` (a closedness argument). Sonnet-sized.
* `Lemma56_4`: polynomial algebra in three variables (12 monomials) plus the tensor-filtration step;
  uses `eq_zero_of_mem_levelIdeal_pow_three`-style order arguments. Sonnet/Opus.
* `Lemma56_3`: from `nw_decomp` (`γ·P = A·N + W`), `W` vanishes to order 3 along `L₇` (needs the
  jet of `P` at points of `Φ`, i.e. O2F-70 plus a Taylor argument for `A`) and `Lemma56_4`
  / O2F-72 give `W = 0`. Opus-sized.
* Theorem 56.6, 63.1 (statements not yet fixed; they need the Hessian hypothesis
  `R_a = λ_a(X₇ − φ′X_s)` with `κ` from that product): need the `ε²`-expansions of the lower and upper tops (the tower expansion of
  the pair), Lemma 56.2 (the nine equations), and the pole lemma `dvd_of_sum_mul_prod_eq`. Opus,
  XL; not started.

Not claimed: every proposition below.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-- The level-two-free linear form `λ(Δ; Δ′) = λ₁Δ₁ + λ₂Δ₂ + λ₄Δ′₁ + λ₅Δ′₂` of `bRule`. -/
def lamLin (l : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3) + C (l 2) * (X 4 - X 6) + C (l 3) * (X 5 - X 6)

/-- Lemma 56.1 (pointwise form): `λ ∣ bRule l e κ`, `λ ≠ 0`, gives `bRule = λ·ℓ` with
`ℓ = X₇ − ε₀X₀ − Σ c_v X_v`, `Σ_{v ≤ 3} c_v = ε₁`, `Σ_{v ≥ 4} c_v = ε₂`, `c₀ = c₇ = 0`. -/
def Lemma56_1 : Prop := ∀ (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K), l ≠ 0 →
  lamLin l ∣ bRule l e κ → ∃ c : Fin 8 → K, c 0 = 0 ∧ c 7 = 0 ∧
    c 1 + c 2 + c 3 = e 1 ∧ c 4 + c 5 + c 6 = e 2 ∧
    bRule l e κ = lamLin l * (X 7 - C (e 0) * X 0 - ∑ v, C (c v) * X v)

/-- Lemma 56.4 (one slot of degree 2, the polynomial part): `f` in the variables `X₀, X₁, X₂ =` slot `s`,
of degree `≤ 1` in `X₀, X₁` and `≤ 2` in `X₂`, in the square of the ideal of the diagonal, is a
multiple of `(X₀ − X₂)(X₁ − X₂)`, and none lies in its cube unless zero. -/
def Lemma56_4 : Prop := ∀ f : MvPolynomial (Fin 3) K, f.degreeOf 0 ≤ 1 → f.degreeOf 1 ≤ 1 →
  f.degreeOf 2 ≤ 2 →
  f ∈ (Ideal.span {X 0 - X 2, X 1 - X 2} : Ideal (MvPolynomial (Fin 3) K)) ^ 2 →
  (∃ c : K, f = C c * ((X 0 - X 2) * (X 1 - X 2))) ∧
  (f ∈ (Ideal.span {X 0 - X 2, X 1 - X 2} : Ideal (MvPolynomial (Fin 3) K)) ^ 3 → f = 0)

/-- Lemma 56.3 (lower rule trivial): if for generic `a` the Hessian at `(a, e(a))` is
`λ_a·(X₇ − ε₀X₀)` (`ε₁ = ε₂ = 0`, `κ = 0`), then `γ(X₀)X₇ + δ(X₀)` divides `R`, with `(γ, δ) ≠ 0`
polynomials in `X₀` alone. -/
def Lemma56_3 : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R →
  R.vars = Finset.univ → GenericAgree (evalP R) → OrderOne R →
  ∀ E : ExitData R, E.eD ≠ 0 →
  Generic3 (fun a : Fin 3 → K ↦ E.exitGrad a 1 = 0 ∧ E.exitGrad a 2 = 0 ∧
    homogeneousComponent 2 (trAt (loPt (a 0) (a 1) (a 2) (E.exitAt a)) R) =
      bRule (fun i ↦ E.lamPt a (![1, 2, 4, 5] i)) (E.exitGrad a) 0) →
  ∃ γ δ : MvPolynomial (Fin 8) K, (∀ v, v ≠ 0 → v ∉ γ.vars ∧ v ∉ δ.vars) ∧ (γ ≠ 0 ∨ δ ≠ 0) ∧
    (γ * X 7 + δ) ∣ R

end

end IntegrableSystems.CubeType.O2ConjS1
