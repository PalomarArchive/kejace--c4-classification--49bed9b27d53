module

public import IntegrableSystems.Classification.CubeTypeO2ConjS
public import IntegrableSystems.Classification.CubeTypeO2PairTower
public import IntegrableSystems.Classification.CubeTypeCornerReversal

/-!
# S1 (`ConjS1`): definitions (O2F-60)

Statement-only definitions for the S1 tickets O2F-60 ... O2F-87 of
`docs/formalization/o2-conjS-tickets.md` §7.1: the transverse gradient `lgrad` on `Λ̃`, `OrderOne`,
the sub-cases `SubA`, `SubB`, `SubC` of Proposition 24.2, the exit data `ExitData` of sub-case (B),
the normal form `bRule` of a (B) blow-up rule (§40) and the cleared pair identity `PairCons`.

Not claimed: any theorem about these definitions.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable

noncomputable section

variable {K : Type*} [Field K]

/-- `∂_v R` on `Λ̃`, in the level variables `(a₀, a₁, a₂, y)`
(§24: `G = (lgrad R 1, lgrad R 2)`, `H = (lgrad R 4, lgrad R 5)`). -/
def lgrad (R : MvPolynomial (Fin 8) K) (v : Fin 8) : MvPolynomial (Fin 4) K :=
  rename levelMap (pderiv v R)

/-- Order exactly one along `Λ̃` (hypothesis of S1). -/
def OrderOne (R : MvPolynomial (Fin 8) K) : Prop := TypeAlpha R ∧ ¬ InW2 R

/-- `y`-free part of `lgrad R v` (`lgrad` is affine in `y = X 3`). -/
def lg0 (R : MvPolynomial (Fin 8) K) (v : Fin 8) : MvPolynomial (Fin 4) K :=
  aeval (Function.update X 3 0) (lgrad R v)

/-- `y`-coefficient of `lgrad R v`. -/
def lg1 (R : MvPolynomial (Fin 8) K) (v : Fin 8) : MvPolynomial (Fin 4) K :=
  pderiv 3 (lgrad R v)

/-- Sub-case (C) of Prop 24.2: `H ≡ 0`. -/
def SubC (R : MvPolynomial (Fin 8) K) : Prop := lgrad R 4 = 0 ∧ lgrad R 5 = 0

/-- Fixed exit: `ℓ_y = N(a, y)·λ(a)`, i.e. the `2 × 4` matrix of `y`-coefficients of
`(G₁, G₂, H₄, H₅)` has rank `≤ 1` (the exit `∞` is allowed). -/
def FixedExit (R : MvPolynomial (Fin 8) K) : Prop :=
  ∀ v ∈ ({1, 2, 4, 5} : Finset (Fin 8)), ∀ w ∈ ({1, 2, 4, 5} : Finset (Fin 8)),
    lg0 R v * lg1 R w = lg1 R v * lg0 R w

/-- Sub-case (B). -/
def SubB (R : MvPolynomial (Fin 8) K) : Prop := FixedExit R ∧ ¬ SubC R

/-- Sub-case (A). -/
def SubA (R : MvPolynomial (Fin 8) K) : Prop := ¬ FixedExit R ∧ ¬ SubC R

/-- Sub-case (B) data (§§24, 40): `lgrad R v = (y·eD + eN)·λ_v` with `eN, eD` coprime;
exit `e = −eN/eD`. -/
structure ExitData (R : MvPolynomial (Fin 8) K) where
  eN : MvPolynomial (Fin 3) K
  eD : MvPolynomial (Fin 3) K
  lam : Fin 8 → MvPolynomial (Fin 3) K
  cop : IsRelPrime eN eD
  grad : ∀ v, lgrad R v =
    (X 3 * rename Fin.castSucc eD + rename Fin.castSucc eN) * rename Fin.castSucc (lam v)

/-- The exit as an element of `K(a₀, a₁, a₂)`. -/
noncomputable def ExitData.exit {R : MvPolynomial (Fin 8) K} (E : ExitData R) :
    FractionRing (MvPolynomial (Fin 3) K) :=
  -(algebraMap _ _ E.eN / algebraMap _ _ E.eD)

/-- The upper level point `a′ = (a₁, a₂, e(a))` in `K(a)`. -/
noncomputable def ExitData.upPt {R : MvPolynomial (Fin 8) K} (E : ExitData R) :
    Fin 3 → FractionRing (MvPolynomial (Fin 3) K) :=
  ![algebraMap _ _ (X 1 : MvPolynomial (Fin 3) K), algebraMap _ _ (X 2 : MvPolynomial (Fin 3) K),
    E.exit]

/-- Zero patterns (§49): `Z_lo = {v : λ_v ≡ 0}`. -/
def ExitData.ZLo {R : MvPolynomial (Fin 8) K} (E : ExitData R) (v : Fin 8) : Prop := E.lam v = 0

/-- Zero patterns (§49): `Z_up = {v : λ_v(a′) = 0}`. -/
def ExitData.ZUp {R : MvPolynomial (Fin 8) K} (E : ExitData R) (v : Fin 8) : Prop :=
  aeval E.upPt (E.lam v) = 0

/-- "For generic `a ∈ K³`". -/
def Generic3 (p : (Fin 3 → K) → Prop) : Prop :=
  ∃ g : MvPolynomial (Fin 3) K, g ≠ 0 ∧ ∀ a, eval a g ≠ 0 → p a

/-- Six coefficients of `λ` from `(λ₁, λ₂, λ₄, λ₅)`: `λ₃ = −λ₁ − λ₂`, `λ₆ = −λ₄ − λ₅`
(index `v − 1`). -/
def lam6 (l : Fin 4 → K) : Fin 6 → K := ![l 0, l 1, -l 0 - l 1, l 2, l 3, -l 2 - l 3]

/-- The §40 normal form of a (B) blow-up rule, coefficients `(λ, ε, κ)` (11 numbers):
`Z·λ(Δ;Δ′) − ε₁(λ₁+λ₂)Δ₁Δ₂ − ε₂(λ₄+λ₅)Δ′₁Δ′₂ + K(Δ;Δ′)`. -/
def bRule (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) : MvPolynomial (Fin 8) K :=
  let D1 := X 1 - X 3; let D2 := X 2 - X 3; let E1 := X 4 - X 6; let E2 := X 5 - X 6
  (X 7 - C (e 0) * X 0 - C (e 1) * X 3 - C (e 2) * X 6) *
      (C (l 0) * D1 + C (l 1) * D2 + C (l 2) * E1 + C (l 3) * E2)
    - C (e 1 * (l 0 + l 1)) * D1 * D2 - C (e 2 * (l 2 + l 3)) * E1 * E2
    + C (κ 0 0) * D1 * E1 + C (κ 0 1) * D1 * E2 + C (κ 1 0) * D2 * E1 + C (κ 1 1) * D2 * E2

/-- The vertex table of a rule over `K`. -/
def tab (P : MvPolynomial (Fin 8) K) : Finset (Fin 8) → K := fun S ↦ eval (boolVec S) P

/-- Consistent pair in cleared form ("the four tops agree, cleared form", §§40, 48, 55). -/
def PairCons (Plo Pup : MvPolynomial (Fin 8) K) : Prop :=
  ∀ j, crossPolyV2 (tab Plo) (tab Pup) 0 j = 0

end

end IntegrableSystems.CubeType.O2ConjS1
