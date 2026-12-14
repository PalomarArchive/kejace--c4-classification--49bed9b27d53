module

public import IntegrableSystems.Classification.CubeTypeO2ConjS1Defs

/-!
# S1.8 (`Z_up = {1, …, 6}`): forms, upper Taylor data and the normal-form Props (O2F-83)

Statement-only skeleton of `docs/formalization/o2-conjS-S18-tickets.md` §§1–2 (second planning pass of
O2F-83 … O2F-86). Jet tower `docs/conjectures/o2-jet-tower.md` §§59, 65, 86, 87.

* The forms of the pairs of S1.8 in the eight slots: `lamF` (`λ(Δ; Δ′)`), `bil` (a bilinear form
  `K(Δ; Δ′)`), `aForm` (`𝒜_b` of Lemma 59.1 with `E_w = 0`), `c0Z` (`C₀`, Remark 47.1 / Prop 65.4),
  `u3Form` (`U₃^b`, §65, Möbius exit).
* `PolarCons`: the cleared first pair at `Z_up` (next `ε`-coefficient, upper 2-jet without `X₇`).
* `TypeL`: the lower rule is `λ·ℓ` with `ℓ` linear (case (L)).
* The exit `ψ = −(m₂ + m₃u)/(m₀ + m₁u)` (`psiV`, `dpsi`, `mobDet`, `ExitData.IsPsi`), the scaled gradient
  vectors `lamAt`, `muAt`, the Taylor components `jet`, and the setting `S18Setting`.
* Named Props (open): `Lemma65_1a`, `Lemma65_1b`, `LowNF`, `UpNF`, `KpZero`, `UpNF2c`, `UpNF2m`,
  `FirstPairBridge`, `SecondPairBridge`.

Not claimed: any of these propositions.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS1

open MvPolynomial O2MainConditional O2LevelIdeal O2ConjS O2PairTable O2PairTower

noncomputable section

variable {K : Type*} [Field K]

/-! ## Forms in the eight slots -/

/-- A linear form `c₁Δ₁ + c₂Δ₂` in the level-one differences `Δ = (X₁ − X₃, X₂ − X₃)`. -/
def linD (c : Fin 2 → K) : MvPolynomial (Fin 8) K := C (c 0) * (X 1 - X 3) + C (c 1) * (X 2 - X 3)

/-- `λ(Δ; Δ′) = λ₁Δ₁ + λ₂Δ₂ + λ₄Δ′₁ + λ₅Δ′₂` (`Δ′ = (X₄ − X₆, X₅ − X₆)`); the same body as `lamForm`
of O2F-77. -/
def lamF (l : Fin 4 → K) : MvPolynomial (Fin 8) K :=
  C (l 0) * (X 1 - X 3) + C (l 1) * (X 2 - X 3) + C (l 2) * (X 4 - X 6) + C (l 3) * (X 5 - X 6)

/-- The bilinear form `K(Δ; Δ′) = Σ κ_{ij} Δ_i Δ′_j` (the `κ` part of `bRule`). -/
def bil (κ : Fin 2 → Fin 2 → K) : MvPolynomial (Fin 8) K :=
  (X 4 - X 6) * linD (fun i ↦ κ i 0) + (X 5 - X 6) * linD (fun i ↦ κ i 1)

/-- `𝒜_b = ω·μ(Δ; Δ′) + (μ₄ + μ₅)Δ′₁Δ′₂ + J(Δ; Δ′)`, `ω = X₆ − p·X₀` (Lemma 59.1 (2) with
`E_u = p`, `E_w = 0`, Lemma 65.1). Multiaffine. -/
def aForm (m : Fin 4 → K) (p : K) (J : Fin 2 → Fin 2 → K) : MvPolynomial (Fin 8) K :=
  (X 6 - C p * X 0) * lamF m + C (m 2 + m 3) * (X 4 - X 6) * (X 5 - X 6) + bil J

/-- `C₀ = Σ_i K̃_{i1}Δ_i·X₅(X₄ − X₆) + K̃_{i2}Δ_i·X₄(X₅ − X₆)` (Remark 47.1, proof of Proposition 65.4);
the same body and convention as `c0Form` of O2F-77 (`CubeTypeO2ConjS1Pair2`, not yet committed):
replace `c0Z` by `c0Form` once that module lands. -/
def c0Z (κt : Fin 2 → Fin 2 → K) : MvPolynomial (Fin 8) K :=
  (C (κt 0 0) * (X 1 - X 3) + C (κt 1 0) * (X 2 - X 3)) * (X 5 * (X 4 - X 6)) +
    (C (κt 0 1) * (X 1 - X 3) + C (κt 1 1) * (X 2 - X 3)) * (X 4 * (X 5 - X 6))

/-- `U₃^b = ω·(p₂μ₃Δ₁Δ₂ + K̇(Δ; Δ′)) + Δ₁Δ₂·α(Δ′) + Δ′₁Δ′₂·K̇(Δ; u)`, `ω = X₆ − p₁X₀`, `μ₃ = −μ₁ − μ₂`
(§65, the next pair for a Möbius exit), with `α_j = −p₂(J₁ⱼ + J₂ⱼ)`: this value is forced, because
`(X₇ − p₂X₃)·aForm m p₁ J + u3Form p₁ p₂ m J Kd` (the 3-jet of `P`) must be multiaffine (checked with
`sympy`, `scripts/cas/o2-conjS1/s18/`; the paper keeps `α` free). -/
def u3Form (p₁ p₂ : K) (m : Fin 4 → K) (J Kd : Fin 2 → Fin 2 → K) : MvPolynomial (Fin 8) K :=
  (X 6 - C p₁ * X 0) * (C (p₂ * (-m 0 - m 1)) * (X 1 - X 3) * (X 2 - X 3) + bil Kd)
    + (X 1 - X 3) * (X 2 - X 3) *
      (C (-(p₂ * (J 0 0 + J 1 0))) * (X 4 - X 6) + C (-(p₂ * (J 0 1 + J 1 1))) * (X 5 - X 6))
    + (X 4 - X 6) * (X 5 - X 6) * linD (fun i ↦ Kd i 0 + Kd i 1)

/-! ## Pair identities -/

/-- **The first pair at `Z_up`, cleared** (next `ε`-coefficient of the pair tower when the upper
2-jet `U0` has no `X₇`): `B(L; U0)_0·A(L; U1)_j = B(L; U0)_j·A(L; U1)_0`. Only the `X₇`-slope of `U1`
enters. -/
def PolarCons (Plo U0 U1 : MvPolynomial (Fin 8) K) : Prop :=
  ∀ j, upperBV2 (tab Plo) (tab U0) 0 * upperAV2 (tab Plo) (tab U1) j -
    upperBV2 (tab Plo) (tab U0) j * upperAV2 (tab Plo) (tab U1) 0 = 0

/-- Case (L): `λ` divides the lower rule, `bRule = λ·ℓ` with `ℓ` linear. -/
def TypeL (l : Fin 4 → K) (e : Fin 3 → K) (κ : Fin 2 → Fin 2 → K) : Prop :=
  ∃ ℓ : MvPolynomial (Fin 8) K, ℓ.totalDegree ≤ 1 ∧ bRule l e κ = lamF l * ℓ

/-! ## The exit `ψ(a₁)` -/

/-- `ψ(u) = −(m₂ + m₃u)/(m₀ + m₁u)`, i.e. `N(u, y) = (m₀ + m₁u)y + (m₂ + m₃u)`. -/
def psiV (m : Fin 4 → K) (u : K) : K := -(m 2 + m 3 * u) / (m 0 + m 1 * u)

/-- `ψ′(u)`. -/
def dpsi (m : Fin 4 → K) (u : K) : K := (m 1 * m 2 - m 0 * m 3) / (m 0 + m 1 * u) ^ 2

/-- `ψ` is a Möbius map iff `mobDet m ≠ 0`, constant iff `mobDet m = 0`. -/
def mobDet (m : Fin 4 → K) : K := m 0 * m 3 - m 1 * m 2

/-- `N(a₀, a₂) = (m₀ + m₁a₀)a₂ + (m₂ + m₃a₀)` in `K[a₀, a₁, a₂]`. -/
def nPoly (m : Fin 4 → K) : MvPolynomial (Fin 3) K :=
  (C (m 0) + C (m 1) * X 0) * X 2 + (C (m 2) + C (m 3) * X 0)

variable {R : MvPolynomial (Fin 8) K}

/-- Lemma 65.1 (1): the exit is `ψ(a₁)`, `(eD, eN) = c·(m₀ + m₁a₁, m₂ + m₃a₁)`. -/
def ExitData.IsPsi (E : ExitData R) (m : Fin 4 → K) : Prop :=
  (m 0 ≠ 0 ∨ m 1 ≠ 0) ∧ ∃ c : K, c ≠ 0 ∧ E.eD = C c * (C (m 0) + C (m 1) * X 1) ∧
    E.eN = C c * (C (m 2) + C (m 3) * X 1)

/-- The `X₇`-coefficient vector of the lower 2-jet at a level point: `eD(a)·(λ₁, λ₂, λ₄, λ₅)(a)`. -/
def ExitData.lamAt (E : ExitData R) (a : Fin 3 → K) : Fin 4 → K :=
  fun i ↦ eval a E.eD * eval a (E.lam (![1, 2, 4, 5] i))

/-- `μ_b = eD(b)·∂λ/∂a₂(b)` (Lemma 59.1 (2), scaled as `lamAt`). -/
def ExitData.muAt (E : ExitData R) (b : Fin 3 → K) : Fin 4 → K :=
  fun i ↦ eval b E.eD * eval b (pderiv 2 (E.lam (![1, 2, 4, 5] i)))

/-- The upper point `a′ = (a₁, a₂, ψ(a₁))`. -/
def upPt3 (m : Fin 4 → K) (a : Fin 3 → K) : Fin 3 → K := ![a 1, a 2, psiV m (a 1)]

/-- The homogeneous component of degree `k` of `R` at the level point `(b₀; b₁³; b₂³; t)`. -/
def jet (R : MvPolynomial (Fin 8) K) (b : Fin 3 → K) (t : K) (k : ℕ) : MvPolynomial (Fin 8) K :=
  homogeneousComponent k (trAt (loPt (b 0) (b 1) (b 2) t) R)

/-- The setting of S1.8 (Corollary 87.6) with the exit `ψ` of Lemma 65.1. -/
structure S18Setting (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K) : Prop where
  ma : PolyMA R
  irr : Irreducible R
  full : R.vars = Finset.univ
  ga : GenericAgree (evalP R)
  ord : OrderOne R
  notC : ¬ SubC R
  eD : E.eD ≠ 0
  zup : ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v
  psi : E.IsPsi m

/-! ## Named Props (O2F-83a … O2F-83j) -/

/-- **O2F-83b. Lemma 59.1 (1) + Lemma 65.1 (1)**: the exit is `ψ(a₁)`, Möbius or constant. -/
def Lemma65_1a : Prop := ∀ R : MvPolynomial (Fin 8) K, PolyMA R → Irreducible R →
  R.vars = Finset.univ → GenericAgree (evalP R) → OrderOne R → ¬ SubC R → ∀ E : ExitData R,
  E.eD ≠ 0 → (∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.ZUp v) → ∃ m, E.IsPsi m

/-- **O2F-83c. Lemma 65.1 (2)**: `λ_v = N(a₀, a₂)·w_v` for `v = 1, …, 6` (`v = 0, 7` are not in
`Z_up`); for a Möbius `ψ`, `w_v` depends on `a₂` only (`v ≤ 3`) resp. `a₁` only (`v ≥ 4`), of degree
`≤ 2`; for a constant `ψ`, `w_v` (`v ≥ 4`) is free of `a₂` (`h′` depends on `a₀, a₁`). -/
def Lemma65_1b : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → ∃ w : Fin 8 → MvPolynomial (Fin 3) K,
    (∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)), E.lam v = nPoly m * w v) ∧
    (mobDet m ≠ 0 →
      (∀ v ∈ ({1, 2, 3} : Finset (Fin 8)), (w v).vars ⊆ {2} ∧ (w v).degreeOf 2 ≤ 2) ∧
      (∀ v ∈ ({4, 5, 6} : Finset (Fin 8)), (w v).vars ⊆ {1} ∧ (w v).degreeOf 1 ≤ 2)) ∧
    (mobDet m = 0 → ∀ v ∈ ({4, 5, 6} : Finset (Fin 8)), (w v).vars ⊆ {0, 1})

/-- **O2F-83d. The lower 2-jet** (O2F-70 specialised by Lemma 65.1): `bRule (lamAt a) (0, ψ′(a₁), 0) κ`. -/
def LowNF : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → ∀ a : Fin 3 → K, m 0 + m 1 * a 1 ≠ 0 →
    ∃ κ, jet R a (psiV m (a 1)) 2 = bRule (E.lamAt a) ![0, dpsi m (a 1), 0] κ

/-- **O2F-83e. Lemma 59.1 (2)**: at `b ∈ Ψ` (`b₂ = ψ(b₀)`) and `T = ψ(b₁)` the upper 2-jet is a
bilinear form `K′` and the `X₇`-slope of the 3-jet is `𝒜_b = aForm (muAt b) (ψ′(b₀)) J`. -/
def UpNF : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → ∀ b : Fin 3 → K, m 0 + m 1 * b 0 ≠ 0 → m 0 + m 1 * b 1 ≠ 0 →
    b 2 = psiV m (b 0) → ∃ κ' J, jet R b (psiV m (b 1)) 2 = bil κ' ∧
      pderiv 7 (jet R b (psiV m (b 1)) 3) = aForm (E.muAt b) (dpsi m (b 0)) J

/-- `K′ = 0`: the upper 2-jet vanishes at the generic upper point. -/
def KpZero (R : MvPolynomial (Fin 8) K) (m : Fin 4 → K) : Prop :=
  Generic3 (fun a ↦ jet R (upPt3 m a) (psiV m (a 2)) 2 = 0)

/-- **O2F-83f. The upper 3-jet for a constant exit and `K′ = 0`** (§65 Consequences, Remark 47.1). -/
def UpNF2c : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m = 0 → KpZero R m → ∀ b : Fin 3 → K, m 0 ≠ 0 → b 2 = psiV m (b 0) →
    jet R b (psiV m (b 1)) 2 = 0 →
      ∃ J β, jet R b (psiV m (b 1)) 3 = X 7 * aForm (E.muAt b) 0 J + c0Z β

/-- **O2F-83g. The upper 3-jet for a Möbius exit and `K′ = 0`** (§65, the next pair for a Möbius `ψ`). -/
def UpNF2m : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → mobDet m ≠ 0 → KpZero R m → ∀ b : Fin 3 → K, m 0 + m 1 * b 0 ≠ 0 →
    m 0 + m 1 * b 1 ≠ 0 → b 2 = psiV m (b 0) → jet R b (psiV m (b 1)) 2 = 0 →
      ∃ J Kd, jet R b (psiV m (b 1)) 3 =
        (X 7 - C (dpsi m (b 1)) * X 3) * aForm (E.muAt b) (dpsi m (b 0)) J +
          u3Form (dpsi m (b 0)) (dpsi m (b 1)) (E.muAt b) J Kd

/-- **O2F-83h. Bridge, first pair**: GA gives the cleared first pair of the jets at generic `a`. -/
def FirstPairBridge : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → Generic3 (fun a ↦
    PolarCons (jet R a (psiV m (a 1)) 2) (jet R (upPt3 m a) (psiV m (a 2)) 2)
      (jet R (upPt3 m a) (psiV m (a 2)) 3))

/-- **O2F-83i. Bridge, second pair** (`K′ = 0`): the leading pair (degrees 2, 3) is consistent. -/
def SecondPairBridge : Prop := ∀ (R : MvPolynomial (Fin 8) K) (E : ExitData R) (m : Fin 4 → K),
  S18Setting R E m → KpZero R m → Generic3 (fun a ↦
    PairCons (jet R a (psiV m (a 1)) 2) (jet R (upPt3 m a) (psiV m (a 2)) 3))

end

end IntegrableSystems.CubeType.O2ConjS1
