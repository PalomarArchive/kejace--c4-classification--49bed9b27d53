module

public import IntegrableSystems.Classification.CubeTypeO2ConjS
public import IntegrableSystems.Classification.CubeTypeO2PairTower
public import IntegrableSystems.Classification.CubeTypeO2ListLevelTwistCore
public import IntegrableSystems.Classification.CubeTypeReversalTransport
public import IntegrableSystems.Classification.CubeTypeU0DeclConverse
public import IntegrableSystems.Classification.CubeTypeDeclSound
public import IntegrableSystems.Classification.CubeTypeO2PoleLemmas

/-!
# Conjecture S, order two (`ConjS2`): definitions and named propositions

Ticket O2F-35 of `docs/formalization/o2-tickets.json`. Only definitions and named `Prop`s
(Lemma 18.3, Lemma 19.6, Theorem 15, Case J, Propositions 19.1, Theorems 16, 17, 110.2, 110.3,
Case Sigma); none is claimed here. Other lanes import this module and prove the statements.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2ConjS2

open Function Finset MvPolynomial
open IntegrableSystems.CubeType.O2Thm5Statement IntegrableSystems.CubeType.O2SepIrr
open IntegrableSystems.CubeType.O2MainConditional IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2ConjS IntegrableSystems.CubeType.O2PairTable
open IntegrableSystems.CubeType.O2PairTower IntegrableSystems.CubeType.O2Thm5Segre

noncomputable section

variable {K : Type*} [Field K]

/-- Root of the multi-affine `f` in `z₃` does not involve `z_k` (O2F-33). -/
def RootFree (f : MvPolynomial (Fin 4) K) (k : Fin 4) : Prop :=
  zs 3 f * pderiv k (pderiv 3 f) = pderiv 3 f * pderiv k (zs 3 f)

/-- The solved value of `P` in `X₇` depends on slot `s` (O2F-28, Lemma 23.1 item 3). -/
def SolvedDep (P : MvPolynomial (Fin 8) K) (s : Fin 8) : Prop :=
  pderiv s (pderiv 7 P) * (P - X 7 * pderiv 7 P) ≠ pderiv 7 P * pderiv s (P - X 7 * pderiv 7 P)

/-- `sBKP^γ` in normal form (O2F-32). -/
def fγ (γ : K × K × K × K) : MvPolynomial (Fin 4) K :=
  (X 1 * (C γ.2.2.1 * X 3 + C γ.2.2.2) - (C γ.1 * X 3 + C γ.2.1)) *
    (X 2 * (C γ.1 - C γ.2.2.1 * X 0) - (C γ.2.2.2 * X 0 - C γ.2.1))

def MA4 (f : MvPolynomial (Fin 4) K) : Prop := ∀ v, f.degreeOf v ≤ 1
def GoodRule (R : MvPolynomial (Fin 8) K) : Prop :=
  PolyMA R ∧ Irreducible R ∧ R.vars = Finset.univ ∧ GenericAgree (evalP R)
/-- Case Σ coordinates (§19): `F₁₁ = −f`, `F₁₂ = f + S₃`, `F₂₁ = f + S₁`, `F₂₂ = S₂`. -/
def sigF (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K) : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K :=
  ![![-f, f + S₃], ![f + S₁, S₂]]
def jF (f : MvPolynomial (Fin 4) K) : Fin 2 → Fin 2 → MvPolynomial (Fin 4) K := fun a b ↦ C (jT a b) * f
def tbl (P : MvPolynomial (Fin 8) K) : Finset (Fin 8) → K := fun S ↦ eval (boolVec S) P
def linL (k : Fin 3 → K) : MvPolynomial (Fin 4) K := X 3 + C (k 0) * X 0 + C (k 1) * X 1 + C (k 2) * X 2
/-- `b(z₂, z₃) = (p z₂ + q) z₃ + (r z₂ + s)`: the graph of a Möbius map, or of a constant. -/
def GraphB (b : MvPolynomial (Fin 4) K) : Prop :=
  ∃ p q r s : K, b = (C p * X 2 + C q) * X 3 + (C r * X 2 + C s) ∧
    (p * s - q * r ≠ 0 ∨ (p = 0 ∧ r = 0 ∧ q ≠ 0))
/-- `V_d` for an affine `β(x) = lam·x + τ` (d = 0, 1, 2 for directions 1, 2, 3). -/
def subV (lam τ : K) : Fin 3 → Fin 8 → MvPolynomial (Fin 8) K :=
  ![Function.update (Function.update (Function.update X 4 (C lam * X 2 + C τ)) 5
      (C lam * X 3 + C τ)) 7 (C lam * X 6 + C τ),
    Function.update (Function.update (Function.update X 4 (C lam * X 1 + C τ)) 6
      (C lam * X 3 + C τ)) 7 (C lam * X 5 + C τ),
    Function.update (Function.update (Function.update X 5 (C lam * X 1 + C τ)) 6
      (C lam * X 2 + C τ)) 7 (C lam * X 4 + C τ)]

/-- Lemma 18.3 [C-exact]. -/
def Lemma183 : Prop :=
  ∀ k m : Fin 3 → K, (k 1 ≠ 0 ∨ k 2 ≠ 0) →
    (∀ j, crossPolyV2 (tbl (w2Poly (jF (linL k)))) (tbl (w2Poly (jF (linL m)))) 0 j = 0) → m = 0
/-- Lemma 19.6. -/
def Lemma196 : Prop :=
  ∀ f : MvPolynomial (Fin 4) K, MA4 f → RootFree f 1 → RootFree f 2 → ¬ GoodRule (w2Poly (jF f))
/-- Theorem 15 off Lemma 19.6. -/
def Thm15 : Prop :=
  ∀ f : MvPolynomial (Fin 4) K, MA4 f → GoodRule (w2Poly (jF f)) → (¬ RootFree f 1 ∨ ¬ RootFree f 2) →
    ∃ c : K, c ≠ 0 ∧ ∃ γ : K × K × K × K, gdet γ ≠ 0 ∧ f = C c * fγ γ
def S2CaseJ : Prop :=
  ∀ f : MvPolynomial (Fin 4) K, MA4 f → GoodRule (w2Poly (jF f)) → IrrClass (w2Poly (jF f))
/-- Proposition 19.1 (1), after the normalisation `∂₃S_i ≠ 0` (Lemma 23.1 item 1). -/
def Prop191 : Prop :=
  ∀ f S₁ S₂ S₃ : MvPolynomial (Fin 4) K, MA4 f → MA4 S₁ → MA4 S₂ → MA4 S₃ →
    GoodRule (w2Poly (sigF f S₁ S₂ S₃)) →
    (S₁ ≠ 0 → pderiv 3 S₁ ≠ 0) → (S₂ ≠ 0 → pderiv 3 S₂ ≠ 0) → (S₃ ≠ 0 → pderiv 3 S₃ ≠ 0) →
    (S₁ ≠ 0 ∨ S₂ ≠ 0 ∨ S₃ ≠ 0) → ∃ b, GraphB b ∧ b ∣ S₁ ∧ b ∣ S₂ ∧ b ∣ S₃
/-- Proposition 19.1 (2) for a normalised affine `β`. -/
def Prop191V : Prop :=
  ∀ (lam τ : K) (f S₁ S₂ S₃ : MvPolynomial (Fin 4) K), MA4 f → MA4 S₁ → MA4 S₂ → MA4 S₃ →
    GoodRule (w2Poly (sigF f S₁ S₂ S₃)) →
    ((X 3 - (C lam * X 2 + C τ)) ∣ S₁ ∧ (X 3 - (C lam * X 2 + C τ)) ∣ S₂ ∧
      (X 3 - (C lam * X 2 + C τ)) ∣ S₃) →
    ((S₁ ≠ 0 ∨ S₂ ≠ 0) → aeval (subV lam τ 0) (w2Poly (sigF f S₁ S₂ S₃)) = 0) ∧
    ((S₃ ≠ 0 ∨ S₂ ≠ 0) → aeval (subV lam τ 2) (w2Poly (sigF f S₁ S₂ S₃)) = 0) ∧
    (((S₁ ≠ 0 ∧ S₂ ≠ 0) ∨ (S₁ ≠ 0 ∧ S₃ ≠ 0) ∨ (S₂ ≠ 0 ∧ S₃ ≠ 0)) →
      aeval (subV lam τ 1) (w2Poly (sigF f S₁ S₂ S₃)) = 0)
/-- Theorem 16 [C-exact]: for `Z ∋ 2` or `|Z| ≥ 2` the linear conditions force `S = 0`. -/
def Thm16 : Prop :=
  ∀ (lam τ : K), ((lam = 1 ∧ τ = 0) ∨ (lam ≠ 0 ∧ lam ≠ 1 ∧ τ = 0) ∨ (lam = 1 ∧ τ = 1)) →
    ∀ f S₁ S₂ S₃ : MvPolynomial (Fin 4) K, MA4 f → MA4 S₁ → MA4 S₂ → MA4 S₃ →
    ((X 3 - (C lam * X 2 + C τ)) ∣ S₁ ∧ (X 3 - (C lam * X 2 + C τ)) ∣ S₂ ∧
      (X 3 - (C lam * X 2 + C τ)) ∣ S₃) →
    (S₂ ≠ 0 ∨ (S₁ ≠ 0 ∧ S₃ ≠ 0)) →
    ((S₁ ≠ 0 ∨ S₂ ≠ 0) → aeval (subV lam τ 0) (w2Poly (sigF f S₁ S₂ S₃)) = 0) →
    ((S₃ ≠ 0 ∨ S₂ ≠ 0) → aeval (subV lam τ 2) (w2Poly (sigF f S₁ S₂ S₃)) = 0) →
    (((S₁ ≠ 0 ∧ S₂ ≠ 0) ∨ (S₁ ≠ 0 ∧ S₃ ≠ 0) ∨ (S₂ ≠ 0 ∧ S₃ ≠ 0)) →
      aeval (subV lam τ 1) (w2Poly (sigF f S₁ S₂ S₃)) = 0) → False
/-- Theorem 17: one-sided Case Σ. -/
def Thm17 : Prop :=
  ∀ f S₁ : MvPolynomial (Fin 4) K, MA4 f → MA4 S₁ → S₁ ≠ 0 → ¬ GoodRule (w2Poly (sigF f S₁ 0 0))
/-- Theorem 110.2. -/
def Thm1102 : Prop :=
  ∀ f A₁ A₂ A₃ : MvPolynomial (Fin 4) K, MA4 f → MA4 A₁ → MA4 A₂ → MA4 A₃ →
    3 ∉ A₁.vars → 3 ∉ A₂.vars → 3 ∉ A₃.vars → A₁ ≠ 0 → zs 3 f ≠ 0 →
    SolvedDep (w2Poly (sigF f (X 3 * A₁) (X 3 * A₂) (X 3 * A₃))) 1 →
    SolvedDep (w2Poly (sigF f (X 3 * A₁) (X 3 * A₂) (X 3 * A₃))) 4 →
    ¬ GenericAgree (evalP (w2Poly (sigF f (X 3 * A₁) (X 3 * A₂) (X 3 * A₃))))
/-- Theorem 110.3. -/
def Thm1103 : Prop :=
  ∀ f A₂ : MvPolynomial (Fin 4) K, MA4 f → MA4 A₂ → 3 ∉ A₂.vars → A₂ ≠ 0 → zs 3 f ≠ 0 →
    ¬ GoodRule (w2Poly (sigF f 0 (X 3 * A₂) 0))
def S2CaseSigma : Prop :=
  ∀ f S₁ S₂ S₃ : MvPolynomial (Fin 4) K, MA4 f → MA4 S₁ → MA4 S₂ → MA4 S₃ →
    (S₁ ≠ 0 ∨ S₂ ≠ 0 ∨ S₃ ≠ 0) → ¬ GoodRule (w2Poly (sigF f S₁ S₂ S₃))

end

end IntegrableSystems.CubeType.O2ConjS2
