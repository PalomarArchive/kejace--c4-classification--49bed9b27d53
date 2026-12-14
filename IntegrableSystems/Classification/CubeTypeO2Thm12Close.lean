module

public import IntegrableSystems.Classification.CubeTypeO2Thm12Statement
public import IntegrableSystems.Classification.CubeTypeO2ProdMerge

/-!
# The closing step of Theorem 12: reduction to level twists (T12.12)

Plan `docs/formalization/o2-formalization-plan.md` §5 (T12.10–T12.12); notes
`docs/conjectures/o2-thm12-lean.md`; jet tower `docs/conjectures/o2-jet-tower.md` §13.4.

For level maps `μ₀, …, μ₄` put `σ_k = μ_{k+1}·adj(μ_k)` (`levStep`). If a rule `R` is a nonzero
multiple of both `A∘(μ₀,…,μ₃)` and `A∘(μ₁,…,μ₄)`, then

* `A ∝ A∘σ` (`levSym_of_pair`: `σ ∈ LevSym(A)`), and
* `R ∝ (A^σ)∘μ₀` (`cubePull_twist_levStep`), where `A^σ = A∘(1, σ₀, σ₁σ₀, σ₂σ₁σ₀)` is the level
  twist (`twistLift`).

So `Thm12Close` follows once, for every representative `a` with `T10Rep a`, every level twist of
`irrPoly a` by a level symmetry is in `IrrClass` and pole-rich (`LevSymTwist`); the common Möbius
step `μ₀` is then a declared step, witnessed by pole-richness (`thm12Close_of_levSymTwist`).

Not claimed here: `LevSymTwist` for any representative (see `CubeTypeO2Thm12LevSym`).
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2Thm12Close

open Function Finset MvPolynomial
open O2MainConditional O2Thm5Statement O2SepIrr O2Thm12 MixedTwistedPole O2Thm5Cases
open O2SepLevelTwist

noncomputable section

variable {K : Type*} [Field K]

/-- The maps of the level twist: `(1, σ₀, σ₁σ₀, σ₂σ₁σ₀)`. -/
def twistMaps (σ : Fin 4 → K × K × K × K) : Fin 4 → K × K × K × K :=
  ![(1, 0, 0, 1), σ 0, gmul (σ 1) (σ 0), gmul (σ 2) (gmul (σ 1) (σ 0))]

/-- The level twist datum `levelLift (1, σ₀, σ₁σ₀, σ₂σ₁σ₀)`. -/
def twistLift (σ : Fin 4 → K × K × K × K) : Fin 8 → K × K × K × K := levelLift (twistMaps σ)

/-- The level steps `σ_k = μ_{k+1}·adj(μ_k)`. -/
def levStep (μ : Fin 5 → K × K × K × K) : Fin 4 → K × K × K × K :=
  fun k ↦ gmul (μ k.succ) (gadj (μ k.castSucc))

/-- A level twist that is good for the closing step: in `IrrClass` and pole-rich. -/
def TwistOK (T : MvPolynomial (Fin 8) K) : Prop := IrrClass T ∧ PoleRich (evalP T)

/-- Every level twist of `A` by a level symmetry of `A` is good. -/
def LevSymTwist (A : MvPolynomial (Fin 8) K) : Prop :=
  ∀ σ : Fin 4 → K × K × K × K, (∀ k, gdet (σ k) ≠ 0) → ∀ e : K, e ≠ 0 →
    A = C e * cubePull A (levelLift σ) → TwistOK (cubePull A (twistLift σ))

theorem TwistOK.C_mul {T : MvPolynomial (Fin 8) K} (hT : PolyMA T) (h : TwistOK T) {c : K}
    (hc : c ≠ 0) : TwistOK (C c * T) := by
  refine ⟨irrClass_of_u0DeclEquiv (Relation.EqvGen.symm _ _ (u0DeclEquiv_C_mul hT hc)) h.1, ?_⟩
  have e : evalP (C c * T) = fun f ↦ c * evalP T f := by funext f; simp [evalP]
  rw [e]; exact poleRich_const_mul hc h.2

theorem gdet_levStep {μ : Fin 5 → K × K × K × K} (hμ : ∀ k, gdet (μ k) ≠ 0) (k : Fin 4) :
    gdet (levStep μ k) ≠ 0 := by
  rw [levStep, gdet_gmul, gdet_gadj]; exact mul_ne_zero (hμ _) (hμ _)

/-- **`σ ∈ LevSym(A)`**: from `R ∝ A∘(μ₀,…,μ₃)` and `R ∝ A∘(μ₁,…,μ₄)`. -/
theorem levSym_of_pair {R A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    {μ : Fin 5 → K × K × K × K} (hμ : ∀ k, gdet (μ k) ≠ 0) {c c' : K} (hc : c ≠ 0)
    (hc' : c' ≠ 0) (hlo : R = C c * cubePull A (loLift μ))
    (hup : R = C c' * cubePull A (upLift μ)) :
    ∃ e : K, e ≠ 0 ∧ A = C e * cubePull A (levelLift (levStep μ)) :=
  inv_levelLift hA hA (f := fun k ↦ μ k.castSucc) (g := fun k ↦ μ k.succ) (fun k ↦ hμ _) hc hc'
    (hlo.symm.trans hup)

/-- The level scalars of `twist ∘ μ₀`. -/
def twistScal (μ : Fin 5 → K × K × K × K) : Fin 4 → K :=
  ![1, gdet (μ 0), gdet (μ 0) * gdet (μ 1), gdet (μ 0) * gdet (μ 1) * gdet (μ 2)]

theorem twistMaps_levStep_mul (μ : Fin 5 → K × K × K × K) (k : Fin 4) :
    gmul (twistMaps (levStep μ) k) (μ 0) =
      gmul (μ k.castSucc) (twistScal μ k, 0, 0, twistScal μ k) := by
  fin_cases k <;> simp only [twistMaps, levStep, twistScal] <;>
    simp [gmul, gadj, gdet, Fin.succ, Fin.castSucc] <;>
    generalize μ 0 = m0 <;> generalize μ 1 = m1 <;> generalize μ 2 = m2 <;>
    generalize μ 3 = m3 <;>
    obtain ⟨a0, b0, c0, d0⟩ := m0 <;> obtain ⟨a1, b1, c1, d1⟩ := m1 <;>
    obtain ⟨a2, b2, c2, d2⟩ := m2 <;> obtain ⟨a3, b3, c3, d3⟩ := m3 <;>
    simp only [] <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> ring

/-- **`R ∝ (A^σ)∘μ₀`**: the common Möbius map `μ₀` after the level twist by `σ = levStep μ` is
the lower level lift, up to the nonzero scalar `∏ twistScal`. -/
theorem cubePull_twist_levStep {A : MvPolynomial (Fin 8) K} (hA : PolyMA A)
    (μ : Fin 5 → K × K × K × K) :
    cubePull (cubePull A (twistLift (levStep μ))) (fun _ ↦ μ 0) =
      C (∏ v, twistScal μ (levelMap v)) * cubePull A (loLift μ) := by
  rw [cubePull_cubePull hA, ← cubePull_scalar_all (polyMA_cubePull A _),
    cubePull_cubePull hA]
  congr 1
  funext v
  exact twistMaps_levStep_mul μ (levelMap v)

theorem twistScal_ne_zero {μ : Fin 5 → K × K × K × K} (hμ : ∀ k, gdet (μ k) ≠ 0) (k : Fin 4) :
    twistScal μ k ≠ 0 := by
  have := hμ 0; have := hμ 1; have := hμ 2
  fin_cases k <;> simp [twistScal] <;> simp_all

/-- **`Thm12Close` from `LevSymTwist`** for the representatives that Theorem 10 produces. -/
theorem thm12Close_of_levSymTwist (h : ∀ a : IrrRep K, T10Rep a → LevSymTwist (irrPoly a)) :
    Thm12Close (K := K) := by
  rintro R a μ - - ha hμ ⟨c, hc, hlo⟩ ⟨c', hc', hup⟩
  have hA := polyMA_irrPoly a
  obtain ⟨e, he, hsym⟩ := levSym_of_pair hA hμ hc hc' hlo hup
  have hT := h a ha (levStep μ) (gdet_levStep hμ) e he hsym
  set T := cubePull (irrPoly a) (twistLift (levStep μ)) with hTdef
  have hTMA : PolyMA T := polyMA_cubePull _ _
  obtain ⟨E1, -⟩ := declared_cubePull_of_poleRich hTMA hT.2 (hμ 0)
  set D := ∏ v, twistScal μ (levelMap v) with hD
  have hD0 : D ≠ 0 := prod_ne_zero_iff.mpr fun v _ ↦ twistScal_ne_zero hμ _
  have hR : R = C (c / D) * cubePull T (fun _ ↦ μ 0) := by
    rw [hTdef, cubePull_twist_levStep hA, hlo, ← mul_assoc, ← C_mul,
      div_mul_cancel₀ c hD0]
  have E2 : U0DeclEquiv (evalP (cubePull T (fun _ ↦ μ 0))) (evalP R) := by
    rw [hR]; exact u0DeclEquiv_C_mul (polyMA_cubePull _ _) (div_ne_zero hc hD0)
  exact irrClass_of_u0DeclEquiv (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ E1 E2))
    hT.1

end

end IntegrableSystems.CubeType.O2Thm12Close
