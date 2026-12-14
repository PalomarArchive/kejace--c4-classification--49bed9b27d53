module

public import IntegrableSystems.Classification.O2SolutionTheory.Basic
public import IntegrableSystems.Classification.CubeTypeU0Top
public import IntegrableSystems.Examples.BKPPfaffian
public import IntegrableSystems.Algebra.PfaffianPlucker

/-!
# Exact Solution Theory of the Miwa / Discrete BKP Equation `M_{1, r}`

Develops the global `ℤ³` and `ℤ⁴` solution theory of the degree-2 `U₀` Miwa / discrete BKP
equation `u0MiwaPoly 1 r = X₀ X₇ + r X₁ X₆ - r X₂ X₅ + r X₃ X₄`:

## Main results

1. **Exact gauge transport for arbitrary `r ≠ 0`**:
   - `isLatticeSol3D_u0MiwaPoly_gauge_iff`: for any `s ≠ 0`, `r = -(s^2)` is equivalent to
     standard discrete BKP `u0MiwaPoly 1 (-1)` via the quadratic gauge `s^(i*j + i*k + j*k)`.
   - `exists_gauge_u0MiwaPoly_of_isAlgClosed`: over any algebraically closed field, every `r ≠ 0`
     transports bijectively from `u0MiwaPoly 1 (-1)`.
2. **Miwa lattice-parameter gauge, vacuum, solitons, and rational solutions**:
   - `isLatticeSol3D_miwaGauge_iff`: exact equivalence between `u0MiwaPoly 1 (-1)` on
     `miwaGauge a₁ a₂ a₃ * σ` and Miwa's parameter-dependent BKP equation `miwaParamEq a₁ a₂ a₃ σ`.
   - `isLatticeSol3D_miwaGauge`, `isLatticeSol3D_u0MiwaPoly_exp`, `isLatticeSol3D_u0MiwaPoly_exp_mul`:
     vacuum and exponential solutions / gauge symmetry.
   - `isLatticeSol3D_bkpOneSoliton`, `isLatticeSol4D_bkpOneSoliton`: exact 1-soliton solution on
     `ℤ³` and its 4D consistent lift on `ℤ⁴`.
   - `isLatticeSol3D_bkpTwoSoliton`, `isLatticeSol4D_bkpTwoSoliton`: exact 2-soliton solution with
     BKP phase shift on `ℤ³` and its 4D consistent lift on `ℤ⁴`.
   - `isLatticeSol3D_bkpRationalSol`, `isLatticeSol4D_bkpRationalSol`,
     `isLatticeSol3D_bkpRationalSolInv`: explicit 3D and 4D rational/polynomial solution families.
3. **Arbitrary-order Pfaffian / Cartan spinor realization**:
   - `eval_u0MiwaPoly_pfaffianCube8`: for any alternating matrix `A` and any core `v : Fin n → ι`,
     the 8 Pfaffian minors satisfy `u0MiwaPoly 1 (-1) = 0` (via `Pfaffian.plucker_even_prepend`).
   - `eval_u0MiwaPoly_cubeFieldFin8`: direct bridge to `BKP.PfaffianSolution.cubeField`.
4. **Carroll–Speyer positive cube-recurrence bridge & explicit Laurent property**:
   - `isLatticeSol3D_u0MiwaPoly_imag_iff`: exact 3D imaginary-gauge equivalence (`I^2 = -1`)
     between `u0MiwaPoly 1 (-1)` and `posCubePoly = X₀X₇ - X₁X₆ - X₂X₅ - X₃X₄`.
   - `posCube_twoStep_laurent` and `posCube_twoStep_laurent_fractionRing`: explicit cancellation of
     the first-generation 3-term polynomial `x₁₀₀x₀₁₁ + x₀₁₀x₁₀₁ + x₀₀₁x₁₁₀` in the 2-step `2×2×2`
     cube evolution, yielding a positive integer Laurent polynomial over the monomial denominator
     `x₀₀₀ x₁₀₀ x₀₁₀ x₀₀₁ x₀₁₁ x₁₀₁ x₁₁₀`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SolutionTheory

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.Pfaffian

noncomputable section

/-! ## Evaluation helper and exponential gauge symmetry -/

section BasicMiwa

variable {K : Type*} [Field K]

theorem eval_u0MiwaPoly (a b : K) (f : Fin 8 → K) :
    eval f (u0MiwaPoly a b) =
      a * f 0 * f 7 + b * f 1 * f 6 - b * f 2 * f 5 + b * f 3 * f 4 := by
  simp only [u0MiwaPoly, map_add, map_sub, map_mul, eval_C, eval_X]

theorem eval_u0MiwaPoly_one_neg_one (f : Fin 8 → K) :
    eval f (u0MiwaPoly (1 : K) (-1)) =
      f 0 * f 7 - f 1 * f 6 + f 2 * f 5 - f 3 * f 4 := by
  rw [eval_u0MiwaPoly]
  ring

/-- Exponential gauge symmetry of `u0MiwaPoly a b`: multiplying a solution by
`c * lam₁^i * lam₂^j * lam₃^k` preserves `IsLatticeSol3D (u0MiwaPoly a b)`. -/
theorem isLatticeSol3D_u0MiwaPoly_exp_mul {a b c lam₁ lam₂ lam₃ : K}
    (h1 : lam₁ ≠ 0) (h2 : lam₂ ≠ 0) (h3 : lam₃ ≠ 0) {τ : ℤ × ℤ × ℤ → K}
    (hτ : IsLatticeSol3D (u0MiwaPoly a b) τ) :
    IsLatticeSol3D (u0MiwaPoly a b)
      (fun p ↦ c * lam₁ ^ p.1 * lam₂ ^ p.2.1 * lam₃ ^ p.2.2 * τ p) := by
  intro i j k
  have hbase := hτ i j k
  rw [eval_u0MiwaPoly] at hbase ⊢
  simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
    cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7] at hbase ⊢
  have e1 : lam₁ ^ (i + 1) = lam₁ ^ i * lam₁ := by rw [zpow_add₀ h1, zpow_one]
  have e2 : lam₂ ^ (j + 1) = lam₂ ^ j * lam₂ := by rw [zpow_add₀ h2, zpow_one]
  have e3 : lam₃ ^ (k + 1) = lam₃ ^ k * lam₃ := by rw [zpow_add₀ h3, zpow_one]
  rw [e1, e2, e3]
  linear_combination (c ^ 2 * (lam₁ ^ i) ^ 2 * lam₁ * (lam₂ ^ j) ^ 2 * lam₂ * (lam₃ ^ k) ^ 2 * lam₃) * hbase

/-- Pure exponential solutions `c * lam₁^i * lam₂^j * lam₃^k` of standard discrete BKP `M_{1, -1}`. -/
theorem isLatticeSol3D_u0MiwaPoly_exp (c : K) {lam₁ lam₂ lam₃ : K}
    (h1 : lam₁ ≠ 0) (h2 : lam₂ ≠ 0) (h3 : lam₃ ≠ 0) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1))
      (fun p ↦ c * lam₁ ^ p.1 * lam₂ ^ p.2.1 * lam₃ ^ p.2.2) := by
  have hone : IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (fun _ ↦ (1 : K)) := by
    intro i j k
    rw [eval_u0MiwaPoly_one_neg_one]
    simp [cubeVertices3D]
  simpa only [mul_one] using isLatticeSol3D_u0MiwaPoly_exp_mul (c := c) h1 h2 h3 hone

end BasicMiwa

/-! ## 1. Exact gauge transport for arbitrary `r ≠ 0` -/

section GaugeTransport

variable {K : Type*} [Field K]

/-- **Exact quadratic gauge transport between `M_{1, -s^2}` and `M_{1, -1}`**:
for any `s ≠ 0` and any field `τ : ℤ³ → K`, `s^(ij + ik + jk) * τ` solves `u0MiwaPoly 1 (-s^2)`
iff `τ` solves standard discrete BKP `u0MiwaPoly 1 (-1)`. -/
theorem isLatticeSol3D_u0MiwaPoly_gauge_iff {s : K} (hs : s ≠ 0) (τ : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-(s ^ 2)))
      (fun p ↦ s ^ (p.1 * p.2.1 + p.1 * p.2.2 + p.2.1 * p.2.2) * τ p) ↔
      IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) τ := by
  have hpoint : ∀ i j k : ℤ,
      eval (cubeVertices3D (fun p ↦ s ^ (p.1 * p.2.1 + p.1 * p.2.2 + p.2.1 * p.2.2) * τ p) i j k)
        (u0MiwaPoly (1 : K) (-(s ^ 2))) =
      s ^ (2 * (i * j + i * k + j * k) + 2 * (i + j + k) + 3) *
        eval (cubeVertices3D τ i j k) (u0MiwaPoly (1 : K) (-1)) := by
    intro i j k
    rw [eval_u0MiwaPoly, eval_u0MiwaPoly_one_neg_one]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
    set E : ℤ := 2 * (i * j + i * k + j * k) + 2 * (i + j + k) + 1
    have h07 : s ^ (i * j + i * k + j * k) *
        s ^ ((i + 1) * (j + 1) + (i + 1) * (k + 1) + (j + 1) * (k + 1)) = s ^ (E + 2) := by
      rw [← zpow_add₀ hs]; congr 1; dsimp only [E]; ring
    have h16 : s ^ ((i + 1) * j + (i + 1) * k + j * k) *
        s ^ (i * (j + 1) + i * (k + 1) + (j + 1) * (k + 1)) = s ^ E := by
      rw [← zpow_add₀ hs]; congr 1; dsimp only [E]; ring
    have h25 : s ^ (i * (j + 1) + i * k + (j + 1) * k) *
        s ^ ((i + 1) * j + (i + 1) * (k + 1) + j * (k + 1)) = s ^ E := by
      rw [← zpow_add₀ hs]; congr 1; dsimp only [E]; ring
    have h34 : s ^ (i * j + i * (k + 1) + j * (k + 1)) *
        s ^ ((i + 1) * (j + 1) + (i + 1) * k + (j + 1) * k) = s ^ E := by
      rw [← zpow_add₀ hs]; congr 1; dsimp only [E]; ring
    have hE2 : s ^ (E + 2) = s ^ 2 * s ^ E := by
      rw [zpow_add₀ hs, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; ring
    have hE3 : 2 * (i * j + i * k + j * k) + 2 * (i + j + k) + 3 = E + 2 := by
      dsimp only [E]; ring
    rw [hE3]
    calc
      1 * (s ^ (i * j + i * k + j * k) * τ (i, j, k)) *
          (s ^ ((i + 1) * (j + 1) + (i + 1) * (k + 1) + (j + 1) * (k + 1)) *
            τ (i + 1, j + 1, k + 1)) +
        -(s ^ 2) * (s ^ ((i + 1) * j + (i + 1) * k + j * k) * τ (i + 1, j, k)) *
          (s ^ (i * (j + 1) + i * (k + 1) + (j + 1) * (k + 1)) * τ (i, j + 1, k + 1)) -
        -(s ^ 2) * (s ^ (i * (j + 1) + i * k + (j + 1) * k) * τ (i, j + 1, k)) *
          (s ^ ((i + 1) * j + (i + 1) * (k + 1) + j * (k + 1)) * τ (i + 1, j, k + 1)) +
        -(s ^ 2) * (s ^ (i * j + i * (k + 1) + j * (k + 1)) * τ (i, j, k + 1)) *
          (s ^ ((i + 1) * (j + 1) + (i + 1) * k + (j + 1) * k) * τ (i + 1, j + 1, k))
          = (s ^ (i * j + i * k + j * k) *
              s ^ ((i + 1) * (j + 1) + (i + 1) * (k + 1) + (j + 1) * (k + 1))) *
              (τ (i, j, k) * τ (i + 1, j + 1, k + 1)) -
            s ^ 2 * (s ^ ((i + 1) * j + (i + 1) * k + j * k) *
              s ^ (i * (j + 1) + i * (k + 1) + (j + 1) * (k + 1))) *
              (τ (i + 1, j, k) * τ (i, j + 1, k + 1)) +
            s ^ 2 * (s ^ (i * (j + 1) + i * k + (j + 1) * k) *
              s ^ ((i + 1) * j + (i + 1) * (k + 1) + j * (k + 1))) *
              (τ (i, j + 1, k) * τ (i + 1, j, k + 1)) -
            s ^ 2 * (s ^ (i * j + i * (k + 1) + j * (k + 1)) *
              s ^ ((i + 1) * (j + 1) + (i + 1) * k + (j + 1) * k)) *
              (τ (i, j, k + 1) * τ (i + 1, j + 1, k)) := by ring
      _ = s ^ (E + 2) * (τ (i, j, k) * τ (i + 1, j + 1, k + 1)) -
            s ^ 2 * s ^ E * (τ (i + 1, j, k) * τ (i, j + 1, k + 1)) +
            s ^ 2 * s ^ E * (τ (i, j + 1, k) * τ (i + 1, j, k + 1)) -
            s ^ 2 * s ^ E * (τ (i, j, k + 1) * τ (i + 1, j + 1, k)) := by
            rw [h07, h16, h25, h34]
      _ = s ^ (E + 2) *
            (τ (i, j, k) * τ (i + 1, j + 1, k + 1) -
              τ (i + 1, j, k) * τ (i, j + 1, k + 1) +
              τ (i, j + 1, k) * τ (i + 1, j, k + 1) -
              τ (i, j, k + 1) * τ (i + 1, j + 1, k)) := by
            rw [hE2]; ring
  constructor <;> intro h i j k
  · have hi := h i j k
    rw [hpoint i j k] at hi
    exact (mul_eq_zero.mp hi).resolve_left (zpow_ne_zero _ hs)
  · rw [hpoint i j k, h i j k, mul_zero]

/-- **Algebraically closed gauge transport**: over any algebraically closed field `K` and any
`r ≠ 0`, there exists `s ≠ 0` with `-(s^2) = r` transporting all 3D solutions of `M_{1, -1}`
bijectively to solutions of `M_{1, r}`. -/
theorem exists_gauge_u0MiwaPoly_of_isAlgClosed [IsAlgClosed K] {r : K} (hr : r ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ -(s ^ 2) = r ∧
      ∀ τ : ℤ × ℤ × ℤ → K,
        IsLatticeSol3D (u0MiwaPoly (1 : K) r)
          (fun p ↦ s ^ (p.1 * p.2.1 + p.1 * p.2.2 + p.2.1 * p.2.2) * τ p) ↔
          IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) τ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-r) (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hs
    exact hr (neg_eq_zero.mp hs.symm)
  have hsr : -(s ^ 2) = r := by rw [hs, neg_neg]
  refine ⟨s, hs0, hsr, fun τ ↦ ?_⟩
  rw [← hsr]
  exact isLatticeSol3D_u0MiwaPoly_gauge_iff hs0 τ

end GaugeTransport

/-! ## 2. Miwa lattice-parameter gauge, vacuum, solitons (3D & 4D), and rational solutions -/

section Solitons

variable {K : Type*} [Field K]

/-- Miwa lattice interaction parameter `α(a, b) = (a - b) / (a + b)`. -/
def miwaAlpha (a b : K) : K := (a - b) / (a + b)

/-- Quadratic Miwa lattice gauge on `ℤ³`:
`miwaGauge a₁ a₂ a₃ (i, j, k) = α(a₁, a₂)^(i*j) * α(a₁, a₃)^(i*k) * α(a₂, a₃)^(j*k)`. -/
def miwaGauge (a₁ a₂ a₃ : K) (p : ℤ × ℤ × ℤ) : K :=
  (miwaAlpha a₁ a₂) ^ (p.1 * p.2.1) *
    (miwaAlpha a₁ a₃) ^ (p.1 * p.2.2) *
    (miwaAlpha a₂ a₃) ^ (p.2.1 * p.2.2)

/-- Quadratic Miwa lattice gauge on `ℤ⁴`. -/
def miwaGauge4D (a₁ a₂ a₃ a₄ : K) (p : ℤ × ℤ × ℤ × ℤ) : K :=
  (miwaAlpha a₁ a₂) ^ (p.1 * p.2.1) *
    (miwaAlpha a₁ a₃) ^ (p.1 * p.2.2.1) *
    (miwaAlpha a₁ a₄) ^ (p.1 * p.2.2.2) *
    (miwaAlpha a₂ a₃) ^ (p.2.1 * p.2.2.1) *
    (miwaAlpha a₂ a₄) ^ (p.2.1 * p.2.2.2) *
    (miwaAlpha a₃ a₄) ^ (p.2.2.1 * p.2.2.2)

/-- Miwa's parameter-dependent discrete BKP equation for the reduced tau function `σ`:
`(α β γ) σ₀ σ₇ - γ σ₁ σ₆ + β σ₂ σ₅ - α σ₃ σ₄ = 0`. -/
def miwaParamEq (a₁ a₂ a₃ : K) (σ : ℤ × ℤ × ℤ → K) : Prop :=
  ∀ i j k : ℤ,
    (miwaAlpha a₁ a₂ * miwaAlpha a₁ a₃ * miwaAlpha a₂ a₃) *
        σ (i, j, k) * σ (i + 1, j + 1, k + 1) -
      miwaAlpha a₂ a₃ * σ (i + 1, j, k) * σ (i, j + 1, k + 1) +
      miwaAlpha a₁ a₃ * σ (i, j + 1, k) * σ (i + 1, j, k + 1) -
      miwaAlpha a₁ a₂ * σ (i, j, k + 1) * σ (i + 1, j + 1, k) = 0

/-- **Miwa gauge equivalence**: for distinct non-opposite lattice parameters `a₁, a₂, a₃`,
`miwaGauge a₁ a₂ a₃ * σ` solves `u0MiwaPoly 1 (-1)` iff `σ` solves `miwaParamEq a₁ a₂ a₃`. -/
theorem isLatticeSol3D_miwaGauge_iff {a₁ a₂ a₃ : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp23 : a₂ + a₃ ≠ 0)
    (hm12 : a₁ - a₂ ≠ 0) (hm13 : a₁ - a₃ ≠ 0) (hm23 : a₂ - a₃ ≠ 0)
    (σ : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (fun p ↦ miwaGauge a₁ a₂ a₃ p * σ p) ↔
      miwaParamEq a₁ a₂ a₃ σ := by
  set α := miwaAlpha a₁ a₂
  set β := miwaAlpha a₁ a₃
  set γ := miwaAlpha a₂ a₃
  have hα : α ≠ 0 := div_ne_zero hm12 hp12
  have hβ : β ≠ 0 := div_ne_zero hm13 hp13
  have hγ : γ ≠ 0 := div_ne_zero hm23 hp23
  have hpoint : ∀ i j k : ℤ,
      eval (cubeVertices3D (fun p ↦ miwaGauge a₁ a₂ a₃ p * σ p) i j k) (u0MiwaPoly (1 : K) (-1)) =
      (α ^ (2 * i * j + i + j) * β ^ (2 * i * k + i + k) * γ ^ (2 * j * k + j + k)) *
        ((α * β * γ) * σ (i, j, k) * σ (i + 1, j + 1, k + 1) -
          γ * σ (i + 1, j, k) * σ (i, j + 1, k + 1) +
          β * σ (i, j + 1, k) * σ (i + 1, j, k + 1) -
          α * σ (i, j, k + 1) * σ (i + 1, j + 1, k)) := by
    intro i j k
    rw [eval_u0MiwaPoly_one_neg_one]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
    dsimp only [miwaGauge]
    have ha1 : α ^ (i * j) * α ^ ((i + 1) * (j + 1)) = α ^ (2 * i * j + i + j) * α := by
      rw [← zpow_add₀ hα, show i * j + (i + 1) * (j + 1) = (2 * i * j + i + j) + 1 by ring,
        zpow_add₀ hα, zpow_one]
    have ha0 : α ^ ((i + 1) * j) * α ^ (i * (j + 1)) = α ^ (2 * i * j + i + j) := by
      rw [← zpow_add₀ hα]; congr 1; ring
    have hb1 : β ^ (i * k) * β ^ ((i + 1) * (k + 1)) = β ^ (2 * i * k + i + k) * β := by
      rw [← zpow_add₀ hβ, show i * k + (i + 1) * (k + 1) = (2 * i * k + i + k) + 1 by ring,
        zpow_add₀ hβ, zpow_one]
    have hb0 : β ^ ((i + 1) * k) * β ^ (i * (k + 1)) = β ^ (2 * i * k + i + k) := by
      rw [← zpow_add₀ hβ]; congr 1; ring
    have hc1 : γ ^ (j * k) * γ ^ ((j + 1) * (k + 1)) = γ ^ (2 * j * k + j + k) * γ := by
      rw [← zpow_add₀ hγ, show j * k + (j + 1) * (k + 1) = (2 * j * k + j + k) + 1 by ring,
        zpow_add₀ hγ, zpow_one]
    have hc0 : γ ^ ((j + 1) * k) * γ ^ (j * (k + 1)) = γ ^ (2 * j * k + j + k) := by
      rw [← zpow_add₀ hγ]; congr 1; ring
    calc
      α ^ (i * j) * β ^ (i * k) * γ ^ (j * k) * σ (i, j, k) *
          (α ^ ((i + 1) * (j + 1)) * β ^ ((i + 1) * (k + 1)) * γ ^ ((j + 1) * (k + 1)) *
            σ (i + 1, j + 1, k + 1)) -
        α ^ ((i + 1) * j) * β ^ ((i + 1) * k) * γ ^ (j * k) * σ (i + 1, j, k) *
          (α ^ (i * (j + 1)) * β ^ (i * (k + 1)) * γ ^ ((j + 1) * (k + 1)) *
            σ (i, j + 1, k + 1)) +
        α ^ (i * (j + 1)) * β ^ (i * k) * γ ^ ((j + 1) * k) * σ (i, j + 1, k) *
          (α ^ ((i + 1) * j) * β ^ ((i + 1) * (k + 1)) * γ ^ (j * (k + 1)) *
            σ (i + 1, j, k + 1)) -
        α ^ (i * j) * β ^ (i * (k + 1)) * γ ^ (j * (k + 1)) * σ (i, j, k + 1) *
          (α ^ ((i + 1) * (j + 1)) * β ^ ((i + 1) * k) * γ ^ ((j + 1) * k) *
            σ (i + 1, j + 1, k))
          = (α ^ (i * j) * α ^ ((i + 1) * (j + 1))) *
              (β ^ (i * k) * β ^ ((i + 1) * (k + 1))) *
              (γ ^ (j * k) * γ ^ ((j + 1) * (k + 1))) *
              (σ (i, j, k) * σ (i + 1, j + 1, k + 1)) -
            (α ^ ((i + 1) * j) * α ^ (i * (j + 1))) *
              (β ^ ((i + 1) * k) * β ^ (i * (k + 1))) *
              (γ ^ (j * k) * γ ^ ((j + 1) * (k + 1))) *
              (σ (i + 1, j, k) * σ (i, j + 1, k + 1)) +
            (α ^ ((i + 1) * j) * α ^ (i * (j + 1))) *
              (β ^ (i * k) * β ^ ((i + 1) * (k + 1))) *
              (γ ^ ((j + 1) * k) * γ ^ (j * (k + 1))) *
              (σ (i, j + 1, k) * σ (i + 1, j, k + 1)) -
            (α ^ (i * j) * α ^ ((i + 1) * (j + 1))) *
              (β ^ ((i + 1) * k) * β ^ (i * (k + 1))) *
              (γ ^ ((j + 1) * k) * γ ^ (j * (k + 1))) *
              (σ (i, j, k + 1) * σ (i + 1, j + 1, k)) := by ring
      _ = (α ^ (2 * i * j + i + j) * α) * (β ^ (2 * i * k + i + k) * β) *
              (γ ^ (2 * j * k + j + k) * γ) * (σ (i, j, k) * σ (i + 1, j + 1, k + 1)) -
            α ^ (2 * i * j + i + j) * β ^ (2 * i * k + i + k) *
              (γ ^ (2 * j * k + j + k) * γ) * (σ (i + 1, j, k) * σ (i, j + 1, k + 1)) +
            α ^ (2 * i * j + i + j) * (β ^ (2 * i * k + i + k) * β) *
              γ ^ (2 * j * k + j + k) * (σ (i, j + 1, k) * σ (i + 1, j, k + 1)) -
            (α ^ (2 * i * j + i + j) * α) * β ^ (2 * i * k + i + k) *
              γ ^ (2 * j * k + j + k) * (σ (i, j, k + 1) * σ (i + 1, j + 1, k)) := by
            rw [ha1, ha0, hb1, hb0, hc1, hc0]
      _ = (α ^ (2 * i * j + i + j) * β ^ (2 * i * k + i + k) * γ ^ (2 * j * k + j + k)) *
            ((α * β * γ) * σ (i, j, k) * σ (i + 1, j + 1, k + 1) -
              γ * σ (i + 1, j, k) * σ (i, j + 1, k + 1) +
              β * σ (i, j + 1, k) * σ (i + 1, j, k + 1) -
              α * σ (i, j, k + 1) * σ (i + 1, j + 1, k)) := by ring
  constructor <;> intro h i j k
  · have hi := h i j k
    rw [hpoint i j k] at hi
    exact (mul_eq_zero.mp hi).resolve_left
      (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hα) (zpow_ne_zero _ hβ)) (zpow_ne_zero _ hγ))
  · rw [hpoint i j k, h i j k, mul_zero]

/-- **Vacuum identity**: `α β γ - γ + β - α = 0` for `α = (a₁-a₂)/(a₁+a₂)`, etc. -/
theorem miwaAlpha_vacuum_identity {a₁ a₂ a₃ : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp23 : a₂ + a₃ ≠ 0) :
    miwaAlpha a₁ a₂ * miwaAlpha a₁ a₃ * miwaAlpha a₂ a₃ -
      miwaAlpha a₂ a₃ + miwaAlpha a₁ a₃ - miwaAlpha a₁ a₂ = 0 := by
  unfold miwaAlpha
  field_simp [hp12, hp13, hp23]
  ring

/-- The constant vacuum `σ ≡ 1` solves Miwa's parameter-dependent BKP equation. -/
theorem miwaParamEq_one {a₁ a₂ a₃ : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp23 : a₂ + a₃ ≠ 0) :
    miwaParamEq a₁ a₂ a₃ (fun _ ↦ 1) := by
  intro i j k
  simpa only [mul_one] using miwaAlpha_vacuum_identity hp12 hp13 hp23

/-- **Miwa gauge vacuum solution**: `miwaGauge a₁ a₂ a₃` itself solves `u0MiwaPoly 1 (-1)`. -/
theorem isLatticeSol3D_miwaGauge {a₁ a₂ a₃ : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp23 : a₂ + a₃ ≠ 0)
    (hm12 : a₁ - a₂ ≠ 0) (hm13 : a₁ - a₃ ≠ 0) (hm23 : a₂ - a₃ ≠ 0) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (miwaGauge a₁ a₂ a₃) := by
  have h := (isLatticeSol3D_miwaGauge_iff hp12 hp13 hp23 hm12 hm13 hm23 (fun _ ↦ 1)).mpr
    (miwaParamEq_one hp12 hp13 hp23)
  simpa only [mul_one] using h

/-! ### BKP 1-soliton solution (3D and 4D) -/

/-- Discrete BKP wave factor `w(a; p, q) = ((a - p)(a - q)) / ((a + p)(a + q))`. -/
def bkpWaveFactor (a p q : K) : K :=
  ((a - p) * (a - q)) / ((a + p) * (a + q))

/-- Discrete BKP 1-soliton solution on `ℤ³`. -/
def bkpOneSoliton (a₁ a₂ a₃ c p q : K) (x : ℤ × ℤ × ℤ) : K :=
  miwaGauge a₁ a₂ a₃ x *
    (1 + c * (bkpWaveFactor a₁ p q) ^ x.1 *
      (bkpWaveFactor a₂ p q) ^ x.2.1 * (bkpWaveFactor a₃ p q) ^ x.2.2)

/-- Discrete BKP 1-soliton solution on `ℤ⁴`. -/
def bkpOneSoliton4D (a₁ a₂ a₃ a₄ c p q : K) (x : ℤ × ℤ × ℤ × ℤ) : K :=
  miwaGauge4D a₁ a₂ a₃ a₄ x *
    (1 + c * (bkpWaveFactor a₁ p q) ^ x.1 *
      (bkpWaveFactor a₂ p q) ^ x.2.1 * (bkpWaveFactor a₃ p q) ^ x.2.2.1 *
      (bkpWaveFactor a₄ p q) ^ x.2.2.2)

/-- Linear dispersion identity for the BKP 1-soliton wave factors. -/
theorem bkpOneSoliton_linear_identity {a₁ a₂ a₃ p q : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp23 : a₂ + a₃ ≠ 0)
    (h1p : a₁ + p ≠ 0) (h1q : a₁ + q ≠ 0)
    (h2p : a₂ + p ≠ 0) (h2q : a₂ + q ≠ 0)
    (h3p : a₃ + p ≠ 0) (h3q : a₃ + q ≠ 0) :
    miwaAlpha a₁ a₂ * miwaAlpha a₁ a₃ * miwaAlpha a₂ a₃ *
        (1 + bkpWaveFactor a₁ p q * bkpWaveFactor a₂ p q * bkpWaveFactor a₃ p q) -
      miwaAlpha a₂ a₃ *
        (bkpWaveFactor a₁ p q + bkpWaveFactor a₂ p q * bkpWaveFactor a₃ p q) +
      miwaAlpha a₁ a₃ *
        (bkpWaveFactor a₂ p q + bkpWaveFactor a₁ p q * bkpWaveFactor a₃ p q) -
      miwaAlpha a₁ a₂ *
        (bkpWaveFactor a₃ p q + bkpWaveFactor a₁ p q * bkpWaveFactor a₂ p q) = 0 := by
  unfold miwaAlpha bkpWaveFactor
  have hd1 : (a₁ + p) * (a₁ + q) ≠ 0 := mul_ne_zero h1p h1q
  have hd2 : (a₂ + p) * (a₂ + q) ≠ 0 := mul_ne_zero h2p h2q
  have hd3 : (a₃ + p) * (a₃ + q) ≠ 0 := mul_ne_zero h3p h3q
  field_simp [hp12, hp13, hp23, hd1, hd2, hd3]
  ring

/-- **Exact 3D 1-soliton solution of `u0MiwaPoly 1 (-1)` on `ℤ³`**. -/
theorem isLatticeSol3D_bkpOneSoliton {a₁ a₂ a₃ c p q : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp23 : a₂ + a₃ ≠ 0)
    (hm12 : a₁ - a₂ ≠ 0) (hm13 : a₁ - a₃ ≠ 0) (hm23 : a₂ - a₃ ≠ 0)
    (h1p : a₁ + p ≠ 0) (h1q : a₁ + q ≠ 0) (h1pm : a₁ - p ≠ 0) (h1qm : a₁ - q ≠ 0)
    (h2p : a₂ + p ≠ 0) (h2q : a₂ + q ≠ 0) (h2pm : a₂ - p ≠ 0) (h2qm : a₂ - q ≠ 0)
    (h3p : a₃ + p ≠ 0) (h3q : a₃ + q ≠ 0) (h3pm : a₃ - p ≠ 0) (h3qm : a₃ - q ≠ 0) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (bkpOneSoliton a₁ a₂ a₃ c p q) := by
  rw [show bkpOneSoliton a₁ a₂ a₃ c p q = fun x ↦ miwaGauge a₁ a₂ a₃ x *
      (1 + c * (bkpWaveFactor a₁ p q) ^ x.1 *
        (bkpWaveFactor a₂ p q) ^ x.2.1 * (bkpWaveFactor a₃ p q) ^ x.2.2) from rfl]
  rw [isLatticeSol3D_miwaGauge_iff hp12 hp13 hp23 hm12 hm13 hm23]
  intro i j k
  set w₁ := bkpWaveFactor a₁ p q
  set w₂ := bkpWaveFactor a₂ p q
  set w₃ := bkpWaveFactor a₃ p q
  have hw1 : w₁ ≠ 0 := div_ne_zero (mul_ne_zero h1pm h1qm) (mul_ne_zero h1p h1q)
  have hw2 : w₂ ≠ 0 := div_ne_zero (mul_ne_zero h2pm h2qm) (mul_ne_zero h2p h2q)
  have hw3 : w₃ ≠ 0 := div_ne_zero (mul_ne_zero h3pm h3qm) (mul_ne_zero h3p h3q)
  have ew1 : w₁ ^ (i + 1) = w₁ ^ i * w₁ := by rw [zpow_add₀ hw1, zpow_one]
  have ew2 : w₂ ^ (j + 1) = w₂ ^ j * w₂ := by rw [zpow_add₀ hw2, zpow_one]
  have ew3 : w₃ ^ (k + 1) = w₃ ^ k * w₃ := by rw [zpow_add₀ hw3, zpow_one]
  dsimp only
  rw [ew1, ew2, ew3]
  set η := c * w₁ ^ i * w₂ ^ j * w₃ ^ k
  have hvac := miwaAlpha_vacuum_identity hp12 hp13 hp23
  have hlin := bkpOneSoliton_linear_identity hp12 hp13 hp23 h1p h1q h2p h2q h3p h3q
  have hexpand :
      miwaAlpha a₁ a₂ * miwaAlpha a₁ a₃ * miwaAlpha a₂ a₃ * (1 + η) * (1 + w₁ * w₂ * w₃ * η) -
        miwaAlpha a₂ a₃ * (1 + w₁ * η) * (1 + w₂ * w₃ * η) +
        miwaAlpha a₁ a₃ * (1 + w₂ * η) * (1 + w₁ * w₃ * η) -
        miwaAlpha a₁ a₂ * (1 + w₃ * η) * (1 + w₁ * w₂ * η) = 0 := by
    linear_combination (1 + w₁ * w₂ * w₃ * η ^ 2) * hvac + η * hlin
  linear_combination hexpand

/-- Helper: every fixed-coordinate 3D slice of `miwaGauge4D` factors as an exponential gauge times
a 3D `miwaGauge`. -/
private theorem miwaGauge4D_slice_1 {a₁ a₂ a₃ a₄ : K} (l : ℤ)
    (hp14 : a₁ + a₄ ≠ 0) (hp24 : a₂ + a₄ ≠ 0) (hp34 : a₃ + a₄ ≠ 0)
    (hm14 : a₁ - a₄ ≠ 0) (hm24 : a₂ - a₄ ≠ 0) (hm34 : a₃ - a₄ ≠ 0) (p : ℤ × ℤ × ℤ) :
    miwaGauge4D a₁ a₂ a₃ a₄ (p.1, p.2.1, p.2.2, l) =
      1 * ((miwaAlpha a₁ a₄) ^ l) ^ p.1 * ((miwaAlpha a₂ a₄) ^ l) ^ p.2.1 *
        ((miwaAlpha a₃ a₄) ^ l) ^ p.2.2 * miwaGauge a₁ a₂ a₃ p := by
  have _ := div_ne_zero hm14 hp14
  have _ := div_ne_zero hm24 hp24
  have _ := div_ne_zero hm34 hp34
  dsimp only [miwaGauge4D, miwaGauge]
  rw [← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm l p.1, mul_comm l p.2.1, mul_comm l p.2.2]
  ring

private theorem miwaGauge4D_slice_2 {a₁ a₂ a₃ a₄ : K} (k : ℤ) (p : ℤ × ℤ × ℤ) :
    miwaGauge4D a₁ a₂ a₃ a₄ (p.1, p.2.1, k, p.2.2) =
      1 * ((miwaAlpha a₁ a₃) ^ k) ^ p.1 * ((miwaAlpha a₂ a₃) ^ k) ^ p.2.1 *
        ((miwaAlpha a₃ a₄) ^ k) ^ p.2.2 * miwaGauge a₁ a₂ a₄ p := by
  dsimp only [miwaGauge4D, miwaGauge]
  rw [← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm k p.1, mul_comm k p.2.1]
  ring

private theorem miwaGauge4D_slice_3 {a₁ a₂ a₃ a₄ : K} (j : ℤ) (p : ℤ × ℤ × ℤ) :
    miwaGauge4D a₁ a₂ a₃ a₄ (p.1, j, p.2.1, p.2.2) =
      1 * ((miwaAlpha a₁ a₂) ^ j) ^ p.1 * ((miwaAlpha a₂ a₃) ^ j) ^ p.2.1 *
        ((miwaAlpha a₂ a₄) ^ j) ^ p.2.2 * miwaGauge a₁ a₃ a₄ p := by
  dsimp only [miwaGauge4D, miwaGauge]
  rw [← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm j p.1]
  ring

private theorem miwaGauge4D_slice_4 {a₁ a₂ a₃ a₄ : K} (i : ℤ) (p : ℤ × ℤ × ℤ) :
    miwaGauge4D a₁ a₂ a₃ a₄ (i, p.1, p.2.1, p.2.2) =
      1 * ((miwaAlpha a₁ a₂) ^ i) ^ p.1 * ((miwaAlpha a₁ a₃) ^ i) ^ p.2.1 *
        ((miwaAlpha a₁ a₄) ^ i) ^ p.2.2 * miwaGauge a₂ a₃ a₄ p := by
  dsimp only [miwaGauge4D, miwaGauge]
  rw [← zpow_mul, ← zpow_mul, ← zpow_mul]
  ring

/-- **Exact 4D 1-soliton solution of `u0MiwaPoly 1 (-1)` on `ℤ⁴`** (4D consistency / auto-Bäcklund
hierarchy for discrete BKP). -/
theorem isLatticeSol4D_bkpOneSoliton {a₁ a₂ a₃ a₄ c p q : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp14 : a₁ + a₄ ≠ 0)
    (hp23 : a₂ + a₃ ≠ 0) (hp24 : a₂ + a₄ ≠ 0) (hp34 : a₃ + a₄ ≠ 0)
    (hm12 : a₁ - a₂ ≠ 0) (hm13 : a₁ - a₃ ≠ 0) (hm14 : a₁ - a₄ ≠ 0)
    (hm23 : a₂ - a₃ ≠ 0) (hm24 : a₂ - a₄ ≠ 0) (hm34 : a₃ - a₄ ≠ 0)
    (h1p : a₁ + p ≠ 0) (h1q : a₁ + q ≠ 0) (h1pm : a₁ - p ≠ 0) (h1qm : a₁ - q ≠ 0)
    (h2p : a₂ + p ≠ 0) (h2q : a₂ + q ≠ 0) (h2pm : a₂ - p ≠ 0) (h2qm : a₂ - q ≠ 0)
    (h3p : a₃ + p ≠ 0) (h3q : a₃ + q ≠ 0) (h3pm : a₃ - p ≠ 0) (h3qm : a₃ - q ≠ 0)
    (h4p : a₄ + p ≠ 0) (h4q : a₄ + q ≠ 0) (h4pm : a₄ - p ≠ 0) (h4qm : a₄ - q ≠ 0) :
    IsLatticeSol4D (u0MiwaPoly (1 : K) (-1)) (bkpOneSoliton4D a₁ a₂ a₃ a₄ c p q) := by
  have ha12 : miwaAlpha a₁ a₂ ≠ 0 := div_ne_zero hm12 hp12
  have ha13 : miwaAlpha a₁ a₃ ≠ 0 := div_ne_zero hm13 hp13
  have ha14 : miwaAlpha a₁ a₄ ≠ 0 := div_ne_zero hm14 hp14
  have ha23 : miwaAlpha a₂ a₃ ≠ 0 := div_ne_zero hm23 hp23
  have ha24 : miwaAlpha a₂ a₄ ≠ 0 := div_ne_zero hm24 hp24
  have ha34 : miwaAlpha a₃ a₄ ≠ 0 := div_ne_zero hm34 hp34
  refine ⟨fun l ↦ ?_, fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · have h3 := isLatticeSol3D_bkpOneSoliton (c := c * (bkpWaveFactor a₄ p q) ^ l)
      hp12 hp13 hp23 hm12 hm13 hm23
      h1p h1q h1pm h1qm h2p h2q h2pm h2qm h3p h3q h3pm h3qm
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero l ha14) (zpow_ne_zero l ha24) (zpow_ne_zero l ha34) h3
    convert hexp using 1
    funext x
    dsimp only [bkpOneSoliton4D, bkpOneSoliton]
    rw [miwaGauge4D_slice_1 l hp14 hp24 hp34 hm14 hm24 hm34]
    ring
  · have h3 := isLatticeSol3D_bkpOneSoliton (c := c * (bkpWaveFactor a₃ p q) ^ k)
      hp12 hp14 hp24 hm12 hm14 hm24
      h1p h1q h1pm h1qm h2p h2q h2pm h2qm h4p h4q h4pm h4qm
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero k ha13) (zpow_ne_zero k ha23) (zpow_ne_zero k ha34) h3
    convert hexp using 1
    funext x
    dsimp only [bkpOneSoliton4D, bkpOneSoliton]
    rw [miwaGauge4D_slice_2 k]
    ring
  · have h3 := isLatticeSol3D_bkpOneSoliton (c := c * (bkpWaveFactor a₂ p q) ^ j)
      hp13 hp14 hp34 hm13 hm14 hm34
      h1p h1q h1pm h1qm h3p h3q h3pm h3qm h4p h4q h4pm h4qm
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero j ha12) (zpow_ne_zero j ha23) (zpow_ne_zero j ha24) h3
    convert hexp using 1
    funext x
    dsimp only [bkpOneSoliton4D, bkpOneSoliton]
    rw [miwaGauge4D_slice_3 j]
    ring
  · have h3 := isLatticeSol3D_bkpOneSoliton (c := c * (bkpWaveFactor a₁ p q) ^ i)
      hp23 hp24 hp34 hm23 hm24 hm34
      h2p h2q h2pm h2qm h3p h3q h3pm h3qm h4p h4q h4pm h4qm
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero i ha12) (zpow_ne_zero i ha13) (zpow_ne_zero i ha14) h3
    convert hexp using 1
    funext x
    dsimp only [bkpOneSoliton4D, bkpOneSoliton]
    rw [miwaGauge4D_slice_4 i]
    ring

/-! ### BKP 2-soliton solution (3D and 4D) -/

/-- Discrete BKP 2-soliton phase-shift interaction factor. -/
def bkpPhaseShift (p₁ q₁ p₂ q₂ : K) : K :=
  ((p₁ - p₂) * (p₁ - q₂) * (q₁ - p₂) * (q₁ - q₂)) /
    ((p₁ + p₂) * (p₁ + q₂) * (q₁ + p₂) * (q₁ + q₂))

/-- Discrete BKP 2-soliton solution on `ℤ³`. -/
def bkpTwoSoliton (a₁ a₂ a₃ c₁ p₁ q₁ c₂ p₂ q₂ : K) (x : ℤ × ℤ × ℤ) : K :=
  let η₁ := c₁ * (bkpWaveFactor a₁ p₁ q₁) ^ x.1 *
    (bkpWaveFactor a₂ p₁ q₁) ^ x.2.1 * (bkpWaveFactor a₃ p₁ q₁) ^ x.2.2
  let η₂ := c₂ * (bkpWaveFactor a₁ p₂ q₂) ^ x.1 *
    (bkpWaveFactor a₂ p₂ q₂) ^ x.2.1 * (bkpWaveFactor a₃ p₂ q₂) ^ x.2.2
  miwaGauge a₁ a₂ a₃ x * (1 + η₁ + η₂ + bkpPhaseShift p₁ q₁ p₂ q₂ * η₁ * η₂)

/-- Discrete BKP 2-soliton solution on `ℤ⁴`. -/
def bkpTwoSoliton4D (a₁ a₂ a₃ a₄ c₁ p₁ q₁ c₂ p₂ q₂ : K) (x : ℤ × ℤ × ℤ × ℤ) : K :=
  let η₁ := c₁ * (bkpWaveFactor a₁ p₁ q₁) ^ x.1 *
    (bkpWaveFactor a₂ p₁ q₁) ^ x.2.1 * (bkpWaveFactor a₃ p₁ q₁) ^ x.2.2.1 *
    (bkpWaveFactor a₄ p₁ q₁) ^ x.2.2.2
  let η₂ := c₂ * (bkpWaveFactor a₁ p₂ q₂) ^ x.1 *
    (bkpWaveFactor a₂ p₂ q₂) ^ x.2.1 * (bkpWaveFactor a₃ p₂ q₂) ^ x.2.2.1 *
    (bkpWaveFactor a₄ p₂ q₂) ^ x.2.2.2
  miwaGauge4D a₁ a₂ a₃ a₄ x * (1 + η₁ + η₂ + bkpPhaseShift p₁ q₁ p₂ q₂ * η₁ * η₂)

/-- Opaque helper 1: regrouping `Dᵢ Eᵢ = Xᵢ + Yᵢ` and `Nᵢ Mᵢ = Xᵢ - Yᵢ`. -/
private theorem bkpTwoSoliton_de_to_xy
    (alN alD beN beD gaN gaD N₁ D₁ N₂ D₂ N₃ D₃ M₁ E₁ M₂ E₂ M₃ E₃ X₁ X₂ X₃ Y₁ Y₂ Y₃ : K)
    (hDE1 : D₁ * E₁ = X₁ + Y₁) (hNM1 : N₁ * M₁ = X₁ - Y₁)
    (hDE2 : D₂ * E₂ = X₂ + Y₂) (hNM2 : N₂ * M₂ = X₂ - Y₂)
    (hDE3 : D₃ * E₃ = X₃ + Y₃) (hNM3 : N₃ * M₃ = X₃ - Y₃) :
    alN * beN * gaN * (D₁ * D₂ * D₃ * E₁ * E₂ * E₃ + N₁ * N₂ * N₃ * M₁ * M₂ * M₃) -
      alD * beD * gaN * (N₁ * D₂ * D₃ * M₁ * E₂ * E₃ + D₁ * N₂ * N₃ * E₁ * M₂ * M₃) +
      alD * beN * gaD * (D₁ * N₂ * D₃ * E₁ * M₂ * E₃ + N₁ * D₂ * N₃ * M₁ * E₂ * M₃) -
      alN * beD * gaD * (D₁ * D₂ * N₃ * E₁ * E₂ * M₃ + N₁ * N₂ * D₃ * M₁ * M₂ * E₃) =
    alN * beN * gaN * ((X₁ + Y₁) * (X₂ + Y₂) * (X₃ + Y₃) + (X₁ - Y₁) * (X₂ - Y₂) * (X₃ - Y₃)) -
      alD * beD * gaN * ((X₁ - Y₁) * (X₂ + Y₂) * (X₃ + Y₃) + (X₁ + Y₁) * (X₂ - Y₂) * (X₃ - Y₃)) +
      alD * beN * gaD * ((X₁ + Y₁) * (X₂ - Y₂) * (X₃ + Y₃) + (X₁ - Y₁) * (X₂ + Y₂) * (X₃ - Y₃)) -
      alN * beD * gaD * ((X₁ + Y₁) * (X₂ + Y₂) * (X₃ - Y₃) + (X₁ - Y₁) * (X₂ - Y₂) * (X₃ + Y₃)) := by
  rw [← hDE1, ← hNM1, ← hDE2, ← hNM2, ← hDE3, ← hNM3]
  ring

/-- Opaque helper 2: cancelling the `X₁ X₂ X₃` vacuum term and simplifying the three `X Y Y`
coefficients in `(a₁, a₂, a₃)`. -/
private theorem bkpTwoSoliton_xy_step (a₁ a₂ a₃ X₁ X₂ X₃ Y₁ Y₂ Y₃ : K) :
    (a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃) *
        ((X₁ + Y₁) * (X₂ + Y₂) * (X₃ + Y₃) + (X₁ - Y₁) * (X₂ - Y₂) * (X₃ - Y₃)) -
      (a₁ + a₂) * (a₁ + a₃) * (a₂ - a₃) *
        ((X₁ - Y₁) * (X₂ + Y₂) * (X₃ + Y₃) + (X₁ + Y₁) * (X₂ - Y₂) * (X₃ - Y₃)) +
      (a₁ + a₂) * (a₁ - a₃) * (a₂ + a₃) *
        ((X₁ + Y₁) * (X₂ - Y₂) * (X₃ + Y₃) + (X₁ - Y₁) * (X₂ + Y₂) * (X₃ - Y₃)) -
      (a₁ - a₂) * (a₁ + a₃) * (a₂ + a₃) *
        ((X₁ + Y₁) * (X₂ + Y₂) * (X₃ - Y₃) + (X₁ - Y₁) * (X₂ - Y₂) * (X₃ + Y₃)) =
    2 * ((-4 * a₁ * (a₂ - a₃) * (a₂ + a₃)) * (X₁ * Y₂ * Y₃) +
         (4 * a₂ * (a₁ - a₃) * (a₁ + a₃)) * (Y₁ * X₂ * Y₃) +
         (-4 * a₃ * (a₁ - a₂) * (a₁ + a₂)) * (Y₁ * Y₂ * X₃)) := by
  ring

/-- Opaque helper 3: evaluating the `X Y Y` combination on `Xᵢ = aᵢ⁴ + V aᵢ² + W`,
`Yᵢ = aᵢ (T aᵢ² + U)`. -/
private theorem bkpTwoSoliton_tuvw_step (a₁ a₂ a₃ T U V W : K) :
    2 * ((-4 * a₁ * (a₂ - a₃) * (a₂ + a₃)) *
          ((a₁ ^ 4 + V * a₁ ^ 2 + W) * (a₂ * (T * a₂ ^ 2 + U)) * (a₃ * (T * a₃ ^ 2 + U))) +
         (4 * a₂ * (a₁ - a₃) * (a₁ + a₃)) *
          ((a₁ * (T * a₁ ^ 2 + U)) * (a₂ ^ 4 + V * a₂ ^ 2 + W) * (a₃ * (T * a₃ ^ 2 + U))) +
         (-4 * a₃ * (a₁ - a₂) * (a₁ + a₂)) *
          ((a₁ * (T * a₁ ^ 2 + U)) * (a₂ * (T * a₂ ^ 2 + U)) * (a₃ ^ 4 + V * a₃ ^ 2 + W))) =
    -8 * a₁ * a₂ * a₃ *
      (a₁ - a₂) * (a₁ + a₂) * (a₁ - a₃) * (a₁ + a₃) * (a₂ - a₃) * (a₂ + a₃) *
      (T ^ 2 * W - T * U * V + U ^ 2) := by
  ring

/-- Core symmetric polynomial identity underlying the BKP 2-soliton phase-shift cancellation. -/
private theorem bkpTwoSoliton_sym_factor (a₁ a₂ a₃ S₁ P₁ S₂ P₂ : K) :
    let alN := a₁ - a₂; let alD := a₁ + a₂
    let beN := a₁ - a₃; let beD := a₁ + a₃
    let gaN := a₂ - a₃; let gaD := a₂ + a₃
    let N₁ := a₁ ^ 2 - S₁ * a₁ + P₁; let D₁ := a₁ ^ 2 + S₁ * a₁ + P₁
    let N₂ := a₂ ^ 2 - S₁ * a₂ + P₁; let D₂ := a₂ ^ 2 + S₁ * a₂ + P₁
    let N₃ := a₃ ^ 2 - S₁ * a₃ + P₁; let D₃ := a₃ ^ 2 + S₁ * a₃ + P₁
    let M₁ := a₁ ^ 2 - S₂ * a₁ + P₂; let E₁ := a₁ ^ 2 + S₂ * a₁ + P₂
    let M₂ := a₂ ^ 2 - S₂ * a₂ + P₂; let E₂ := a₂ ^ 2 + S₂ * a₂ + P₂
    let M₃ := a₃ ^ 2 - S₂ * a₃ + P₂; let E₃ := a₃ ^ 2 + S₂ * a₃ + P₂
    alN * beN * gaN * (D₁ * D₂ * D₃ * E₁ * E₂ * E₃ + N₁ * N₂ * N₃ * M₁ * M₂ * M₃) -
      alD * beD * gaN * (N₁ * D₂ * D₃ * M₁ * E₂ * E₃ + D₁ * N₂ * N₃ * E₁ * M₂ * M₃) +
      alD * beN * gaD * (D₁ * N₂ * D₃ * E₁ * M₂ * E₃ + N₁ * D₂ * N₃ * M₁ * E₂ * M₃) -
      alN * beD * gaD * (D₁ * D₂ * N₃ * E₁ * E₂ * M₃ + N₁ * N₂ * D₃ * M₁ * M₂ * E₃) =
    8 * S₁ * S₂ * a₁ * a₂ * a₃ *
      (a₁ - a₂) * (a₁ + a₂) * (a₁ - a₃) * (a₁ + a₃) * (a₂ - a₃) * (a₂ + a₃) *
      ((P₁ - P₂) ^ 2 + (S₁ * P₂ + S₂ * P₁) * (S₁ + S₂)) := by
  dsimp only
  have h1 := bkpTwoSoliton_de_to_xy (a₁ - a₂) (a₁ + a₂) (a₁ - a₃) (a₁ + a₃) (a₂ - a₃) (a₂ + a₃)
    (a₁ ^ 2 - S₁ * a₁ + P₁) (a₁ ^ 2 + S₁ * a₁ + P₁)
    (a₂ ^ 2 - S₁ * a₂ + P₁) (a₂ ^ 2 + S₁ * a₂ + P₁)
    (a₃ ^ 2 - S₁ * a₃ + P₁) (a₃ ^ 2 + S₁ * a₃ + P₁)
    (a₁ ^ 2 - S₂ * a₁ + P₂) (a₁ ^ 2 + S₂ * a₁ + P₂)
    (a₂ ^ 2 - S₂ * a₂ + P₂) (a₂ ^ 2 + S₂ * a₂ + P₂)
    (a₃ ^ 2 - S₂ * a₃ + P₂) (a₃ ^ 2 + S₂ * a₃ + P₂)
    (a₁ ^ 4 + (P₁ + P₂ + S₁ * S₂) * a₁ ^ 2 + P₁ * P₂)
    (a₂ ^ 4 + (P₁ + P₂ + S₁ * S₂) * a₂ ^ 2 + P₁ * P₂)
    (a₃ ^ 4 + (P₁ + P₂ + S₁ * S₂) * a₃ ^ 2 + P₁ * P₂)
    (a₁ * ((S₁ + S₂) * a₁ ^ 2 + (S₁ * P₂ + S₂ * P₁)))
    (a₂ * ((S₁ + S₂) * a₂ ^ 2 + (S₁ * P₂ + S₂ * P₁)))
    (a₃ * ((S₁ + S₂) * a₃ ^ 2 + (S₁ * P₂ + S₂ * P₁)))
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  have h2 := bkpTwoSoliton_xy_step a₁ a₂ a₃
    (a₁ ^ 4 + (P₁ + P₂ + S₁ * S₂) * a₁ ^ 2 + P₁ * P₂)
    (a₂ ^ 4 + (P₁ + P₂ + S₁ * S₂) * a₂ ^ 2 + P₁ * P₂)
    (a₃ ^ 4 + (P₁ + P₂ + S₁ * S₂) * a₃ ^ 2 + P₁ * P₂)
    (a₁ * ((S₁ + S₂) * a₁ ^ 2 + (S₁ * P₂ + S₂ * P₁)))
    (a₂ * ((S₁ + S₂) * a₂ ^ 2 + (S₁ * P₂ + S₂ * P₁)))
    (a₃ * ((S₁ + S₂) * a₃ ^ 2 + (S₁ * P₂ + S₂ * P₁)))
  have h3 := bkpTwoSoliton_tuvw_step a₁ a₂ a₃ (S₁ + S₂) (S₁ * P₂ + S₂ * P₁) (P₁ + P₂ + S₁ * S₂) (P₁ * P₂)
  have h4 :
      -((S₁ + S₂) ^ 2 * (P₁ * P₂) - (S₁ + S₂) * (S₁ * P₂ + S₂ * P₁) * (P₁ + P₂ + S₁ * S₂) +
          (S₁ * P₂ + S₂ * P₁) ^ 2) =
        S₁ * S₂ * ((P₁ - P₂) ^ 2 + (S₁ * P₂ + S₂ * P₁) * (S₁ + S₂)) := by ring
  rw [h1, h2, h3]
  have h5 : ∀ (A B Y Z : K), -Y = B * Z → -8 * A * Y = 8 * B * A * Z := fun A B Y Z h ↦ by
    linear_combination 8 * A * h
  have h6 := h5
    (a₁ * a₂ * a₃ * (a₁ - a₂) * (a₁ + a₂) * (a₁ - a₃) * (a₁ + a₃) * (a₂ - a₃) * (a₂ + a₃))
    (S₁ * S₂) _ _ h4
  have hL : -8 * a₁ * a₂ * a₃ * (a₁ - a₂) * (a₁ + a₂) * (a₁ - a₃) * (a₁ + a₃) *
      (a₂ - a₃) * (a₂ + a₃) =
      -8 * (a₁ * a₂ * a₃ * (a₁ - a₂) * (a₁ + a₂) * (a₁ - a₃) * (a₁ + a₃) *
        (a₂ - a₃) * (a₂ + a₃)) := by ring
  have hR : 8 * S₁ * S₂ * a₁ * a₂ * a₃ * (a₁ - a₂) * (a₁ + a₂) * (a₁ - a₃) * (a₁ + a₃) *
      (a₂ - a₃) * (a₂ + a₃) =
      8 * (S₁ * S₂) * (a₁ * a₂ * a₃ * (a₁ - a₂) * (a₁ + a₂) * (a₁ - a₃) * (a₁ + a₃) *
        (a₂ - a₃) * (a₂ + a₃)) := by ring
  rw [hL, hR]
  exact h6

/-- Opaque helper 4: combining `C_AN = Q * AD` and `C_AD = -Q * AN` into the rational cross-term
identity with zero polynomial expansion. -/
private theorem bkpTwoSoliton_frac_cancel
    (alN alD beN beD gaN gaD N₁ D₁ N₂ D₂ N₃ D₃ M₁ E₁ M₂ E₂ M₃ E₃ AN AD Q : K)
    (halD : alD ≠ 0) (hbeD : beD ≠ 0) (hgaD : gaD ≠ 0)
    (hD1 : D₁ ≠ 0) (hD2 : D₂ ≠ 0) (hD3 : D₃ ≠ 0)
    (hE1 : E₁ ≠ 0) (hE2 : E₂ ≠ 0) (hE3 : E₃ ≠ 0) (hAD : AD ≠ 0)
    (h1 :
      alN * beN * gaN * (D₁ * D₂ * D₃ * E₁ * E₂ * E₃ + N₁ * N₂ * N₃ * M₁ * M₂ * M₃) -
        alD * beD * gaN * (N₁ * D₂ * D₃ * M₁ * E₂ * E₃ + D₁ * N₂ * N₃ * E₁ * M₂ * M₃) +
        alD * beN * gaD * (D₁ * N₂ * D₃ * E₁ * M₂ * E₃ + N₁ * D₂ * N₃ * M₁ * E₂ * M₃) -
        alN * beD * gaD * (D₁ * D₂ * N₃ * E₁ * E₂ * M₃ + N₁ * N₂ * D₃ * M₁ * M₂ * E₃) = Q * AD)
    (h2 :
      alN * beN * gaN * (D₁ * D₂ * D₃ * M₁ * M₂ * M₃ + N₁ * N₂ * N₃ * E₁ * E₂ * E₃) -
        alD * beD * gaN * (N₁ * D₂ * D₃ * E₁ * M₂ * M₃ + D₁ * N₂ * N₃ * M₁ * E₂ * E₃) +
        alD * beN * gaD * (D₁ * N₂ * D₃ * M₁ * E₂ * M₃ + N₁ * D₂ * N₃ * E₁ * M₂ * E₃) -
        alN * beD * gaD * (D₁ * D₂ * N₃ * M₁ * M₂ * E₃ + N₁ * N₂ * D₃ * E₁ * E₂ * M₃) = -Q * AN) :
    (alN / alD) * (beN / beD) * (gaN / gaD) *
        ((1 + (N₁ / D₁) * (N₂ / D₂) * (N₃ / D₃) * (M₁ / E₁) * (M₂ / E₂) * (M₃ / E₃)) * (AN / AD) +
          (N₁ / D₁) * (N₂ / D₂) * (N₃ / D₃) + (M₁ / E₁) * (M₂ / E₂) * (M₃ / E₃)) -
      (gaN / gaD) *
        (((N₁ / D₁) * (M₁ / E₁) + (N₂ / D₂) * (N₃ / D₃) * (M₂ / E₂) * (M₃ / E₃)) * (AN / AD) +
          (N₁ / D₁) * (M₂ / E₂) * (M₃ / E₃) + (M₁ / E₁) * (N₂ / D₂) * (N₃ / D₃)) +
      (beN / beD) *
        (((N₂ / D₂) * (M₂ / E₂) + (N₁ / D₁) * (N₃ / D₃) * (M₁ / E₁) * (M₃ / E₃)) * (AN / AD) +
          (N₂ / D₂) * (M₁ / E₁) * (M₃ / E₃) + (M₂ / E₂) * (N₁ / D₁) * (N₃ / D₃)) -
      (alN / alD) *
        (((N₃ / D₃) * (M₃ / E₃) + (N₁ / D₁) * (N₂ / D₂) * (M₁ / E₁) * (M₂ / E₂)) * (AN / AD) +
          (N₃ / D₃) * (M₁ / E₁) * (M₂ / E₂) + (M₃ / E₃) * (N₁ / D₁) * (N₂ / D₂)) = 0 := by
  field_simp [halD, hbeD, hgaD, hD1, hD2, hD3, hE1, hE2, hE3, hAD]
  linear_combination AN * h1 + AD * h2

/-- The `η₁ η₂` cross-term identity for the BKP 2-soliton. -/
theorem bkpTwoSoliton_cross_identity {a₁ a₂ a₃ p₁ q₁ p₂ q₂ : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp23 : a₂ + a₃ ≠ 0)
    (h1p₁ : a₁ + p₁ ≠ 0) (h1q₁ : a₁ + q₁ ≠ 0)
    (h2p₁ : a₂ + p₁ ≠ 0) (h2q₁ : a₂ + q₁ ≠ 0)
    (h3p₁ : a₃ + p₁ ≠ 0) (h3q₁ : a₃ + q₁ ≠ 0)
    (h1p₂ : a₁ + p₂ ≠ 0) (h1q₂ : a₁ + q₂ ≠ 0)
    (h2p₂ : a₂ + p₂ ≠ 0) (h2q₂ : a₂ + q₂ ≠ 0)
    (h3p₂ : a₃ + p₂ ≠ 0) (h3q₂ : a₃ + q₂ ≠ 0)
    (hAD1 : p₁ + p₂ ≠ 0) (hAD2 : p₁ + q₂ ≠ 0) (hAD3 : q₁ + p₂ ≠ 0) (hAD4 : q₁ + q₂ ≠ 0) :
    let w₁ := bkpWaveFactor a₁ p₁ q₁
    let w₂ := bkpWaveFactor a₂ p₁ q₁
    let w₃ := bkpWaveFactor a₃ p₁ q₁
    let u₁ := bkpWaveFactor a₁ p₂ q₂
    let u₂ := bkpWaveFactor a₂ p₂ q₂
    let u₃ := bkpWaveFactor a₃ p₂ q₂
    let A := bkpPhaseShift p₁ q₁ p₂ q₂
    miwaAlpha a₁ a₂ * miwaAlpha a₁ a₃ * miwaAlpha a₂ a₃ *
        ((1 + w₁ * w₂ * w₃ * u₁ * u₂ * u₃) * A + w₁ * w₂ * w₃ + u₁ * u₂ * u₃) -
      miwaAlpha a₂ a₃ *
        ((w₁ * u₁ + w₂ * w₃ * u₂ * u₃) * A + w₁ * u₂ * u₃ + u₁ * w₂ * w₃) +
      miwaAlpha a₁ a₃ *
        ((w₂ * u₂ + w₁ * w₃ * u₁ * u₃) * A + w₂ * u₁ * u₃ + u₂ * w₁ * w₃) -
      miwaAlpha a₁ a₂ *
        ((w₃ * u₃ + w₁ * w₂ * u₁ * u₂) * A + w₃ * u₁ * u₂ + u₃ * w₁ * w₂) = 0 := by
  dsimp only
  unfold miwaAlpha bkpWaveFactor bkpPhaseShift
  have hd1 : (a₁ + p₁) * (a₁ + q₁) ≠ 0 := mul_ne_zero h1p₁ h1q₁
  have hd2 : (a₂ + p₁) * (a₂ + q₁) ≠ 0 := mul_ne_zero h2p₁ h2q₁
  have hd3 : (a₃ + p₁) * (a₃ + q₁) ≠ 0 := mul_ne_zero h3p₁ h3q₁
  have he1 : (a₁ + p₂) * (a₁ + q₂) ≠ 0 := mul_ne_zero h1p₂ h1q₂
  have he2 : (a₂ + p₂) * (a₂ + q₂) ≠ 0 := mul_ne_zero h2p₂ h2q₂
  have he3 : (a₃ + p₂) * (a₃ + q₂) ≠ 0 := mul_ne_zero h3p₂ h3q₂
  have hAD : (p₁ + p₂) * (p₁ + q₂) * (q₁ + p₂) * (q₁ + q₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hAD1 hAD2) hAD3) hAD4
  have eN1 : (a₁ - p₁) * (a₁ - q₁) = a₁ ^ 2 - (p₁ + q₁) * a₁ + p₁ * q₁ := by ring
  have eD1 : (a₁ + p₁) * (a₁ + q₁) = a₁ ^ 2 + (p₁ + q₁) * a₁ + p₁ * q₁ := by ring
  have eN2 : (a₂ - p₁) * (a₂ - q₁) = a₂ ^ 2 - (p₁ + q₁) * a₂ + p₁ * q₁ := by ring
  have eD2 : (a₂ + p₁) * (a₂ + q₁) = a₂ ^ 2 + (p₁ + q₁) * a₂ + p₁ * q₁ := by ring
  have eN3 : (a₃ - p₁) * (a₃ - q₁) = a₃ ^ 2 - (p₁ + q₁) * a₃ + p₁ * q₁ := by ring
  have eD3 : (a₃ + p₁) * (a₃ + q₁) = a₃ ^ 2 + (p₁ + q₁) * a₃ + p₁ * q₁ := by ring
  have eM1 : (a₁ - p₂) * (a₁ - q₂) = a₁ ^ 2 - (p₂ + q₂) * a₁ + p₂ * q₂ := by ring
  have eE1 : (a₁ + p₂) * (a₁ + q₂) = a₁ ^ 2 + (p₂ + q₂) * a₁ + p₂ * q₂ := by ring
  have eM2 : (a₂ - p₂) * (a₂ - q₂) = a₂ ^ 2 - (p₂ + q₂) * a₂ + p₂ * q₂ := by ring
  have eE2 : (a₂ + p₂) * (a₂ + q₂) = a₂ ^ 2 + (p₂ + q₂) * a₂ + p₂ * q₂ := by ring
  have eM3 : (a₃ - p₂) * (a₃ - q₂) = a₃ ^ 2 - (p₂ + q₂) * a₃ + p₂ * q₂ := by ring
  have eE3 : (a₃ + p₂) * (a₃ + q₂) = a₃ ^ 2 + (p₂ + q₂) * a₃ + p₂ * q₂ := by ring
  have eAN : (p₁ - p₂) * (p₁ - q₂) * (q₁ - p₂) * (q₁ - q₂) =
      (p₁ * q₁ - p₂ * q₂) ^ 2 + ((p₁ + q₁) * (p₂ * q₂) - (p₂ + q₂) * (p₁ * q₁)) * ((p₁ + q₁) - (p₂ + q₂)) := by ring
  have eAD : (p₁ + p₂) * (p₁ + q₂) * (q₁ + p₂) * (q₁ + q₂) =
      (p₁ * q₁ - p₂ * q₂) ^ 2 + ((p₁ + q₁) * (p₂ * q₂) + (p₂ + q₂) * (p₁ * q₁)) * ((p₁ + q₁) + (p₂ + q₂)) := by ring
  rw [eD1] at hd1; rw [eD2] at hd2; rw [eD3] at hd3
  rw [eE1] at he1; rw [eE2] at he2; rw [eE3] at he3
  rw [eAD] at hAD
  rw [eN1, eD1, eN2, eD2, eN3, eD3, eM1, eE1, eM2, eE2, eM3, eE3, eAN, eAD]
  refine bkpTwoSoliton_frac_cancel (a₁ - a₂) (a₁ + a₂) (a₁ - a₃) (a₁ + a₃) (a₂ - a₃) (a₂ + a₃)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (8 * (p₁ + q₁) * (p₂ + q₂) * a₁ * a₂ * a₃ *
      (a₁ - a₂) * (a₁ + a₂) * (a₁ - a₃) * (a₁ + a₃) * (a₂ - a₃) * (a₂ + a₃))
    hp12 hp13 hp23 hd1 hd2 hd3 he1 he2 he3 hAD
    (bkpTwoSoliton_sym_factor a₁ a₂ a₃ (p₁ + q₁) (p₁ * q₁) (p₂ + q₂) (p₂ * q₂)) ?_
  have h2_raw := bkpTwoSoliton_sym_factor a₁ a₂ a₃ (p₁ + q₁) (p₁ * q₁) (-(p₂ + q₂)) (p₂ * q₂)
  dsimp only at h2_raw
  have hm1 : a₁ ^ 2 - -(p₂ + q₂) * a₁ + p₂ * q₂ = a₁ ^ 2 + (p₂ + q₂) * a₁ + p₂ * q₂ := by ring
  have he1' : a₁ ^ 2 + -(p₂ + q₂) * a₁ + p₂ * q₂ = a₁ ^ 2 - (p₂ + q₂) * a₁ + p₂ * q₂ := by ring
  have hm2 : a₂ ^ 2 - -(p₂ + q₂) * a₂ + p₂ * q₂ = a₂ ^ 2 + (p₂ + q₂) * a₂ + p₂ * q₂ := by ring
  have he2' : a₂ ^ 2 + -(p₂ + q₂) * a₂ + p₂ * q₂ = a₂ ^ 2 - (p₂ + q₂) * a₂ + p₂ * q₂ := by ring
  have hm3 : a₃ ^ 2 - -(p₂ + q₂) * a₃ + p₂ * q₂ = a₃ ^ 2 + (p₂ + q₂) * a₃ + p₂ * q₂ := by ring
  have he3' : a₃ ^ 2 + -(p₂ + q₂) * a₃ + p₂ * q₂ = a₃ ^ 2 - (p₂ + q₂) * a₃ + p₂ * q₂ := by ring
  have han : (p₁ * q₁ - p₂ * q₂) ^ 2 +
      ((p₁ + q₁) * (p₂ * q₂) + -(p₂ + q₂) * (p₁ * q₁)) * ((p₁ + q₁) + -(p₂ + q₂)) =
      (p₁ * q₁ - p₂ * q₂) ^ 2 +
      ((p₁ + q₁) * (p₂ * q₂) - (p₂ + q₂) * (p₁ * q₁)) * ((p₁ + q₁) - (p₂ + q₂)) := by ring
  rw [hm1, he1', hm2, he2', hm3, he3', han] at h2_raw
  have hneg : ∀ (s₁ s₂ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ Z : K),
      8 * s₁ * -s₂ * x₁ * x₂ * x₃ * x₄ * x₅ * x₆ * x₇ * x₈ * x₉ * Z =
        -(8 * s₁ * s₂ * x₁ * x₂ * x₃ * x₄ * x₅ * x₆ * x₇ * x₈ * x₉) * Z :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  exact h2_raw.trans (hneg (p₁ + q₁) (p₂ + q₂) a₁ a₂ a₃
    (a₁ - a₂) (a₁ + a₂) (a₁ - a₃) (a₁ + a₃) (a₂ - a₃) (a₂ + a₃) _)

/-- **Exact 3D 2-soliton solution of `u0MiwaPoly 1 (-1)` on `ℤ³`**. -/
theorem isLatticeSol3D_bkpTwoSoliton {a₁ a₂ a₃ c₁ p₁ q₁ c₂ p₂ q₂ : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp23 : a₂ + a₃ ≠ 0)
    (hm12 : a₁ - a₂ ≠ 0) (hm13 : a₁ - a₃ ≠ 0) (hm23 : a₂ - a₃ ≠ 0)
    (h1p₁ : a₁ + p₁ ≠ 0) (h1q₁ : a₁ + q₁ ≠ 0) (h1pm₁ : a₁ - p₁ ≠ 0) (h1qm₁ : a₁ - q₁ ≠ 0)
    (h2p₁ : a₂ + p₁ ≠ 0) (h2q₁ : a₂ + q₁ ≠ 0) (h2pm₁ : a₂ - p₁ ≠ 0) (h2qm₁ : a₂ - q₁ ≠ 0)
    (h3p₁ : a₃ + p₁ ≠ 0) (h3q₁ : a₃ + q₁ ≠ 0) (h3pm₁ : a₃ - p₁ ≠ 0) (h3qm₁ : a₃ - q₁ ≠ 0)
    (h1p₂ : a₁ + p₂ ≠ 0) (h1q₂ : a₁ + q₂ ≠ 0) (h1pm₂ : a₁ - p₂ ≠ 0) (h1qm₂ : a₁ - q₂ ≠ 0)
    (h2p₂ : a₂ + p₂ ≠ 0) (h2q₂ : a₂ + q₂ ≠ 0) (h2pm₂ : a₂ - p₂ ≠ 0) (h2qm₂ : a₂ - q₂ ≠ 0)
    (h3p₂ : a₃ + p₂ ≠ 0) (h3q₂ : a₃ + q₂ ≠ 0) (h3pm₂ : a₃ - p₂ ≠ 0) (h3qm₂ : a₃ - q₂ ≠ 0)
    (hAD1 : p₁ + p₂ ≠ 0) (hAD2 : p₁ + q₂ ≠ 0) (hAD3 : q₁ + p₂ ≠ 0) (hAD4 : q₁ + q₂ ≠ 0) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (bkpTwoSoliton a₁ a₂ a₃ c₁ p₁ q₁ c₂ p₂ q₂) := by
  rw [show bkpTwoSoliton a₁ a₂ a₃ c₁ p₁ q₁ c₂ p₂ q₂ = fun x ↦ miwaGauge a₁ a₂ a₃ x *
      (1 + c₁ * (bkpWaveFactor a₁ p₁ q₁) ^ x.1 *
          (bkpWaveFactor a₂ p₁ q₁) ^ x.2.1 * (bkpWaveFactor a₃ p₁ q₁) ^ x.2.2 +
        c₂ * (bkpWaveFactor a₁ p₂ q₂) ^ x.1 *
          (bkpWaveFactor a₂ p₂ q₂) ^ x.2.1 * (bkpWaveFactor a₃ p₂ q₂) ^ x.2.2 +
        bkpPhaseShift p₁ q₁ p₂ q₂ *
          (c₁ * (bkpWaveFactor a₁ p₁ q₁) ^ x.1 *
            (bkpWaveFactor a₂ p₁ q₁) ^ x.2.1 * (bkpWaveFactor a₃ p₁ q₁) ^ x.2.2) *
          (c₂ * (bkpWaveFactor a₁ p₂ q₂) ^ x.1 *
            (bkpWaveFactor a₂ p₂ q₂) ^ x.2.1 * (bkpWaveFactor a₃ p₂ q₂) ^ x.2.2)) from rfl]
  rw [isLatticeSol3D_miwaGauge_iff hp12 hp13 hp23 hm12 hm13 hm23]
  intro i j k
  set w₁ := bkpWaveFactor a₁ p₁ q₁
  set w₂ := bkpWaveFactor a₂ p₁ q₁
  set w₃ := bkpWaveFactor a₃ p₁ q₁
  set u₁ := bkpWaveFactor a₁ p₂ q₂
  set u₂ := bkpWaveFactor a₂ p₂ q₂
  set u₃ := bkpWaveFactor a₃ p₂ q₂
  set A := bkpPhaseShift p₁ q₁ p₂ q₂
  have hw1 : w₁ ≠ 0 := div_ne_zero (mul_ne_zero h1pm₁ h1qm₁) (mul_ne_zero h1p₁ h1q₁)
  have hw2 : w₂ ≠ 0 := div_ne_zero (mul_ne_zero h2pm₁ h2qm₁) (mul_ne_zero h2p₁ h2q₁)
  have hw3 : w₃ ≠ 0 := div_ne_zero (mul_ne_zero h3pm₁ h3qm₁) (mul_ne_zero h3p₁ h3q₁)
  have hu1 : u₁ ≠ 0 := div_ne_zero (mul_ne_zero h1pm₂ h1qm₂) (mul_ne_zero h1p₂ h1q₂)
  have hu2 : u₂ ≠ 0 := div_ne_zero (mul_ne_zero h2pm₂ h2qm₂) (mul_ne_zero h2p₂ h2q₂)
  have hu3 : u₃ ≠ 0 := div_ne_zero (mul_ne_zero h3pm₂ h3qm₂) (mul_ne_zero h3p₂ h3q₂)
  have ew1 : w₁ ^ (i + 1) = w₁ ^ i * w₁ := by rw [zpow_add₀ hw1, zpow_one]
  have ew2 : w₂ ^ (j + 1) = w₂ ^ j * w₂ := by rw [zpow_add₀ hw2, zpow_one]
  have ew3 : w₃ ^ (k + 1) = w₃ ^ k * w₃ := by rw [zpow_add₀ hw3, zpow_one]
  have eu1 : u₁ ^ (i + 1) = u₁ ^ i * u₁ := by rw [zpow_add₀ hu1, zpow_one]
  have eu2 : u₂ ^ (j + 1) = u₂ ^ j * u₂ := by rw [zpow_add₀ hu2, zpow_one]
  have eu3 : u₃ ^ (k + 1) = u₃ ^ k * u₃ := by rw [zpow_add₀ hu3, zpow_one]
  dsimp only
  rw [ew1, ew2, ew3, eu1, eu2, eu3]
  set η₁ := c₁ * w₁ ^ i * w₂ ^ j * w₃ ^ k
  set η₂ := c₂ * u₁ ^ i * u₂ ^ j * u₃ ^ k
  have hvac := miwaAlpha_vacuum_identity hp12 hp13 hp23
  have hlin1 := bkpOneSoliton_linear_identity hp12 hp13 hp23 h1p₁ h1q₁ h2p₁ h2q₁ h3p₁ h3q₁
  have hlin2 := bkpOneSoliton_linear_identity hp12 hp13 hp23 h1p₂ h1q₂ h2p₂ h2q₂ h3p₂ h3q₂
  have hcross := bkpTwoSoliton_cross_identity hp12 hp13 hp23
    h1p₁ h1q₁ h2p₁ h2q₁ h3p₁ h3q₁ h1p₂ h1q₂ h2p₂ h2q₂ h3p₂ h3q₂ hAD1 hAD2 hAD3 hAD4
  dsimp only at hcross
  linear_combination
    (1 + w₁ * w₂ * w₃ * η₁ ^ 2 + u₁ * u₂ * u₃ * η₂ ^ 2 +
      A ^ 2 * w₁ * w₂ * w₃ * u₁ * u₂ * u₃ * η₁ ^ 2 * η₂ ^ 2) * hvac +
    (η₁ + A * u₁ * u₂ * u₃ * η₁ * η₂ ^ 2) * hlin1 +
    (η₂ + A * w₁ * w₂ * w₃ * η₁ ^ 2 * η₂) * hlin2 +
    (η₁ * η₂) * hcross

/-- **Exact 4D 2-soliton solution of `u0MiwaPoly 1 (-1)` on `ℤ⁴`**. -/
theorem isLatticeSol4D_bkpTwoSoliton {a₁ a₂ a₃ a₄ c₁ p₁ q₁ c₂ p₂ q₂ : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp14 : a₁ + a₄ ≠ 0)
    (hp23 : a₂ + a₃ ≠ 0) (hp24 : a₂ + a₄ ≠ 0) (hp34 : a₃ + a₄ ≠ 0)
    (hm12 : a₁ - a₂ ≠ 0) (hm13 : a₁ - a₃ ≠ 0) (hm14 : a₁ - a₄ ≠ 0)
    (hm23 : a₂ - a₃ ≠ 0) (hm24 : a₂ - a₄ ≠ 0) (hm34 : a₃ - a₄ ≠ 0)
    (h1p₁ : a₁ + p₁ ≠ 0) (h1q₁ : a₁ + q₁ ≠ 0) (h1pm₁ : a₁ - p₁ ≠ 0) (h1qm₁ : a₁ - q₁ ≠ 0)
    (h2p₁ : a₂ + p₁ ≠ 0) (h2q₁ : a₂ + q₁ ≠ 0) (h2pm₁ : a₂ - p₁ ≠ 0) (h2qm₁ : a₂ - q₁ ≠ 0)
    (h3p₁ : a₃ + p₁ ≠ 0) (h3q₁ : a₃ + q₁ ≠ 0) (h3pm₁ : a₃ - p₁ ≠ 0) (h3qm₁ : a₃ - q₁ ≠ 0)
    (h4p₁ : a₄ + p₁ ≠ 0) (h4q₁ : a₄ + q₁ ≠ 0) (h4pm₁ : a₄ - p₁ ≠ 0) (h4qm₁ : a₄ - q₁ ≠ 0)
    (h1p₂ : a₁ + p₂ ≠ 0) (h1q₂ : a₁ + q₂ ≠ 0) (h1pm₂ : a₁ - p₂ ≠ 0) (h1qm₂ : a₁ - q₂ ≠ 0)
    (h2p₂ : a₂ + p₂ ≠ 0) (h2q₂ : a₂ + q₂ ≠ 0) (h2pm₂ : a₂ - p₂ ≠ 0) (h2qm₂ : a₂ - q₂ ≠ 0)
    (h3p₂ : a₃ + p₂ ≠ 0) (h3q₂ : a₃ + q₂ ≠ 0) (h3pm₂ : a₃ - p₂ ≠ 0) (h3qm₂ : a₃ - q₂ ≠ 0)
    (h4p₂ : a₄ + p₂ ≠ 0) (h4q₂ : a₄ + q₂ ≠ 0) (h4pm₂ : a₄ - p₂ ≠ 0) (h4qm₂ : a₄ - q₂ ≠ 0)
    (hAD1 : p₁ + p₂ ≠ 0) (hAD2 : p₁ + q₂ ≠ 0) (hAD3 : q₁ + p₂ ≠ 0) (hAD4 : q₁ + q₂ ≠ 0) :
    IsLatticeSol4D (u0MiwaPoly (1 : K) (-1)) (bkpTwoSoliton4D a₁ a₂ a₃ a₄ c₁ p₁ q₁ c₂ p₂ q₂) := by
  have ha12 : miwaAlpha a₁ a₂ ≠ 0 := div_ne_zero hm12 hp12
  have ha13 : miwaAlpha a₁ a₃ ≠ 0 := div_ne_zero hm13 hp13
  have ha14 : miwaAlpha a₁ a₄ ≠ 0 := div_ne_zero hm14 hp14
  have ha23 : miwaAlpha a₂ a₃ ≠ 0 := div_ne_zero hm23 hp23
  have ha24 : miwaAlpha a₂ a₄ ≠ 0 := div_ne_zero hm24 hp24
  have ha34 : miwaAlpha a₃ a₄ ≠ 0 := div_ne_zero hm34 hp34
  refine ⟨fun l ↦ ?_, fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · have h3 := isLatticeSol3D_bkpTwoSoliton
      (c₁ := c₁ * (bkpWaveFactor a₄ p₁ q₁) ^ l) (c₂ := c₂ * (bkpWaveFactor a₄ p₂ q₂) ^ l)
      hp12 hp13 hp23 hm12 hm13 hm23
      h1p₁ h1q₁ h1pm₁ h1qm₁ h2p₁ h2q₁ h2pm₁ h2qm₁ h3p₁ h3q₁ h3pm₁ h3qm₁
      h1p₂ h1q₂ h1pm₂ h1qm₂ h2p₂ h2q₂ h2pm₂ h2qm₂ h3p₂ h3q₂ h3pm₂ h3qm₂
      hAD1 hAD2 hAD3 hAD4
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero l ha14) (zpow_ne_zero l ha24) (zpow_ne_zero l ha34) h3
    convert hexp using 1
    funext x
    dsimp only [bkpTwoSoliton4D, bkpTwoSoliton]
    rw [miwaGauge4D_slice_1 l hp14 hp24 hp34 hm14 hm24 hm34]
    ring
  · have h3 := isLatticeSol3D_bkpTwoSoliton
      (c₁ := c₁ * (bkpWaveFactor a₃ p₁ q₁) ^ k) (c₂ := c₂ * (bkpWaveFactor a₃ p₂ q₂) ^ k)
      hp12 hp14 hp24 hm12 hm14 hm24
      h1p₁ h1q₁ h1pm₁ h1qm₁ h2p₁ h2q₁ h2pm₁ h2qm₁ h4p₁ h4q₁ h4pm₁ h4qm₁
      h1p₂ h1q₂ h1pm₂ h1qm₂ h2p₂ h2q₂ h2pm₂ h2qm₂ h4p₂ h4q₂ h4pm₂ h4qm₂
      hAD1 hAD2 hAD3 hAD4
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero k ha13) (zpow_ne_zero k ha23) (zpow_ne_zero k ha34) h3
    convert hexp using 1
    funext x
    dsimp only [bkpTwoSoliton4D, bkpTwoSoliton]
    rw [miwaGauge4D_slice_2 k]
    ring
  · have h3 := isLatticeSol3D_bkpTwoSoliton
      (c₁ := c₁ * (bkpWaveFactor a₂ p₁ q₁) ^ j) (c₂ := c₂ * (bkpWaveFactor a₂ p₂ q₂) ^ j)
      hp13 hp14 hp34 hm13 hm14 hm34
      h1p₁ h1q₁ h1pm₁ h1qm₁ h3p₁ h3q₁ h3pm₁ h3qm₁ h4p₁ h4q₁ h4pm₁ h4qm₁
      h1p₂ h1q₂ h1pm₂ h1qm₂ h3p₂ h3q₂ h3pm₂ h3qm₂ h4p₂ h4q₂ h4pm₂ h4qm₂
      hAD1 hAD2 hAD3 hAD4
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero j ha12) (zpow_ne_zero j ha23) (zpow_ne_zero j ha24) h3
    convert hexp using 1
    funext x
    dsimp only [bkpTwoSoliton4D, bkpTwoSoliton]
    rw [miwaGauge4D_slice_3 j]
    ring
  · have h3 := isLatticeSol3D_bkpTwoSoliton
      (c₁ := c₁ * (bkpWaveFactor a₁ p₁ q₁) ^ i) (c₂ := c₂ * (bkpWaveFactor a₁ p₂ q₂) ^ i)
      hp23 hp24 hp34 hm23 hm24 hm34
      h2p₁ h2q₁ h2pm₁ h2qm₁ h3p₁ h3q₁ h3pm₁ h3qm₁ h4p₁ h4q₁ h4pm₁ h4qm₁
      h2p₂ h2q₂ h2pm₂ h2qm₂ h3p₂ h3q₂ h3pm₂ h3qm₂ h4p₂ h4q₂ h4pm₂ h4qm₂
      hAD1 hAD2 hAD3 hAD4
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero i ha12) (zpow_ne_zero i ha13) (zpow_ne_zero i ha14) h3
    convert hexp using 1
    funext x
    dsimp only [bkpTwoSoliton4D, bkpTwoSoliton]
    rw [miwaGauge4D_slice_4 i]
    ring

/-! ### Rational / polynomial solution families of `M_{1, -1}` (3D and 4D) -/

/-- Degenerate rational 1-soliton solution of Miwa BKP on `ℤ³`:
`miwaGauge a₁ a₂ a₃ (i, j, k) * (c₀ + d * (a₁ i + a₂ j + a₃ k))`. -/
def bkpRationalSol (a₁ a₂ a₃ c₀ d : K) (x : ℤ × ℤ × ℤ) : K :=
  miwaGauge a₁ a₂ a₃ x * (c₀ + d * (a₁ * (x.1 : K) + a₂ * (x.2.1 : K) + a₃ * (x.2.2 : K)))

/-- Inverse-parameter rational 1-soliton solution of Miwa BKP on `ℤ³`:
`miwaGauge a₁ a₂ a₃ (i, j, k) * (c₀ + d * (i / a₁ + j / a₂ + k / a₃))`. -/
def bkpRationalSolInv (a₁ a₂ a₃ c₀ d : K) (x : ℤ × ℤ × ℤ) : K :=
  miwaGauge a₁ a₂ a₃ x * (c₀ + d * ((x.1 : K) / a₁ + (x.2.1 : K) / a₂ + (x.2.2 : K) / a₃))

/-- Degenerate rational 1-soliton solution of Miwa BKP on `ℤ⁴`. -/
def bkpRationalSol4D (a₁ a₂ a₃ a₄ c₀ d : K) (x : ℤ × ℤ × ℤ × ℤ) : K :=
  miwaGauge4D a₁ a₂ a₃ a₄ x *
    (c₀ + d * (a₁ * (x.1 : K) + a₂ * (x.2.1 : K) + a₃ * (x.2.2.1 : K) + a₄ * (x.2.2.2 : K)))

/-- **Exact 3D rational/polynomial solution of `u0MiwaPoly 1 (-1)`**:
linear tau factor `c₀ + d (a₁ i + a₂ j + a₃ k)` dressed by `miwaGauge a₁ a₂ a₃`. -/
theorem isLatticeSol3D_bkpRationalSol {a₁ a₂ a₃ c₀ d : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp23 : a₂ + a₃ ≠ 0)
    (hm12 : a₁ - a₂ ≠ 0) (hm13 : a₁ - a₃ ≠ 0) (hm23 : a₂ - a₃ ≠ 0) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (bkpRationalSol a₁ a₂ a₃ c₀ d) := by
  rw [show bkpRationalSol a₁ a₂ a₃ c₀ d = fun x ↦ miwaGauge a₁ a₂ a₃ x *
      (c₀ + d * (a₁ * (x.1 : K) + a₂ * (x.2.1 : K) + a₃ * (x.2.2 : K))) from rfl]
  rw [isLatticeSol3D_miwaGauge_iff hp12 hp13 hp23 hm12 hm13 hm23]
  intro i j k
  unfold miwaAlpha
  push_cast
  field_simp [hp12, hp13, hp23]
  ring

/-- **Exact 3D inverse-parameter rational solution of `u0MiwaPoly 1 (-1)`**:
`c₀ + d (i/a₁ + j/a₂ + k/a₃)` dressed by `miwaGauge a₁ a₂ a₃` (the `p, q → 0` limit of the
1-soliton). -/
theorem isLatticeSol3D_bkpRationalSolInv {a₁ a₂ a₃ c₀ d : K}
    (ha1 : a₁ ≠ 0) (ha2 : a₂ ≠ 0) (ha3 : a₃ ≠ 0)
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp23 : a₂ + a₃ ≠ 0)
    (hm12 : a₁ - a₂ ≠ 0) (hm13 : a₁ - a₃ ≠ 0) (hm23 : a₂ - a₃ ≠ 0) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1)) (bkpRationalSolInv a₁ a₂ a₃ c₀ d) := by
  rw [show bkpRationalSolInv a₁ a₂ a₃ c₀ d = fun x ↦ miwaGauge a₁ a₂ a₃ x *
      (c₀ + d * ((x.1 : K) / a₁ + (x.2.1 : K) / a₂ + (x.2.2 : K) / a₃)) from rfl]
  rw [isLatticeSol3D_miwaGauge_iff hp12 hp13 hp23 hm12 hm13 hm23]
  intro i j k
  unfold miwaAlpha
  push_cast
  field_simp [ha1, ha2, ha3, hp12, hp13, hp23]
  ring

/-- **Exact 4D rational/polynomial solution of `u0MiwaPoly 1 (-1)` on `ℤ⁴`**. -/
theorem isLatticeSol4D_bkpRationalSol {a₁ a₂ a₃ a₄ c₀ d : K}
    (hp12 : a₁ + a₂ ≠ 0) (hp13 : a₁ + a₃ ≠ 0) (hp14 : a₁ + a₄ ≠ 0)
    (hp23 : a₂ + a₃ ≠ 0) (hp24 : a₂ + a₄ ≠ 0) (hp34 : a₃ + a₄ ≠ 0)
    (hm12 : a₁ - a₂ ≠ 0) (hm13 : a₁ - a₃ ≠ 0) (hm14 : a₁ - a₄ ≠ 0)
    (hm23 : a₂ - a₃ ≠ 0) (hm24 : a₂ - a₄ ≠ 0) (hm34 : a₃ - a₄ ≠ 0) :
    IsLatticeSol4D (u0MiwaPoly (1 : K) (-1)) (bkpRationalSol4D a₁ a₂ a₃ a₄ c₀ d) := by
  have ha12 : miwaAlpha a₁ a₂ ≠ 0 := div_ne_zero hm12 hp12
  have ha13 : miwaAlpha a₁ a₃ ≠ 0 := div_ne_zero hm13 hp13
  have ha14 : miwaAlpha a₁ a₄ ≠ 0 := div_ne_zero hm14 hp14
  have ha23 : miwaAlpha a₂ a₃ ≠ 0 := div_ne_zero hm23 hp23
  have ha24 : miwaAlpha a₂ a₄ ≠ 0 := div_ne_zero hm24 hp24
  have ha34 : miwaAlpha a₃ a₄ ≠ 0 := div_ne_zero hm34 hp34
  refine ⟨fun l ↦ ?_, fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · have h3 := isLatticeSol3D_bkpRationalSol (c₀ := c₀ + d * a₄ * (l : K)) (d := d)
      hp12 hp13 hp23 hm12 hm13 hm23
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero l ha14) (zpow_ne_zero l ha24) (zpow_ne_zero l ha34) h3
    convert hexp using 1
    funext x
    dsimp only [bkpRationalSol4D, bkpRationalSol]
    rw [miwaGauge4D_slice_1 l hp14 hp24 hp34 hm14 hm24 hm34]
    ring
  · have h3 := isLatticeSol3D_bkpRationalSol (c₀ := c₀ + d * a₃ * (k : K)) (d := d)
      hp12 hp14 hp24 hm12 hm14 hm24
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero k ha13) (zpow_ne_zero k ha23) (zpow_ne_zero k ha34) h3
    convert hexp using 1
    funext x
    dsimp only [bkpRationalSol4D, bkpRationalSol]
    rw [miwaGauge4D_slice_2 k]
    ring
  · have h3 := isLatticeSol3D_bkpRationalSol (c₀ := c₀ + d * a₂ * (j : K)) (d := d)
      hp13 hp14 hp34 hm13 hm14 hm34
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero j ha12) (zpow_ne_zero j ha23) (zpow_ne_zero j ha24) h3
    convert hexp using 1
    funext x
    dsimp only [bkpRationalSol4D, bkpRationalSol]
    rw [miwaGauge4D_slice_3 j]
    ring
  · have h3 := isLatticeSol3D_bkpRationalSol (c₀ := c₀ + d * a₁ * (i : K)) (d := d)
      hp23 hp24 hp34 hm23 hm24 hm34
    have hexp := isLatticeSol3D_u0MiwaPoly_exp_mul (c := (1 : K))
      (zpow_ne_zero i ha12) (zpow_ne_zero i ha13) (zpow_ne_zero i ha14) h3
    convert hexp using 1
    funext x
    dsimp only [bkpRationalSol4D, bkpRationalSol]
    rw [miwaGauge4D_slice_4 i]
    ring

/-- Direct ungauged affine-linear solutions `c₀ + c₁ i + c₂ j` of `u0MiwaPoly 1 (-1)`. -/
theorem isLatticeSol3D_u0MiwaPoly_affine12 (c₀ c₁ c₂ : K) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1))
      (fun p ↦ c₀ + c₁ * (p.1 : K) + c₂ * (p.2.1 : K)) := by
  intro i j k
  rw [eval_u0MiwaPoly_one_neg_one]
  simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
    cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
  push_cast
  ring

end Solitons

/-! ## 3. Arbitrary-order Pfaffian / Cartan spinor realization -/

section PfaffianRealization

variable {K : Type*} [Field K]

/-- The eight Pfaffian minors of an arbitrary-order core `v : Fin n → ι` and four distinguished
labels `a, b, c, d : ι`, ordered in the O2 weight order `0..7`. -/
def pfaffianCube8 {ι : Type*} {n : ℕ} (A : Matrix ι ι K) (v : Fin n → ι) (a b c d : ι) :
    Fin 8 → K :=
  ![minor A v,
    minor A (Fin.cons a (Fin.cons b v)),
    minor A (Fin.cons a (Fin.cons c v)),
    minor A (Fin.cons a (Fin.cons d v)),
    minor A (Fin.cons b (Fin.cons c v)),
    minor A (Fin.cons b (Fin.cons d v)),
    minor A (Fin.cons c (Fin.cons d v)),
    minor A (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v))))]

/-- **Arbitrary-order Pfaffian / Cartan spinor realization of `u0MiwaPoly 1 (-1)`**:
for any alternating matrix `A : Matrix ι ι K`, any core `v : Fin n → ι`, and any four labels
`a, b, c, d : ι`, the 8 Pfaffian minors `pfaffianCube8 A v a b c d` solve `u0MiwaPoly 1 (-1)`. -/
theorem eval_u0MiwaPoly_pfaffianCube8 {ι : Type*} {n : ℕ} (A : Matrix ι ι K)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (v : Fin n → ι) (a b c d : ι) :
    eval (pfaffianCube8 A v a b c d) (u0MiwaPoly (1 : K) (-1)) = 0 := by
  rw [eval_u0MiwaPoly_one_neg_one]
  simp only [pfaffianCube8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  linear_combination plucker_even_prepend A hdiag hskew v a b c d

/-- The `Fin 8`-indexed view of `IntegrableSystems.BKP.PfaffianSolution.cubeField`. -/
def cubeFieldFin8 (A : Matrix (Fin 6) (Fin 6) K) : Fin 8 → K :=
  ![BKP.PfaffianSolution.cubeField A ![false, false, false],
    BKP.PfaffianSolution.cubeField A ![true, false, false],
    BKP.PfaffianSolution.cubeField A ![false, true, false],
    BKP.PfaffianSolution.cubeField A ![false, false, true],
    BKP.PfaffianSolution.cubeField A ![true, true, false],
    BKP.PfaffianSolution.cubeField A ![true, false, true],
    BKP.PfaffianSolution.cubeField A ![false, true, true],
    BKP.PfaffianSolution.cubeField A ![true, true, true]]

/-- Direct bridge from `BKP.PfaffianSolution.cubeField` to `u0MiwaPoly 1 (-1)`. -/
theorem eval_u0MiwaPoly_cubeFieldFin8 (A : Matrix (Fin 6) (Fin 6) K) :
    eval (cubeFieldFin8 A) (u0MiwaPoly (1 : K) (-1)) = 0 := by
  rw [eval_u0MiwaPoly_one_neg_one]
  simp only [cubeFieldFin8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  exact BKP.PfaffianSolution.cube_polynomial A

end PfaffianRealization

/-! ## 4. Carroll–Speyer positive cube-recurrence bridge & explicit Laurent property -/

section CarrollSpeyer

variable {K : Type*} [Field K]

/-- The Carroll–Speyer positive cube-recurrence polynomial `X₀ X₇ - X₁ X₆ - X₂ X₅ - X₃ X₄`. -/
def posCubePoly : MvPolynomial (Fin 8) K :=
  X 0 * X 7 - X 1 * X 6 - X 2 * X 5 - X 3 * X 4

theorem eval_posCubePoly (f : Fin 8 → K) :
    eval f (posCubePoly (K := K)) =
      f 0 * f 7 - f 1 * f 6 - f 2 * f 5 - f 3 * f 4 := by
  simp only [posCubePoly, map_sub, map_mul, eval_X]

/-- **Exact 3D imaginary-gauge equivalence** between discrete BKP `u0MiwaPoly 1 (-1)` and the
Carroll–Speyer positive cube recurrence `posCubePoly`: for any `I : K` with `I^2 = -1`,
`I^(ij + jk - ik) * f` solves `u0MiwaPoly 1 (-1)` iff `f` solves `posCubePoly`. -/
theorem isLatticeSol3D_u0MiwaPoly_imag_iff {I : K} (hI : I ^ 2 = -1) (f : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (u0MiwaPoly (1 : K) (-1))
      (fun p ↦ I ^ (p.1 * p.2.1 + p.2.1 * p.2.2 - p.1 * p.2.2) * f p) ↔
      IsLatticeSol3D (posCubePoly (K := K)) f := by
  have hI0 : I ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hI
    exact one_ne_zero (neg_eq_zero.mp hI.symm)
  have hIinv2 : I ^ (-2 : ℤ) = -1 := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, hI, inv_neg, inv_one]
  have hpoint : ∀ i j k : ℤ,
      eval (cubeVertices3D (fun p ↦ I ^ (p.1 * p.2.1 + p.2.1 * p.2.2 - p.1 * p.2.2) * f p) i j k)
        (u0MiwaPoly (1 : K) (-1)) =
      I ^ (2 * (i * j + j * k - i * k) + 2 * j + 1) *
        eval (cubeVertices3D f i j k) (posCubePoly (K := K)) := by
    intro i j k
    rw [eval_u0MiwaPoly_one_neg_one, eval_posCubePoly]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
    set E : ℤ := 2 * (i * j + j * k - i * k) + 2 * j + 1
    have h07 : I ^ (i * j + j * k - i * k) *
        I ^ ((i + 1) * (j + 1) + (j + 1) * (k + 1) - (i + 1) * (k + 1)) = I ^ E := by
      rw [← zpow_add₀ hI0]; congr 1; dsimp only [E]; ring
    have h16 : I ^ ((i + 1) * j + j * k - (i + 1) * k) *
        I ^ (i * (j + 1) + (j + 1) * (k + 1) - i * (k + 1)) = I ^ E := by
      rw [← zpow_add₀ hI0]; congr 1; dsimp only [E]; ring
    have h25 : I ^ (i * (j + 1) + (j + 1) * k - i * k) *
        I ^ ((i + 1) * j + j * (k + 1) - (i + 1) * (k + 1)) = -(I ^ E) := by
      rw [← zpow_add₀ hI0,
        show i * (j + 1) + (j + 1) * k - i * k +
          ((i + 1) * j + j * (k + 1) - (i + 1) * (k + 1)) = E + (-2 : ℤ) by dsimp only [E]; ring,
        zpow_add₀ hI0, hIinv2]
      ring
    have h34 : I ^ (i * j + j * (k + 1) - i * (k + 1)) *
        I ^ ((i + 1) * (j + 1) + (j + 1) * k - (i + 1) * k) = I ^ E := by
      rw [← zpow_add₀ hI0]; congr 1; dsimp only [E]; ring
    calc
      I ^ (i * j + j * k - i * k) * f (i, j, k) *
          (I ^ ((i + 1) * (j + 1) + (j + 1) * (k + 1) - (i + 1) * (k + 1)) *
            f (i + 1, j + 1, k + 1)) -
        I ^ ((i + 1) * j + j * k - (i + 1) * k) * f (i + 1, j, k) *
          (I ^ (i * (j + 1) + (j + 1) * (k + 1) - i * (k + 1)) * f (i, j + 1, k + 1)) +
        I ^ (i * (j + 1) + (j + 1) * k - i * k) * f (i, j + 1, k) *
          (I ^ ((i + 1) * j + j * (k + 1) - (i + 1) * (k + 1)) * f (i + 1, j, k + 1)) -
        I ^ (i * j + j * (k + 1) - i * (k + 1)) * f (i, j, k + 1) *
          (I ^ ((i + 1) * (j + 1) + (j + 1) * k - (i + 1) * k) * f (i + 1, j + 1, k))
          = (I ^ (i * j + j * k - i * k) *
              I ^ ((i + 1) * (j + 1) + (j + 1) * (k + 1) - (i + 1) * (k + 1))) *
              (f (i, j, k) * f (i + 1, j + 1, k + 1)) -
            (I ^ ((i + 1) * j + j * k - (i + 1) * k) *
              I ^ (i * (j + 1) + (j + 1) * (k + 1) - i * (k + 1))) *
              (f (i + 1, j, k) * f (i, j + 1, k + 1)) +
            (I ^ (i * (j + 1) + (j + 1) * k - i * k) *
              I ^ ((i + 1) * j + j * (k + 1) - (i + 1) * (k + 1))) *
              (f (i, j + 1, k) * f (i + 1, j, k + 1)) -
            (I ^ (i * j + j * (k + 1) - i * (k + 1)) *
              I ^ ((i + 1) * (j + 1) + (j + 1) * k - (i + 1) * k)) *
              (f (i, j, k + 1) * f (i + 1, j + 1, k)) := by ring
      _ = I ^ E * (f (i, j, k) * f (i + 1, j + 1, k + 1)) -
            I ^ E * (f (i + 1, j, k) * f (i, j + 1, k + 1)) +
            -(I ^ E) * (f (i, j + 1, k) * f (i + 1, j, k + 1)) -
            I ^ E * (f (i, j, k + 1) * f (i + 1, j + 1, k)) := by
            rw [h07, h16, h25, h34]
      _ = I ^ E * (f (i, j, k) * f (i + 1, j + 1, k + 1) -
            f (i + 1, j, k) * f (i, j + 1, k + 1) -
            f (i, j + 1, k) * f (i + 1, j, k + 1) -
            f (i, j, k + 1) * f (i + 1, j + 1, k)) := by ring
  constructor <;> intro h i j k
  · have hi := h i j k
    rw [hpoint i j k] at hi
    exact (mul_eq_zero.mp hi).resolve_left (zpow_ne_zero _ hI0)
  · rw [hpoint i j k, h i j k, mul_zero]

/-! ### Explicit 2-step Carroll–Speyer Laurent property on a `2 × 2 × 2` block -/

/-- One-step Carroll–Speyer positive cube update:
`posCubeUpdate x₀ x₁ x₂ x₃ x₄ x₅ x₆ = (x₁ x₆ + x₂ x₅ + x₃ x₄) / x₀`. -/
def posCubeUpdate (x₀ x₁ x₂ x₃ x₄ x₅ x₆ : K) : K :=
  (x₁ * x₆ + x₂ * x₅ + x₃ * x₄) / x₀

/-- Initial data on the 3 coordinate planes `i = 0`, `j = 0`, `k = 0` of the `2 × 2 × 2` block
`{0, 1, 2}³` (19 variables). -/
structure PosCube2x2x2Data (R : Type*) where
  x000 : R
  x100 : R
  x010 : R
  x001 : R
  x110 : R
  x101 : R
  x011 : R
  x200 : R
  x020 : R
  x002 : R
  x210 : R
  x201 : R
  x120 : R
  x021 : R
  x102 : R
  x012 : R
  x220 : R
  x202 : R
  x022 : R

/-- The explicit positive polynomial numerator for the 2nd-generation site `x₂₂₂` in the
Carroll–Speyer `2 × 2 × 2` cube evolution (over ANY commutative ring `R`, with all positive
integer coefficients). -/
def posCube2x2x2Num {R : Type*} [CommRing R] (d : PosCube2x2x2Data R) : R :=
  let A := d.x100 * d.x011
  let B := d.x010 * d.x101
  let C := d.x001 * d.x110
  let S := A + B + C
  let N211 := d.x110 * d.x201 + d.x101 * d.x210
  let N121 := d.x110 * d.x021 + d.x011 * d.x120
  let N112 := d.x101 * d.x012 + d.x011 * d.x102
  (d.x022 * d.x010 * d.x001 * d.x101 * d.x110 * (d.x200 * S + d.x000 * N211) +
    d.x202 * d.x100 * d.x001 * d.x011 * d.x110 * (d.x020 * S + d.x000 * N121) +
    d.x220 * d.x100 * d.x010 * d.x011 * d.x101 * (d.x002 * S + d.x000 * N112)) +
  (d.x200 * d.x020 * C * S * N112 +
    d.x200 * d.x002 * B * S * N121 +
    d.x020 * d.x002 * A * S * N211 +
    d.x000 * (d.x200 * (B + C) * N121 * N112 +
      d.x020 * (A + C) * N211 * N112 +
      d.x002 * (A + B) * N211 * N121) +
    d.x000 ^ 2 * N211 * N121 * N112)

/-- The monomial denominator `x₀₀₀ x₁₀₀ x₀₁₀ x₀₀₁ x₀₁₁ x₁₀₁ x₁₁₀` of `x₂₂₂`. -/
def posCube2x2x2Den {R : Type*} [CommRing R] (d : PosCube2x2x2Data R) : R :=
  d.x000 * d.x100 * d.x010 * d.x001 * d.x011 * d.x101 * d.x110

/-- The 2-step evolved corner `x₂₂₂` obtained by iterating `posCubeUpdate` across all eight
elementary cubes of `{0, 1, 2}³` (dividing by the nontrivial 3-term polynomial `x₁₁₁` at the
final step). -/
def posCube2x2x2Top (d : PosCube2x2x2Data K) : K :=
  let x111 := posCubeUpdate d.x000 d.x100 d.x010 d.x001 d.x110 d.x101 d.x011
  let x211 := posCubeUpdate d.x100 d.x200 d.x110 d.x101 d.x210 d.x201 x111
  let x121 := posCubeUpdate d.x010 d.x110 d.x020 d.x011 d.x120 x111 d.x021
  let x112 := posCubeUpdate d.x001 d.x101 d.x011 d.x002 x111 d.x102 d.x012
  let x122 := posCubeUpdate d.x011 x111 d.x021 d.x012 x121 x112 d.x022
  let x212 := posCubeUpdate d.x101 d.x201 x111 d.x102 x211 d.x202 x112
  let x221 := posCubeUpdate d.x110 d.x210 d.x120 x111 d.x220 x211 x121
  posCubeUpdate x111 x211 x121 x112 x221 x212 x122

/-- **Explicit 2-step Carroll–Speyer Laurent property over any field `K`**:
although `posCube2x2x2Top d` divides by the nontrivial first-generation 3-term polynomial
`x₁₁₁ = (x₁₀₀ x₀₁₁ + x₀₁₀ x₁₀₁ + x₀₀₁ x₁₁₀) / x₀₀₀`, the factor `x₁₁₁` cancels identically,
leaving `posCube2x2x2Num d / posCube2x2x2Den d` with monomial denominator. -/
theorem posCube_twoStep_laurent (d : PosCube2x2x2Data K)
    (h000 : d.x000 ≠ 0) (h100 : d.x100 ≠ 0) (h010 : d.x010 ≠ 0) (h001 : d.x001 ≠ 0)
    (h110 : d.x110 ≠ 0) (h101 : d.x101 ≠ 0) (h011 : d.x011 ≠ 0)
    (h111 : d.x100 * d.x011 + d.x010 * d.x101 + d.x001 * d.x110 ≠ 0) :
    posCube2x2x2Top d = posCube2x2x2Num d / posCube2x2x2Den d := by
  dsimp only [posCube2x2x2Top, posCubeUpdate]
  set A := d.x100 * d.x011
  set B := d.x010 * d.x101
  set C := d.x001 * d.x110
  set S := A + B + C
  set N211 := d.x110 * d.x201 + d.x101 * d.x210
  set N121 := d.x110 * d.x021 + d.x011 * d.x120
  set N112 := d.x101 * d.x012 + d.x011 * d.x102
  set x111 := S / d.x000
  have hx111 : x111 ≠ 0 := div_ne_zero h111 h000
  set x211 := (d.x200 * x111 + N211) / d.x100
  set x121 := (d.x020 * x111 + N121) / d.x010
  set x112 := (d.x002 * x111 + N112) / d.x001
  have e211 : (d.x200 * x111 + d.x110 * d.x201 + d.x101 * d.x210) / d.x100 = x211 := by
    dsimp only [x211, N211]; ring
  have e121 : (d.x110 * d.x021 + d.x020 * x111 + d.x011 * d.x120) / d.x010 = x121 := by
    dsimp only [x121, N121]; ring
  have e112 : (N112 + d.x002 * x111) / d.x001 = x112 := by
    dsimp only [x112]; ring
  rw [e211, e121, e112]
  -- Step 1: exact cancellation of `x111` in `posCubeUpdate x111 ...`
  have hN211 : N211 = d.x100 * x211 - d.x200 * x111 := by
    dsimp only [x211]; field_simp [h100]; ring
  have hN121 : N121 = d.x010 * x121 - d.x020 * x111 := by
    dsimp only [x121]; field_simp [h010]; ring
  have hN112 : N112 = d.x001 * x112 - d.x002 * x111 := by
    dsimp only [x112]; field_simp [h001]; ring
  have hS : A + B + C = d.x000 * x111 := by
    dsimp only [x111, S]; field_simp [h000]
  have hstep1 :
      (x211 * ((x111 * d.x022 + d.x021 * x112 + d.x012 * x121) / d.x011) +
        x121 * ((d.x201 * x112 + x111 * d.x202 + d.x102 * x211) / d.x101) +
        x112 * ((d.x210 * x121 + d.x120 * x211 + x111 * d.x220) / d.x110)) / x111 =
      x211 * d.x022 / d.x011 + x121 * d.x202 / d.x101 + x112 * d.x220 / d.x110 +
        (d.x000 * x211 * x121 * x112 - d.x002 * x211 * x121 * d.x110 -
          d.x020 * x211 * x112 * d.x101 - d.x200 * x121 * x112 * d.x011) /
          (d.x011 * d.x101 * d.x110) := by
    have hden3 : d.x011 * d.x101 * d.x110 ≠ 0 := mul_ne_zero (mul_ne_zero h011 h101) h110
    field_simp [hx111, h011, h101, h110, hden3]
    linear_combination
      (x211 * x121 * d.x110) * hN112 +
      (x211 * x112 * d.x101) * hN121 +
      (x121 * x112 * d.x011) * hN211 +
      (x211 * x121 * x112) * hS
  rw [hstep1]
  -- Step 2: cancellation of `d.x000^2` leaving `posCube2x2x2Num d / posCube2x2x2Den d`
  dsimp only [posCube2x2x2Num, posCube2x2x2Den, x211, x121, x112, x111]
  have hden : d.x000 * d.x100 * d.x010 * d.x001 * d.x011 * d.x101 * d.x110 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h000 h100) h010)
      h001) h011) h101) h110
  have hden3 : d.x011 * d.x101 * d.x110 ≠ 0 := mul_ne_zero (mul_ne_zero h011 h101) h110
  field_simp [h000, h100, h010, h001, h011, h101, h110, hden3, hden]
  dsimp only [S, A, B, C]
  ring

/-- Universal 19-variable initial data in `MvPolynomial (Fin 19) ℤ`. -/
def posCube2x2x2UniversalPoly : PosCube2x2x2Data (MvPolynomial (Fin 19) ℤ) :=
  { x000 := X 0,  x100 := X 1,  x010 := X 2,  x001 := X 3,
    x110 := X 4,  x101 := X 5,  x011 := X 6,
    x200 := X 7,  x020 := X 8,  x002 := X 9,
    x210 := X 10, x201 := X 11, x120 := X 12, x021 := X 13, x102 := X 14, x012 := X 15,
    x220 := X 16, x202 := X 17, x022 := X 18 }

/-- Universal 19-variable initial data embedded in `FractionRing (MvPolynomial (Fin 19) ℤ)`. -/
def posCube2x2x2UniversalFrac :
    PosCube2x2x2Data (FractionRing (MvPolynomial (Fin 19) ℤ)) :=
  let ι := algebraMap (MvPolynomial (Fin 19) ℤ) (FractionRing (MvPolynomial (Fin 19) ℤ))
  { x000 := ι (X 0),  x100 := ι (X 1),  x010 := ι (X 2),  x001 := ι (X 3),
    x110 := ι (X 4),  x101 := ι (X 5),  x011 := ι (X 6),
    x200 := ι (X 7),  x020 := ι (X 8),  x002 := ι (X 9),
    x210 := ι (X 10), x201 := ι (X 11), x120 := ι (X 12), x021 := ι (X 13),
    x102 := ι (X 14), x012 := ι (X 15),
    x220 := ι (X 16), x202 := ι (X 17), x022 := ι (X 18) }

/-- **Universal symbolic Carroll–Speyer 2-step Laurent property** in
`FractionRing (MvPolynomial (Fin 19) ℤ)`: the 2-step cube evolution `posCube2x2x2Top` equals
an integer polynomial in the 19 initial variables divided by the monomial
`X 0 * X 1 * X 2 * X 3 * X 6 * X 5 * X 4`. -/
theorem posCube_twoStep_laurent_fractionRing :
    posCube2x2x2Top posCube2x2x2UniversalFrac =
      algebraMap (MvPolynomial (Fin 19) ℤ) (FractionRing (MvPolynomial (Fin 19) ℤ))
        (posCube2x2x2Num posCube2x2x2UniversalPoly) /
      algebraMap (MvPolynomial (Fin 19) ℤ) (FractionRing (MvPolynomial (Fin 19) ℤ))
        (posCube2x2x2Den posCube2x2x2UniversalPoly) := by
  let ι := algebraMap (MvPolynomial (Fin 19) ℤ) (FractionRing (MvPolynomial (Fin 19) ℤ))
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hX : ∀ k : Fin 19, ι (X k) ≠ 0 := fun k h ↦
    MvPolynomial.X_ne_zero k (hinj (h.trans (map_zero ι).symm))
  have h111 : ι (X 1) * ι (X 6) + ι (X 2) * ι (X 5) + ι (X 3) * ι (X 4) ≠ 0 := by
    intro h
    have hpoly : (X 1 * X 6 + X 2 * X 5 + X 3 * X 4 : MvPolynomial (Fin 19) ℤ) = 0 := by
      apply hinj
      simpa only [map_add, map_mul, map_zero] using h
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 19 ↦ (1 : ℤ))) hpoly
    norm_num at hev
  have hmain := posCube_twoStep_laurent posCube2x2x2UniversalFrac
    (hX 0) (hX 1) (hX 2) (hX 3) (hX 4) (hX 5) (hX 6) h111
  rw [hmain]
  congr 1 <;> simp [posCube2x2x2Num, posCube2x2x2Den, posCube2x2x2UniversalFrac,
    posCube2x2x2UniversalPoly, map_add, map_mul, map_pow]

end CarrollSpeyer

end

end IntegrableSystems.CubeType.O2SolutionTheory
