module

public import IntegrableSystems.Classification.O2SolutionTheory.Basic

/-!
# Exact Global Solution Theory of the Seven Complementary Quartic Binomials and `∏ X − κ`

Proves the complete global `ℤ³` solution theory for all seven generically agreeing complementary
quartic binomials `binomialPoly i κ` (`i ∈ {4, 7, 9, 15, 22, 29, 33}`), for the product equation
`prodPoly κ = ∏ X_v - κ` (linked to `binomialPoly 15 1` via `O2ProdMerge`), and for their
additive / tropicalization lifts in any `AddCommGroup G`.

## Main results

1. **Weight-6 odd/even parity split (`i = 15`, `X₁X₂X₃X₇ = κ X₀X₄X₅X₆`)**:
   - `isLatticeSol3D_binomialPoly_15_iff`: exact complete characterization of all nonvanishing
     `ℤ³` solutions `u(i,j,k) = κ^(i*j*k) * α(i,j) * β(i,k) * γ(j,k)`.
2. **Product equation `prodPoly κ = ∏ X_v - κ`**:
   - `isLatticeSol3D_prodPoly_iff`: exact complete characterization of all nonvanishing `ℤ³`
     solutions via `allEvenKappa κ` and `parityInvert` from `binomialPoly 15 1`.
   - `isLatticeSol3D_prodPoly_one_mobius_iff` and `isLatticeSol3D_o2ProdMerge_chain`:
     explicit `O2ProdMerge` Möbius-checkerboard-Möbius transport via `gC = (1, 1, 1, -1)`.
3. **Weight-6 face-diagonal splits (`i = 4, 7, 9`)**:
   - `isLatticeSol3D_binomialPoly_4_iff`, `_7_iff`, `_9_iff`: exact complete characterization via
     edge products `P₁, P₂, P₃`, plus explicit closed-form families and full alternating
     integration `integrateAlt` recovering every nonvanishing solution.
4. **Weight-(4,8) rigid facet splits (`i = 22, 29, 33`)**:
   - `isLatticeSol3D_binomialPoly_22_plaquette_iff`, `_29_plaquette_iff`, `_33_plaquette_iff`:
     exact plaquette evolution laws `Q_m(step) = κ * Q_m`.
   - `isLatticeSol3D_binomialPoly_22_iff`, `_29_iff`, `_33_iff`: exact complete `ℤ³` nonvanishing
     general solutions.
5. **Abelian-group & tropicalization theory**:
   - `isLatticeSol3D_binomialPoly_of_isAddBinomSol` and `..._hom`: homomorphism lift from any
     `AddCommGroup G` to `binomialPoly i (e c)`.
   - `isAddBinomSol_15_iff`: exact complete additive/tropical general solution for `i = 15` in
     any `AddCommGroup G`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SolutionTheory

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.QuarticBinomials
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2ProdMerge
open IntegrableSystems.CubeType.O2ListLevelTwist

noncomputable section

/-! ## Evaluation helpers for the seven agreeing quartic binomials and `prodPoly` -/

section EvalHelpers

variable {K : Type*} [Field K]

theorem eval_binomialPoly_eq (i : Fin 35) (κ : K) (f : Fin 8 → K) :
    eval f (binomialPoly i κ) = (∏ v ∈ support i, f v) - κ * (∏ v ∈ complement i, f v) := by
  simp [binomialPoly]

theorem eval_binomialPoly_4 (κ : K) (f : Fin 8 → K) :
    eval f (binomialPoly 4 κ) = f 0 * f 1 * f 6 * f 7 - κ * (f 2 * f 3 * f 4 * f 5) := by
  have hs : support 4 = ({0, 1, 6, 7} : Finset (Fin 8)) := by decide
  have hc : complement 4 = ({2, 3, 4, 5} : Finset (Fin 8)) := by decide
  rw [eval_binomialPoly_eq, hs, hc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

theorem eval_binomialPoly_7 (κ : K) (f : Fin 8 → K) :
    eval f (binomialPoly 7 κ) = f 0 * f 2 * f 5 * f 7 - κ * (f 1 * f 3 * f 4 * f 6) := by
  have hs : support 7 = ({0, 2, 5, 7} : Finset (Fin 8)) := by decide
  have hc : complement 7 = ({1, 3, 4, 6} : Finset (Fin 8)) := by decide
  rw [eval_binomialPoly_eq, hs, hc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

theorem eval_binomialPoly_9 (κ : K) (f : Fin 8 → K) :
    eval f (binomialPoly 9 κ) = f 0 * f 3 * f 4 * f 7 - κ * (f 1 * f 2 * f 5 * f 6) := by
  have hs : support 9 = ({0, 3, 4, 7} : Finset (Fin 8)) := by decide
  have hc : complement 9 = ({1, 2, 5, 6} : Finset (Fin 8)) := by decide
  rw [eval_binomialPoly_eq, hs, hc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

theorem eval_binomialPoly_15 (κ : K) (f : Fin 8 → K) :
    eval f (binomialPoly 15 κ) = f 1 * f 2 * f 3 * f 7 - κ * (f 0 * f 4 * f 5 * f 6) := by
  have hs : support 15 = ({1, 2, 3, 7} : Finset (Fin 8)) := by decide
  have hc : complement 15 = ({0, 4, 5, 6} : Finset (Fin 8)) := by decide
  rw [eval_binomialPoly_eq, hs, hc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

theorem eval_binomialPoly_22 (κ : K) (f : Fin 8 → K) :
    eval f (binomialPoly 22 κ) = f 1 * f 4 * f 5 * f 7 - κ * (f 0 * f 2 * f 3 * f 6) := by
  have hs : support 22 = ({1, 4, 5, 7} : Finset (Fin 8)) := by decide
  have hc : complement 22 = ({0, 2, 3, 6} : Finset (Fin 8)) := by decide
  rw [eval_binomialPoly_eq, hs, hc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

theorem eval_binomialPoly_29 (κ : K) (f : Fin 8 → K) :
    eval f (binomialPoly 29 κ) = f 2 * f 4 * f 6 * f 7 - κ * (f 0 * f 1 * f 3 * f 5) := by
  have hs : support 29 = ({2, 4, 6, 7} : Finset (Fin 8)) := by decide
  have hc : complement 29 = ({0, 1, 3, 5} : Finset (Fin 8)) := by decide
  rw [eval_binomialPoly_eq, hs, hc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

theorem eval_binomialPoly_33 (κ : K) (f : Fin 8 → K) :
    eval f (binomialPoly 33 κ) = f 3 * f 5 * f 6 * f 7 - κ * (f 0 * f 1 * f 2 * f 4) := by
  have hs : support 33 = ({3, 5, 6, 7} : Finset (Fin 8)) := by decide
  have hc : complement 33 = ({0, 1, 2, 4} : Finset (Fin 8)) := by decide
  rw [eval_binomialPoly_eq, hs, hc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

theorem eval_prodPoly_eq (κ : K) (f : Fin 8 → K) :
    eval f (prodPoly κ) =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 - κ := by
  simp only [prodPoly, map_sub, map_prod, eval_X, eval_C]
  rw [Fin.prod_univ_eight]

end EvalHelpers

/-! ## Shared 2D multiplicative-difference separation lemma -/

section Separation2D

variable {K : Type*} [Field K]

/-- **2D multiplicative separation**: a nonvanishing field `f : ℤ × ℤ → K` satisfies
`f(a, b) * f(a + 1, b + 1) = κ * f(a + 1, b) * f(a, b + 1)` everywhere iff
`f(a, b) = κ ^ (a * b) * α a * β b` for nonvanishing `α, β : ℤ → K`. -/
theorem mul_sep_2D_iff {κ : K} (hκ : κ ≠ 0) {f : ℤ × ℤ → K} (hf : ∀ p, f p ≠ 0) :
    (∀ a b : ℤ, f (a, b) * f (a + 1, b + 1) = κ * (f (a + 1, b) * f (a, b + 1))) ↔
      ∃ α β : ℤ → K, (∀ a, α a ≠ 0) ∧ (∀ b, β b ≠ 0) ∧
        ∀ a b : ℤ, f (a, b) = κ ^ (a * b) * α a * β b := by
  constructor
  · intro h
    let g : ℤ × ℤ → K := fun p ↦ κ ^ (-(p.1 * p.2)) * f p
    have hg0 : ∀ p, g p ≠ 0 := fun p ↦ mul_ne_zero (zpow_ne_zero _ hκ) (hf p)
    have hg : ∀ a b : ℤ, g (a, b) * g (a + 1, b + 1) = g (a + 1, b) * g (a, b + 1) := by
      intro a b
      dsimp only [g]
      have hexp : -(a * b) + -((a + 1) * (b + 1)) = -((a + 1) * b) + -(a * (b + 1)) + (-1 : ℤ) := by
        ring
      calc
        κ ^ (-(a * b)) * f (a, b) * (κ ^ (-((a + 1) * (b + 1))) * f (a + 1, b + 1))
            = (κ ^ (-(a * b)) * κ ^ (-((a + 1) * (b + 1)))) * (f (a, b) * f (a + 1, b + 1)) := by
              ring
        _ = κ ^ (-(a * b) + -((a + 1) * (b + 1))) * (κ * (f (a + 1, b) * f (a, b + 1))) := by
              rw [← zpow_add₀ hκ, h a b]
        _ = (κ ^ (-((a + 1) * b) + -(a * (b + 1))) * (κ ^ (-1 : ℤ) * κ)) *
              (f (a + 1, b) * f (a, b + 1)) := by
              rw [hexp, zpow_add₀ hκ]; ring
        _ = κ ^ (-((a + 1) * b) + -(a * (b + 1))) * (f (a + 1, b) * f (a, b + 1)) := by
              rw [zpow_neg_one, inv_mul_cancel₀ hκ, mul_one]
        _ = κ ^ (-((a + 1) * b)) * f (a + 1, b) * (κ ^ (-(a * (b + 1))) * f (a, b + 1)) := by
              rw [zpow_add₀ hκ]; ring
    let α : ℤ → K := fun a ↦ g (a, 0) / g (0, 0)
    let β : ℤ → K := fun b ↦ g (0, b)
    refine ⟨α, β, fun a ↦ div_ne_zero (hg0 _) (hg0 _), fun b ↦ hg0 _, fun a b ↦ ?_⟩
    have hstep_b : ∀ a' b' : ℤ, g (a', b' + 1) / g (0, b' + 1) = g (a', b') / g (0, b') := by
      intro a' b'
      have hstep_a : ∀ m : ℤ, g (m + 1, b' + 1) / g (m + 1, b') = g (m, b' + 1) / g (m, b') := by
        intro m
        rw [div_eq_div_iff (hg0 _) (hg0 _)]
        have := hg m b'
        linear_combination this
      have hconst := int_const_of_step (f := fun m ↦ g (m, b' + 1) / g (m, b')) hstep_a a'
      have h1 : g (a', b' + 1) / g (a', b') = g (0, b' + 1) / g (0, b') := hconst
      rw [div_eq_div_iff (hg0 _) (hg0 _)] at h1 ⊢
      linear_combination h1
    have hconst_b := int_const_of_step (f := fun b' ↦ g (a, b') / g (0, b')) (hstep_b a) b
    have hgb : g (a, b) = α a * β b := by
      dsimp only [α, β]
      have h1 : g (a, b) / g (0, b) = g (a, 0) / g (0, 0) := hconst_b
      rw [div_eq_div_iff (hg0 _) (hg0 _)] at h1
      have h00 : g (0, 0) ≠ 0 := hg0 _
      field_simp [h00]
      linear_combination h1
    calc
      f (a, b) = κ ^ (a * b) * g (a, b) := by
        dsimp only [g]
        rw [← mul_assoc, ← zpow_add₀ hκ, add_neg_cancel, zpow_zero, one_mul]
      _ = κ ^ (a * b) * α a * β b := by rw [hgb]; ring
  · rintro ⟨α, β, -, -, hfab⟩ a b
    rw [hfab a b, hfab (a + 1) (b + 1), hfab (a + 1) b, hfab a (b + 1)]
    have hexp : a * b + (a + 1) * (b + 1) = (a + 1) * b + a * (b + 1) + 1 := by ring
    calc
      κ ^ (a * b) * α a * β b * (κ ^ ((a + 1) * (b + 1)) * α (a + 1) * β (b + 1))
          = (κ ^ (a * b) * κ ^ ((a + 1) * (b + 1))) * (α a * α (a + 1) * β b * β (b + 1)) := by
            ring
      _ = κ ^ (a * b + (a + 1) * (b + 1)) * (α a * α (a + 1) * β b * β (b + 1)) := by
            rw [← zpow_add₀ hκ]
      _ = κ * (κ ^ ((a + 1) * b) * κ ^ (a * (b + 1))) *
            (α a * α (a + 1) * β b * β (b + 1)) := by
            rw [hexp, zpow_add₀ hκ, zpow_add₀ hκ, zpow_one]; ring
      _ = κ * (κ ^ ((a + 1) * b) * α (a + 1) * β b * (κ ^ (a * (b + 1)) * α a * β (b + 1))) := by
            ring

/-- Specialization of `mul_sep_2D_iff` to `κ = 1`. -/
theorem mul_sep_2D_one_iff {f : ℤ × ℤ → K} (hf : ∀ p, f p ≠ 0) :
    (∀ a b : ℤ, f (a, b) * f (a + 1, b + 1) = f (a + 1, b) * f (a, b + 1)) ↔
      ∃ α β : ℤ → K, (∀ a, α a ≠ 0) ∧ (∀ b, β b ≠ 0) ∧
        ∀ a b : ℤ, f (a, b) = α a * β b := by
  have h := mul_sep_2D_iff (κ := (1 : K)) one_ne_zero hf
  simp only [one_mul, one_zpow] at h
  exact h

end Separation2D

/-! ## 1. Weight-6 odd/even parity split (`i = 15`, `X₁X₂X₃X₇ = κ X₀X₄X₅X₆`) -/

section Binomial15

variable {K : Type*} [Field K]

/-- Helper for `isLatticeSol3D_binomialPoly_15_iff`: a nonvanishing 3D solution of `binomialPoly 15 1`
that equals `1` on the three coordinate planes `i = 0`, `j = 0`, `k = 0` is identically `1`. -/
private theorem binomial15_eq_one_of_planes {r : ℤ × ℤ × ℤ → K} (hr0 : ∀ p, r p ≠ 0)
    (hr_i0 : ∀ j k : ℤ, r (0, j, k) = 1)
    (hr_j0 : ∀ i k : ℤ, r (i, 0, k) = 1)
    (hr_k0 : ∀ i j : ℤ, r (i, j, 0) = 1)
    (hr_eq : ∀ i j k : ℤ,
      r (i + 1, j, k) * r (i, j + 1, k) * r (i, j, k + 1) * r (i + 1, j + 1, k + 1) =
        r (i, j, k) * r (i + 1, j + 1, k) * r (i + 1, j, k + 1) * r (i, j + 1, k + 1)) :
    ∀ i j k : ℤ, r (i, j, k) = 1 := by
  let q1 : ℤ × ℤ × ℤ → K := fun p ↦ r (p.1, p.2.1, p.2.2 + 1) / r (p.1, p.2.1, p.2.2)
  have hq10 : ∀ p, q1 p ≠ 0 := fun p ↦ div_ne_zero (hr0 _) (hr0 _)
  have hq1_eq : ∀ i j k : ℤ,
      q1 (i + 1, j + 1, k) * q1 (i, j, k) = q1 (i + 1, j, k) * q1 (i, j + 1, k) := by
    intro i j k
    dsimp only [q1]
    rw [div_mul_div_comm (r (i + 1, j + 1, k + 1)), div_mul_div_comm (r (i + 1, j, k + 1)),
      div_eq_div_iff (mul_ne_zero (hr0 _) (hr0 _)) (mul_ne_zero (hr0 _) (hr0 _))]
    linear_combination hr_eq i j k
  have hq2_step : ∀ j k i : ℤ,
      q1 (i + 1, j + 1, k) / q1 (i + 1, j, k) = q1 (i, j + 1, k) / q1 (i, j, k) := by
    intro j k i
    rw [div_eq_div_iff (hq10 _) (hq10 _)]
    linear_combination hq1_eq i j k
  have hq1_step_j : ∀ i k j : ℤ, q1 (i, j + 1, k) = q1 (i, j, k) := by
    intro i k j
    have hc := int_const_of_step (f := fun i' ↦ q1 (i', j + 1, k) / q1 (i', j, k)) (hq2_step j k) i
    have h0 : q1 (0, j + 1, k) / q1 (0, j, k) = 1 := by
      dsimp only [q1]; rw [hr_i0, hr_i0, hr_i0, hr_i0]; norm_num
    rw [h0, div_eq_one_iff_eq (hq10 _)] at hc
    exact hc
  have hr_step_k : ∀ i j k : ℤ, r (i, j, k + 1) = r (i, j, k) := by
    intro i j k
    have hc := int_const_of_step (f := fun j' ↦ q1 (i, j', k)) (hq1_step_j i k) j
    have h0 : q1 (i, 0, k) = 1 := by
      dsimp only [q1]; rw [hr_j0, hr_j0, div_one]
    rw [h0] at hc
    exact (div_eq_one_iff_eq (hr0 _)).mp hc
  intro i j k
  rw [int_const_of_step (f := fun k' ↦ r (i, j, k')) (hr_step_k i j) k, hr_k0]

/-- **Exact complete general solution of `binomialPoly 15 κ` (`X₁X₂X₃X₇ = κ X₀X₄X₅X₆`)**:
over any field `K` and any `κ ≠ 0`, a nonvanishing 3D field `u : ℤ³ → K` solves
`binomialPoly 15 κ` iff `u(i, j, k) = κ^(i*j*k) * α(i, j) * β(i, k) * γ(j, k)` for
nonvanishing 2D gauge functions `α, β, γ : ℤ × ℤ → K`. -/
theorem isLatticeSol3D_binomialPoly_15_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (binomialPoly 15 κ) u ↔
      ∃ α β γ : ℤ × ℤ → K,
        (∀ p, α p ≠ 0) ∧ (∀ p, β p ≠ 0) ∧ (∀ p, γ p ≠ 0) ∧
        ∀ i j k : ℤ, u (i, j, k) = κ ^ (i * j * k) * α (i, j) * β (i, k) * γ (j, k) := by
  constructor
  · intro hsol
    let v : ℤ × ℤ × ℤ → K := fun p ↦ κ ^ (-(p.1 * p.2.1 * p.2.2)) * u p
    have hv0 : ∀ p, v p ≠ 0 := fun p ↦ mul_ne_zero (zpow_ne_zero _ hκ) (hu p)
    have hv : ∀ i j k : ℤ,
        v (i + 1, j, k) * v (i, j + 1, k) * v (i, j, k + 1) * v (i + 1, j + 1, k + 1) =
          v (i, j, k) * v (i + 1, j + 1, k) * v (i + 1, j, k + 1) * v (i, j + 1, k + 1) := by
      intro i j k
      have hcube := hsol i j k
      rw [eval_binomialPoly_15, sub_eq_zero] at hcube
      simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
        cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7] at hcube
      dsimp only [v]
      have hexp :
          -((i + 1) * j * k) + -(i * (j + 1) * k) + -(i * j * (k + 1)) +
            -((i + 1) * (j + 1) * (k + 1)) =
          (-(i * j * k) + -((i + 1) * (j + 1) * k) + -((i + 1) * j * (k + 1)) +
            -(i * (j + 1) * (k + 1))) + (-1 : ℤ) := by ring
      calc
        κ ^ (-((i + 1) * j * k)) * u (i + 1, j, k) *
            (κ ^ (-(i * (j + 1) * k)) * u (i, j + 1, k)) *
            (κ ^ (-(i * j * (k + 1))) * u (i, j, k + 1)) *
            (κ ^ (-((i + 1) * (j + 1) * (k + 1))) * u (i + 1, j + 1, k + 1))
            = (κ ^ (-((i + 1) * j * k)) * κ ^ (-(i * (j + 1) * k)) *
                κ ^ (-(i * j * (k + 1))) * κ ^ (-((i + 1) * (j + 1) * (k + 1)))) *
                (u (i + 1, j, k) * u (i, j + 1, k) * u (i, j, k + 1) * u (i + 1, j + 1, k + 1)) := by
              ring
        _ = κ ^ (-((i + 1) * j * k) + -(i * (j + 1) * k) + -(i * j * (k + 1)) +
              -((i + 1) * (j + 1) * (k + 1))) *
              (κ * (u (i, j, k) * u (i + 1, j + 1, k) * u (i + 1, j, k + 1) *
                u (i, j + 1, k + 1))) := by
              rw [← zpow_add₀ hκ, ← zpow_add₀ hκ, ← zpow_add₀ hκ, hcube]
        _ = (κ ^ (-(i * j * k) + -((i + 1) * (j + 1) * k) + -((i + 1) * j * (k + 1)) +
              -(i * (j + 1) * (k + 1))) * (κ ^ (-1 : ℤ) * κ)) *
              (u (i, j, k) * u (i + 1, j + 1, k) * u (i + 1, j, k + 1) *
                u (i, j + 1, k + 1)) := by
              rw [hexp, zpow_add₀ hκ]; ring
        _ = κ ^ (-(i * j * k) + -((i + 1) * (j + 1) * k) + -((i + 1) * j * (k + 1)) +
              -(i * (j + 1) * (k + 1))) *
              (u (i, j, k) * u (i + 1, j + 1, k) * u (i + 1, j, k + 1) *
                u (i, j + 1, k + 1)) := by
              rw [zpow_neg_one, inv_mul_cancel₀ hκ, mul_one]
        _ = κ ^ (-(i * j * k)) * u (i, j, k) *
              (κ ^ (-((i + 1) * (j + 1) * k)) * u (i + 1, j + 1, k)) *
              (κ ^ (-((i + 1) * j * (k + 1))) * u (i + 1, j, k + 1)) *
              (κ ^ (-(i * (j + 1) * (k + 1))) * u (i, j + 1, k + 1)) := by
              rw [zpow_add₀ hκ, zpow_add₀ hκ, zpow_add₀ hκ]; ring
    let α : ℤ × ℤ → K := fun p ↦ v (p.1, p.2, 0) * v (0, 0, 0) / (v (0, p.2, 0) * v (p.1, 0, 0))
    let β : ℤ × ℤ → K := fun p ↦ v (p.1, 0, p.2) / v (0, 0, p.2)
    let γ : ℤ × ℤ → K := fun p ↦ v (0, p.1, p.2)
    have hα : ∀ p, α p ≠ 0 := fun p ↦
      div_ne_zero (mul_ne_zero (hv0 _) (hv0 _)) (mul_ne_zero (hv0 _) (hv0 _))
    have hβ : ∀ p, β p ≠ 0 := fun p ↦ div_ne_zero (hv0 _) (hv0 _)
    have hγ : ∀ p, γ p ≠ 0 := fun p ↦ hv0 _
    let w : ℤ × ℤ × ℤ → K := fun p ↦ α (p.1, p.2.1) * β (p.1, p.2.2) * γ (p.2.1, p.2.2)
    have hw0 : ∀ p, w p ≠ 0 := fun p ↦ mul_ne_zero (mul_ne_zero (hα _) (hβ _)) (hγ _)
    have hw : ∀ i j k : ℤ,
        w (i + 1, j, k) * w (i, j + 1, k) * w (i, j, k + 1) * w (i + 1, j + 1, k + 1) =
          w (i, j, k) * w (i + 1, j + 1, k) * w (i + 1, j, k + 1) * w (i, j + 1, k + 1) := by
      intro i j k; dsimp only [w]; ring
    let r : ℤ × ℤ × ℤ → K := fun p ↦ v p / w p
    have hr0 : ∀ p, r p ≠ 0 := fun p ↦ div_ne_zero (hv0 p) (hw0 p)
    have hr_i0 : ∀ j k : ℤ, r (0, j, k) = 1 := by
      intro j k
      dsimp only [r, w, α, β, γ]
      have h1 : v (0, j, 0) ≠ 0 := hv0 _
      have h2 : v (0, 0, 0) ≠ 0 := hv0 _
      have h3 : v (0, 0, k) ≠ 0 := hv0 _
      have h4 : v (0, j, k) ≠ 0 := hv0 _
      field_simp [h1, h2, h3, h4]
    have hr_j0 : ∀ i k : ℤ, r (i, 0, k) = 1 := by
      intro i k
      dsimp only [r, w, α, β, γ]
      have h1 : v (i, 0, 0) ≠ 0 := hv0 _
      have h2 : v (0, 0, 0) ≠ 0 := hv0 _
      have h3 : v (0, 0, k) ≠ 0 := hv0 _
      have h4 : v (i, 0, k) ≠ 0 := hv0 _
      field_simp [h1, h2, h3, h4]
    have hr_k0 : ∀ i j : ℤ, r (i, j, 0) = 1 := by
      intro i j
      dsimp only [r, w, α, β, γ]
      have h1 : v (0, j, 0) ≠ 0 := hv0 _
      have h2 : v (i, 0, 0) ≠ 0 := hv0 _
      have h3 : v (0, 0, 0) ≠ 0 := hv0 _
      have h4 : v (i, j, 0) ≠ 0 := hv0 _
      field_simp [h1, h2, h3, h4]
    have hr_eq : ∀ i j k : ℤ,
        r (i + 1, j, k) * r (i, j + 1, k) * r (i, j, k + 1) * r (i + 1, j + 1, k + 1) =
          r (i, j, k) * r (i + 1, j + 1, k) * r (i + 1, j, k + 1) * r (i, j + 1, k + 1) := by
      intro i j k
      dsimp only [r]
      have h1 := hv i j k
      have h2 := hw i j k
      rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
        div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, h1, h2]
    have hr_one : ∀ i j k : ℤ, r (i, j, k) = 1 :=
      binomial15_eq_one_of_planes hr0 hr_i0 hr_j0 hr_k0 hr_eq
    refine ⟨α, β, γ, hα, hβ, hγ, fun i j k ↦ ?_⟩
    have hvw : v (i, j, k) = w (i, j, k) := (div_eq_one_iff_eq (hw0 _)).mp (hr_one i j k)
    calc
      u (i, j, k) = κ ^ (i * j * k) * v (i, j, k) := by
        dsimp only [v]
        rw [← mul_assoc, ← zpow_add₀ hκ, add_neg_cancel, zpow_zero, one_mul]
      _ = κ ^ (i * j * k) * α (i, j) * β (i, k) * γ (j, k) := by
        rw [hvw]; dsimp only [w]; ring
  · rintro ⟨α, β, γ, -, -, -, hform⟩ i j k
    rw [eval_binomialPoly_15, sub_eq_zero]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7, hform]
    have hexp :
        (i + 1) * j * k + i * (j + 1) * k + i * j * (k + 1) + (i + 1) * (j + 1) * (k + 1) =
        (i * j * k + (i + 1) * (j + 1) * k + (i + 1) * j * (k + 1) + i * (j + 1) * (k + 1)) + 1 := by
      ring
    calc
      κ ^ ((i + 1) * j * k) * α (i + 1, j) * β (i + 1, k) * γ (j, k) *
          (κ ^ (i * (j + 1) * k) * α (i, j + 1) * β (i, k) * γ (j + 1, k)) *
          (κ ^ (i * j * (k + 1)) * α (i, j) * β (i, k + 1) * γ (j, k + 1)) *
          (κ ^ ((i + 1) * (j + 1) * (k + 1)) * α (i + 1, j + 1) * β (i + 1, k + 1) *
            γ (j + 1, k + 1))
          = (κ ^ ((i + 1) * j * k) * κ ^ (i * (j + 1) * k) * κ ^ (i * j * (k + 1)) *
              κ ^ ((i + 1) * (j + 1) * (k + 1))) *
            (α (i, j) * α (i + 1, j) * α (i, j + 1) * α (i + 1, j + 1) *
              β (i, k) * β (i + 1, k) * β (i, k + 1) * β (i + 1, k + 1) *
              γ (j, k) * γ (j + 1, k) * γ (j, k + 1) * γ (j + 1, k + 1)) := by ring
      _ = κ ^ ((i + 1) * j * k + i * (j + 1) * k + i * j * (k + 1) +
            (i + 1) * (j + 1) * (k + 1)) *
            (α (i, j) * α (i + 1, j) * α (i, j + 1) * α (i + 1, j + 1) *
              β (i, k) * β (i + 1, k) * β (i, k + 1) * β (i + 1, k + 1) *
              γ (j, k) * γ (j + 1, k) * γ (j, k + 1) * γ (j + 1, k + 1)) := by
            rw [← zpow_add₀ hκ, ← zpow_add₀ hκ, ← zpow_add₀ hκ]
      _ = κ * (κ ^ (i * j * k) * κ ^ ((i + 1) * (j + 1) * k) * κ ^ ((i + 1) * j * (k + 1)) *
            κ ^ (i * (j + 1) * (k + 1))) *
            (α (i, j) * α (i + 1, j) * α (i, j + 1) * α (i + 1, j + 1) *
              β (i, k) * β (i + 1, k) * β (i, k + 1) * β (i + 1, k + 1) *
              γ (j, k) * γ (j + 1, k) * γ (j, k + 1) * γ (j + 1, k + 1)) := by
            rw [hexp, zpow_add₀ hκ, zpow_add₀ hκ, zpow_add₀ hκ, zpow_add₀ hκ, zpow_one]; ring
      _ = κ * (κ ^ (i * j * k) * α (i, j) * β (i, k) * γ (j, k) *
            (κ ^ ((i + 1) * (j + 1) * k) * α (i + 1, j + 1) * β (i + 1, k) * γ (j + 1, k)) *
            (κ ^ ((i + 1) * j * (k + 1)) * α (i + 1, j) * β (i + 1, k + 1) * γ (j, k + 1)) *
            (κ ^ (i * (j + 1) * (k + 1)) * α (i, j + 1) * β (i, k + 1) * γ (j + 1, k + 1))) := by
            ring

end Binomial15

/-! ## 2. Product form `prodPoly κ = ∏ X_v - κ` and `O2ProdMerge` transport -/

section ProdPoly

variable {K : Type*} [Field K]

/-- Staggered parity inversion on `ℤ³`: leaves even-sum sites fixed and inverts odd-sum sites. -/
def parityInvert (u : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  if Even (p.1 + p.2.1 + p.2.2) then u p else (u p)⁻¹

/-- Indicator of all-even lattice sites `(2ℤ)³`, taking value `κ` there and `1` elsewhere. -/
def allEvenKappa (κ : K) (p : ℤ × ℤ × ℤ) : K :=
  if Even p.1 ∧ Even p.2.1 ∧ Even p.2.2 then κ else 1

theorem parityInvert_invol (u : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) :
    parityInvert (parityInvert u) p = u p := by
  unfold parityInvert
  split_ifs <;> simp

theorem parityInvert_ne_zero {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) (p : ℤ × ℤ × ℤ) :
    parityInvert u p ≠ 0 := by
  unfold parityInvert
  split_ifs
  · exact hu p
  · exact inv_ne_zero (hu p)

theorem allEvenKappa_ne_zero {κ : K} (hκ : κ ≠ 0) (p : ℤ × ℤ × ℤ) :
    allEvenKappa κ p ≠ 0 := by
  unfold allEvenKappa
  split_ifs
  · exact hκ
  · exact one_ne_zero

private theorem even_add_one_iff (n : ℤ) : Even (n + 1) ↔ ¬ Even n :=
  Int.even_add_one

private theorem even_add_two_iff (n : ℤ) : Even (n + 2) ↔ Even n := by
  rw [show n + 2 = (n + 1) + 1 by ring, Int.even_add_one, Int.even_add_one, not_not]

private theorem even_add_three_iff (n : ℤ) : Even (n + 3) ↔ ¬ Even n := by
  rw [show n + 3 = (n + 2) + 1 by ring, Int.even_add_one, even_add_two_iff]

/-- Exactly one vertex of every elementary cube `(i, j, k) + {0, 1}³` has all three coordinates
even, so the 8-vertex product of `allEvenKappa κ` equals `κ` on every cube. -/
theorem cube_prod_allEvenKappa (κ : K) (i j k : ℤ) :
    allEvenKappa κ (i, j, k) * allEvenKappa κ (i + 1, j, k) *
      allEvenKappa κ (i, j + 1, k) * allEvenKappa κ (i, j, k + 1) *
      allEvenKappa κ (i + 1, j + 1, k) * allEvenKappa κ (i + 1, j, k + 1) *
      allEvenKappa κ (i, j + 1, k + 1) * allEvenKappa κ (i + 1, j + 1, k + 1) = κ := by
  unfold allEvenKappa
  simp only [even_add_one_iff]
  by_cases hi : Even i <;> by_cases hj : Even j <;> by_cases hk : Even k <;> simp [hi, hj, hk]

/-- On every elementary cube, the 8-vertex product of `parityInvert v` equals `1` iff
`v` solves `binomialPoly 15 1` on that cube. -/
theorem cube_prod_parityInvert_eq_one_iff {v : ℤ × ℤ × ℤ → K} (hv : ∀ p, v p ≠ 0) (i j k : ℤ) :
    parityInvert v (i, j, k) * parityInvert v (i + 1, j, k) *
      parityInvert v (i, j + 1, k) * parityInvert v (i, j, k + 1) *
      parityInvert v (i + 1, j + 1, k) * parityInvert v (i + 1, j, k + 1) *
      parityInvert v (i, j + 1, k + 1) * parityInvert v (i + 1, j + 1, k + 1) = 1 ↔
      eval (cubeVertices3D v i j k) (binomialPoly 15 1) = 0 := by
  rw [eval_binomialPoly_15, one_mul, sub_eq_zero]
  simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
    cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
  unfold parityInvert
  have e1 : Even (i + 1 + j + k) ↔ ¬ Even (i + j + k) := by
    rw [show i + 1 + j + k = (i + j + k) + 1 by ring, even_add_one_iff]
  have e2 : Even (i + (j + 1) + k) ↔ ¬ Even (i + j + k) := by
    rw [show i + (j + 1) + k = (i + j + k) + 1 by ring, even_add_one_iff]
  have e3 : Even (i + j + (k + 1)) ↔ ¬ Even (i + j + k) := by
    rw [show i + j + (k + 1) = (i + j + k) + 1 by ring, even_add_one_iff]
  have e4 : Even (i + 1 + (j + 1) + k) ↔ Even (i + j + k) := by
    rw [show i + 1 + (j + 1) + k = (i + j + k) + 2 by ring, even_add_two_iff]
  have e5 : Even (i + 1 + j + (k + 1)) ↔ Even (i + j + k) := by
    rw [show i + 1 + j + (k + 1) = (i + j + k) + 2 by ring, even_add_two_iff]
  have e6 : Even (i + (j + 1) + (k + 1)) ↔ Even (i + j + k) := by
    rw [show i + (j + 1) + (k + 1) = (i + j + k) + 2 by ring, even_add_two_iff]
  have e7 : Even (i + 1 + (j + 1) + (k + 1)) ↔ ¬ Even (i + j + k) := by
    rw [show i + 1 + (j + 1) + (k + 1) = (i + j + k) + 3 by ring, even_add_three_iff]
  have h0 : v (i, j, k) ≠ 0 := hv _
  have h1 : v (i + 1, j, k) ≠ 0 := hv _
  have h2 : v (i, j + 1, k) ≠ 0 := hv _
  have h3 : v (i, j, k + 1) ≠ 0 := hv _
  have h4 : v (i + 1, j + 1, k) ≠ 0 := hv _
  have h5 : v (i + 1, j, k + 1) ≠ 0 := hv _
  have h6 : v (i, j + 1, k + 1) ≠ 0 := hv _
  have h7 : v (i + 1, j + 1, k + 1) ≠ 0 := hv _
  by_cases hpar : Even (i + j + k)
  · simp only [e1, e2, e3, e4, e5, e6, e7, hpar, not_true_eq_false, ↓reduceIte]
    constructor <;> intro h
    · field_simp [h1, h2, h3, h7] at h
      linear_combination -h
    · field_simp [h1, h2, h3, h7]
      linear_combination -h
  · simp only [e1, e2, e3, e4, e5, e6, e7, hpar, not_false_eq_true, ↓reduceIte]
    constructor <;> intro h
    · field_simp [h0, h4, h5, h6] at h
      linear_combination h
    · field_simp [h0, h4, h5, h6]
      linear_combination h

/-- **Exact complete general solution of `prodPoly κ = ∏ X_v - κ`**: over any field `K` and any
`κ ≠ 0`, a nonvanishing 3D field `u : ℤ³ → K` solves `prodPoly κ` iff it has the form
`u(i,j,k) = allEvenKappa κ (i,j,k) * parityInvert v (i,j,k)` for a nonvanishing solution `v` of
`binomialPoly 15 1`. -/
theorem isLatticeSol3D_prodPoly_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (prodPoly κ) u ↔
      ∃ v : ℤ × ℤ × ℤ → K, (∀ p, v p ≠ 0) ∧
        IsLatticeSol3D (binomialPoly 15 1) v ∧
        ∀ i j k : ℤ, u (i, j, k) = allEvenKappa κ (i, j, k) * parityInvert v (i, j, k) := by
  constructor
  · intro hsol
    let w : ℤ × ℤ × ℤ → K := fun p ↦ (allEvenKappa κ p)⁻¹ * u p
    let v : ℤ × ℤ × ℤ → K := parityInvert w
    have hw0 : ∀ p, w p ≠ 0 := fun p ↦ mul_ne_zero (inv_ne_zero (allEvenKappa_ne_zero hκ p)) (hu p)
    have hv0 : ∀ p, v p ≠ 0 := parityInvert_ne_zero hw0
    have hu_eq : ∀ i j k : ℤ, u (i, j, k) = allEvenKappa κ (i, j, k) * parityInvert v (i, j, k) := by
      intro i j k
      dsimp only [v]
      rw [parityInvert_invol]
      dsimp only [w]
      rw [← mul_assoc, mul_inv_cancel₀ (allEvenKappa_ne_zero hκ _), one_mul]
    refine ⟨v, hv0, fun i j k ↦ ?_, hu_eq⟩
    rw [← cube_prod_parityInvert_eq_one_iff hv0 i j k]
    have hcube := hsol i j k
    rw [eval_prodPoly_eq, sub_eq_zero] at hcube
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7, hu_eq] at hcube
    have hprod :
        κ * (parityInvert v (i, j, k) * parityInvert v (i + 1, j, k) *
          parityInvert v (i, j + 1, k) * parityInvert v (i, j, k + 1) *
          parityInvert v (i + 1, j + 1, k) * parityInvert v (i + 1, j, k + 1) *
          parityInvert v (i, j + 1, k + 1) * parityInvert v (i + 1, j + 1, k + 1)) = κ := by
      have h2 := cube_prod_allEvenKappa κ i j k
      calc
        κ * (parityInvert v (i, j, k) * parityInvert v (i + 1, j, k) *
            parityInvert v (i, j + 1, k) * parityInvert v (i, j, k + 1) *
            parityInvert v (i + 1, j + 1, k) * parityInvert v (i + 1, j, k + 1) *
            parityInvert v (i, j + 1, k + 1) * parityInvert v (i + 1, j + 1, k + 1))
            = (allEvenKappa κ (i, j, k) * allEvenKappa κ (i + 1, j, k) *
                allEvenKappa κ (i, j + 1, k) * allEvenKappa κ (i, j, k + 1) *
                allEvenKappa κ (i + 1, j + 1, k) * allEvenKappa κ (i + 1, j, k + 1) *
                allEvenKappa κ (i, j + 1, k + 1) * allEvenKappa κ (i + 1, j + 1, k + 1)) *
              (parityInvert v (i, j, k) * parityInvert v (i + 1, j, k) *
                parityInvert v (i, j + 1, k) * parityInvert v (i, j, k + 1) *
                parityInvert v (i + 1, j + 1, k) * parityInvert v (i + 1, j, k + 1) *
                parityInvert v (i, j + 1, k + 1) * parityInvert v (i + 1, j + 1, k + 1)) := by
              rw [h2]
        _ = allEvenKappa κ (i, j, k) * parityInvert v (i, j, k) *
              (allEvenKappa κ (i + 1, j, k) * parityInvert v (i + 1, j, k)) *
              (allEvenKappa κ (i, j + 1, k) * parityInvert v (i, j + 1, k)) *
              (allEvenKappa κ (i, j, k + 1) * parityInvert v (i, j, k + 1)) *
              (allEvenKappa κ (i + 1, j + 1, k) * parityInvert v (i + 1, j + 1, k)) *
              (allEvenKappa κ (i + 1, j, k + 1) * parityInvert v (i + 1, j, k + 1)) *
              (allEvenKappa κ (i, j + 1, k + 1) * parityInvert v (i, j + 1, k + 1)) *
              (allEvenKappa κ (i + 1, j + 1, k + 1) * parityInvert v (i + 1, j + 1, k + 1)) := by
              ring
        _ = κ := hcube
    exact mul_left_cancel₀ hκ (by simpa [mul_one] using hprod)
  · rintro ⟨v, hv0, hvsol, hu_eq⟩ i j k
    rw [eval_prodPoly_eq, sub_eq_zero]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7, hu_eq]
    have h1 := (cube_prod_parityInvert_eq_one_iff hv0 i j k).mpr (hvsol i j k)
    have h2 := cube_prod_allEvenKappa κ i j k
    calc
      allEvenKappa κ (i, j, k) * parityInvert v (i, j, k) *
          (allEvenKappa κ (i + 1, j, k) * parityInvert v (i + 1, j, k)) *
          (allEvenKappa κ (i, j + 1, k) * parityInvert v (i, j + 1, k)) *
          (allEvenKappa κ (i, j, k + 1) * parityInvert v (i, j, k + 1)) *
          (allEvenKappa κ (i + 1, j + 1, k) * parityInvert v (i + 1, j + 1, k)) *
          (allEvenKappa κ (i + 1, j, k + 1) * parityInvert v (i + 1, j, k + 1)) *
          (allEvenKappa κ (i, j + 1, k + 1) * parityInvert v (i, j + 1, k + 1)) *
          (allEvenKappa κ (i + 1, j + 1, k + 1) * parityInvert v (i + 1, j + 1, k + 1))
          = (allEvenKappa κ (i, j, k) * allEvenKappa κ (i + 1, j, k) *
              allEvenKappa κ (i, j + 1, k) * allEvenKappa κ (i, j, k + 1) *
              allEvenKappa κ (i + 1, j + 1, k) * allEvenKappa κ (i + 1, j, k + 1) *
              allEvenKappa κ (i, j + 1, k + 1) * allEvenKappa κ (i + 1, j + 1, k + 1)) *
            (parityInvert v (i, j, k) * parityInvert v (i + 1, j, k) *
              parityInvert v (i, j + 1, k) * parityInvert v (i, j, k + 1) *
              parityInvert v (i + 1, j + 1, k) * parityInvert v (i + 1, j, k + 1) *
              parityInvert v (i, j + 1, k + 1) * parityInvert v (i + 1, j + 1, k + 1)) := by ring
      _ = κ * 1 := by rw [h2, h1]
      _ = κ := mul_one κ

/-- The `O2ProdMerge` conjugation `gC(x) = (x + 1)/(x - 1)` turns checkerboard sign flips
into staggered parity inversion `parityInvert`. -/
theorem mobius_gC_checkerboard_eq_parityInvert (h2 : (2 : K) ≠ 0) (u : ℤ × ℤ × ℤ → K)
    (hu : ∀ p, u p ≠ 0) (h1 : ∀ p, u p ≠ 1) (hm1 : ∀ p, u p ≠ -1) (p : ℤ × ℤ × ℤ) :
    mobiusApply (gC : K × K × K × K)
      (paritySign (p.1 + p.2.1 + p.2.2) * mobiusApply (gC : K × K × K × K) (u p)) =
      parityInvert u p := by
  have hu0 : u p ≠ 0 := hu p
  have hu1 : u p - 1 ≠ 0 := sub_ne_zero.mpr (h1 p)
  have hum1 : u p + 1 ≠ 0 := fun h ↦ hm1 p (eq_neg_of_add_eq_zero_left h)
  have hu1' : u p + -1 ≠ 0 := by simpa [sub_eq_add_neg] using hu1
  unfold mobiusApply gC paritySign parityInvert
  by_cases hpar : Even (p.1 + p.2.1 + p.2.2)
  · simp only [hpar, ↓reduceIte, one_mul]
    rw [show (u p + 1) / (u p + -1) + 1 = (2 * u p) / (u p + -1) by field_simp [hu1']; ring,
      show (u p + 1) / (u p + -1) + -1 = 2 / (u p + -1) by field_simp [hu1']; ring,
      div_div_div_cancel_right₀ hu1', mul_div_cancel_left₀ _ h2]
  · simp only [hpar, ↓reduceIte, one_mul, neg_one_mul]
    have hm2 : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2
    rw [show -((u p + 1) / (u p + -1)) + 1 = (-2) / (u p + -1) by field_simp [hu1']; ring,
      show -((u p + 1) / (u p + -1)) + -1 = (-2 * u p) / (u p + -1) by field_simp [hu1']; ring,
      div_div_div_cancel_right₀ hu1', div_mul_eq_div_div, div_self hm2, one_div]

/-- **Explicit `O2ProdMerge` Möbius transport theorem**: conjugating the checkerboard sign flip
by `gC = (1, 1, 1, -1)` (`x ↦ (x + 1) / (x - 1)`) maps nonvanishing solutions of
`binomialPoly 15 1` bijectively to solutions of `prodPoly 1` (away from the poles `±1`). -/
theorem isLatticeSol3D_prodPoly_one_mobius_iff (h2 : (2 : K) ≠ 0) {u : ℤ × ℤ × ℤ → K}
    (hu : ∀ p, u p ≠ 0) (h1 : ∀ p, u p ≠ 1) (hm1 : ∀ p, u p ≠ -1) :
    IsLatticeSol3D (prodPoly (1 : K))
      (fun p ↦ mobiusApply (gC : K × K × K × K)
        (paritySign (p.1 + p.2.1 + p.2.2) * mobiusApply (gC : K × K × K × K) (u p))) ↔
      IsLatticeSol3D (binomialPoly 15 (1 : K)) u := by
  have heq : (fun p ↦ mobiusApply (gC : K × K × K × K)
      (paritySign (p.1 + p.2.1 + p.2.2) * mobiusApply (gC : K × K × K × K) (u p))) =
      parityInvert u := funext (mobius_gC_checkerboard_eq_parityInvert h2 u hu h1 hm1)
  rw [heq]
  constructor <;> intro h i j k
  · have hcube := h i j k
    rw [eval_prodPoly_eq, sub_eq_zero] at hcube
    exact (cube_prod_parityInvert_eq_one_iff hu i j k).mp hcube
  · rw [eval_prodPoly_eq, sub_eq_zero]
    exact (cube_prod_parityInvert_eq_one_iff hu i j k).mpr (h i j k)

/-- **Three-step `O2ProdMerge` polynomial-pullback transport**: connects `binomialPoly 15 1` to
`prodPoly 1` via `cubePull` by `gC`, checkerboard twist, and `gadj gC` (using
`O2ProdMerge.cubePull_S₂`). -/
theorem isLatticeSol3D_o2ProdMerge_chain [CharZero K] {u : ℤ × ℤ × ℤ → K}
    (h1 : ∀ p, u p ≠ 1) :
    IsLatticeSol3D (prodPoly (1 : K)) u ↔
      IsLatticeSol3D (cubePull (cubePull (binomialPoly 15 (1 : K)) (fun _ ↦ gC)) checkerMu)
        (fun p ↦ mobiusApply (gadj (gC : K × K × K × K)) (u p)) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have h256 : (-256 : K) ≠ 0 := by norm_num
  have hden : ∀ p, mobiusDen (gadj (gC : K × K × K × K)) (u p) ≠ 0 := by
    intro p
    simp only [mobiusDen, gadj, gC]
    intro h
    exact h1 p (by linear_combination -h)
  rw [← isLatticeSol3D_C_mul_iff h256, ← cubePull_S₂,
    isLatticeSol3D_cubePull_common_iff (polyMA_cubePull _ _) (gadj gC) u hden]

end ProdPoly

/-! ## 3. All three weight-6 face-diagonal splits (`i = 4, 7, 9`) -/

section FaceDiagonal

variable {K : Type*} [Field K]

/-- Edge product along axis 1: `P₁ u (i, j, k) = u(i, j, k) * u(i + 1, j, k)`. -/
def edgeProd1 (u : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  u p * u (p.1 + 1, p.2.1, p.2.2)

/-- Edge product along axis 2: `P₂ u (i, j, k) = u(i, j, k) * u(i, j + 1, k)`. -/
def edgeProd2 (u : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  u p * u (p.1, p.2.1 + 1, p.2.2)

/-- Edge product along axis 3: `P₃ u (i, j, k) = u(i, j, k) * u(i, j, k + 1)`. -/
def edgeProd3 (u : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  u p * u (p.1, p.2.1, p.2.2 + 1)

/-- Positive-half helper for `integrateAlt`. -/
def integrateAltPos (u₀ : K) (P : ℤ → K) : ℕ → K
  | 0 => u₀
  | n + 1 => P (Int.ofNat n) / integrateAltPos u₀ P n

/-- Negative-half helper for `integrateAlt` (indexing `Int.negSucc n = -(n + 1)`). -/
def integrateAltNeg (u₀ : K) (P : ℤ → K) : ℕ → K
  | 0 => P (-1) / u₀
  | n + 1 => P (Int.negSucc (n + 1)) / integrateAltNeg u₀ P n

/-- Alternating 1D integration along `ℤ`: given initial value `u₀` at `0` and target adjacent
products `P : ℤ → K`, constructs the unique `f : ℤ → K` with `f 0 = u₀` and `f n * f (n + 1) = P n`. -/
def integrateAlt (u₀ : K) (P : ℤ → K) : ℤ → K
  | Int.ofNat n => integrateAltPos u₀ P n
  | Int.negSucc n => integrateAltNeg u₀ P n

theorem integrateAlt_zero (u₀ : K) (P : ℤ → K) : integrateAlt u₀ P 0 = u₀ := rfl

theorem integrateAlt_ne_zero {u₀ : K} {P : ℤ → K} (hu₀ : u₀ ≠ 0) (hP : ∀ n, P n ≠ 0) (n : ℤ) :
    integrateAlt u₀ P n ≠ 0 := by
  cases n with
  | ofNat m =>
    dsimp only [integrateAlt]
    induction m with
    | zero => exact hu₀
    | succ m ih => exact div_ne_zero (hP _) ih
  | negSucc m =>
    dsimp only [integrateAlt]
    induction m with
    | zero => exact div_ne_zero (hP (-1)) hu₀
    | succ m ih => exact div_ne_zero (hP _) ih

theorem integrateAlt_mul_succ {u₀ : K} {P : ℤ → K} (hu₀ : u₀ ≠ 0) (hP : ∀ n, P n ≠ 0) (n : ℤ) :
    integrateAlt u₀ P n * integrateAlt u₀ P (n + 1) = P n := by
  cases n with
  | ofNat m =>
    have hsucc : Int.ofNat m + 1 = Int.ofNat (m + 1) := rfl
    rw [hsucc]
    dsimp only [integrateAlt, integrateAltPos]
    exact mul_div_cancel₀ _ (integrateAlt_ne_zero hu₀ hP (Int.ofNat m))
  | negSucc m =>
    cases m with
    | zero =>
      have hsucc : Int.negSucc 0 + 1 = (0 : ℤ) := rfl
      rw [hsucc]
      dsimp only [integrateAlt, integrateAltNeg, integrateAltPos]
      exact div_mul_cancel₀ _ hu₀
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsucc]
      dsimp only [integrateAlt, integrateAltNeg]
      exact div_mul_cancel₀ _ (integrateAlt_ne_zero hu₀ hP (Int.negSucc m))

theorem eq_integrateAlt_of_mul_succ {f P : ℤ → K} (hf : ∀ n, f n ≠ 0)
    (hstep : ∀ n, f n * f (n + 1) = P n) (n : ℤ) :
    f n = integrateAlt (f 0) P n := by
  have hP : ∀ m, P m ≠ 0 := fun m ↦ by rw [← hstep m]; exact mul_ne_zero (hf _) (hf _)
  induction n using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    have h1 := hstep m
    have h2 := integrateAlt_mul_succ (hf 0) hP m
    rw [ih] at h1
    exact mul_left_cancel₀ (integrateAlt_ne_zero (hf 0) hP m) (h1.trans h2.symm)
  | pred m ih =>
    have h1 := hstep (-(m : ℤ) - 1)
    have h2 := integrateAlt_mul_succ (hf 0) hP (-(m : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih] at h1
    exact mul_right_cancel₀ (integrateAlt_ne_zero (hf 0) hP (-(m : ℤ))) (h1.trans h2.symm)

/-- Full 3D integration along axis 1 from slice data `u₀(j, k)` and edge products `P(i, j, k)`. -/
def integrateAlt1 (u₀ : ℤ × ℤ → K) (P : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  integrateAlt (u₀ (p.2.1, p.2.2)) (fun i ↦ P (i, p.2.1, p.2.2)) p.1

/-- Full 3D integration along axis 2 from slice data `u₀(i, k)` and edge products `P(i, j, k)`. -/
def integrateAlt2 (u₀ : ℤ × ℤ → K) (P : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  integrateAlt (u₀ (p.1, p.2.2)) (fun j ↦ P (p.1, j, p.2.2)) p.2.1

/-- Full 3D integration along axis 3 from slice data `u₀(i, j)` and edge products `P(i, j, k)`. -/
def integrateAlt3 (u₀ : ℤ × ℤ → K) (P : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  integrateAlt (u₀ (p.1, p.2.1)) (fun k ↦ P (p.1, p.2.1, k)) p.2.2

/-! ### Index `i = 4` (`{0, 1, 6, 7}`, face-diagonal split along axis 1) -/

theorem isLatticeSol3D_binomialPoly_4_edgeProd1_iff (κ : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (binomialPoly 4 κ) u ↔
      ∀ i j k : ℤ, edgeProd1 u (i, j, k) * edgeProd1 u (i, j + 1, k + 1) =
        κ * (edgeProd1 u (i, j + 1, k) * edgeProd1 u (i, j, k + 1)) := by
  constructor <;> intro h i j k
  · have hcube := h i j k
    rw [eval_binomialPoly_4, sub_eq_zero] at hcube
    dsimp only [edgeProd1]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7] at hcube
    linear_combination hcube
  · rw [eval_binomialPoly_4, sub_eq_zero]
    have h1 := h i j k
    dsimp only [edgeProd1] at h1
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
    linear_combination h1

/-- **Exact characterization of `binomialPoly 4 κ`** via edge products `P₁`: nonvanishing `u` solves
`binomialPoly 4 κ` iff `u(i,j,k) * u(i+1,j,k) = κ^(j*k) * α(i,j) * β(i,k)`. -/
theorem isLatticeSol3D_binomialPoly_4_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (binomialPoly 4 κ) u ↔
      ∃ α β : ℤ × ℤ → K, (∀ p, α p ≠ 0) ∧ (∀ p, β p ≠ 0) ∧
        ∀ i j k : ℤ, u (i, j, k) * u (i + 1, j, k) = κ ^ (j * k) * α (i, j) * β (i, k) := by
  rw [isLatticeSol3D_binomialPoly_4_edgeProd1_iff]
  constructor
  · intro h
    have hex : ∀ i : ℤ, ∃ αi βi : ℤ → K, (∀ j, αi j ≠ 0) ∧ (∀ k, βi k ≠ 0) ∧
        ∀ j k : ℤ, edgeProd1 u (i, j, k) = κ ^ (j * k) * αi j * βi k := by
      intro i
      exact (mul_sep_2D_iff hκ (f := fun p ↦ edgeProd1 u (i, p.1, p.2))
        (fun p ↦ mul_ne_zero (hu _) (hu _))).mp (h i)
    choose α' β' hα' hβ' hform using hex
    exact ⟨fun p ↦ α' p.1 p.2, fun p ↦ β' p.1 p.2,
      fun p ↦ hα' p.1 p.2, fun p ↦ hβ' p.1 p.2, fun i j k ↦ hform i j k⟩
  · rintro ⟨α, β, hα, hβ, hform⟩ i j k
    exact (mul_sep_2D_iff hκ (f := fun p ↦ edgeProd1 u (i, p.1, p.2))
      (fun p ↦ mul_ne_zero (hu _) (hu _))).mpr
      ⟨fun j' ↦ α (i, j'), fun k' ↦ β (i, k'), fun j' ↦ hα _, fun k' ↦ hβ _, fun j' k' ↦ hform i j' k'⟩ j k

/-- **Full recursive general solution of `binomialPoly 4 κ`** via `integrateAlt1`: every nonvanishing
solution is uniquely reconstructed from its `i = 0` slice `u₀` and 2D factors `α, β`. -/
theorem isLatticeSol3D_binomialPoly_4_integrateAlt1_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (binomialPoly 4 κ) u ↔
      ∃ (u₀ α β : ℤ × ℤ → K),
        (∀ p, u₀ p ≠ 0) ∧ (∀ p, α p ≠ 0) ∧ (∀ p, β p ≠ 0) ∧
        ∀ i j k : ℤ,
          u (i, j, k) = integrateAlt1 u₀ (fun p ↦ κ ^ (p.2.1 * p.2.2) * α (p.1, p.2.1) * β (p.1, p.2.2))
            (i, j, k) := by
  rw [isLatticeSol3D_binomialPoly_4_iff hκ hu]
  constructor
  · rintro ⟨α, β, hα, hβ, hform⟩
    refine ⟨fun p ↦ u (0, p.1, p.2), α, β, fun p ↦ hu _, hα, hβ, fun i j k ↦ ?_⟩
    exact eq_integrateAlt_of_mul_succ (f := fun n ↦ u (n, j, k))
      (P := fun n ↦ κ ^ (j * k) * α (n, j) * β (n, k))
      (fun n ↦ hu _) (fun n ↦ hform n j k) i
  · rintro ⟨u₀, α, β, hu₀, hα, hβ, heq⟩
    refine ⟨α, β, hα, hβ, fun i j k ↦ ?_⟩
    rw [heq i j k, heq (i + 1) j k]
    exact integrateAlt_mul_succ (hu₀ (j, k))
      (fun n ↦ mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hκ) (hα _)) (hβ _)) i

/-- Explicit closed-form `ℤ³` solution family of `binomialPoly 4 κ`. -/
theorem isLatticeSol3D_binomialPoly_4_closedForm {κ : K} (hκ : κ ≠ 0)
    {α β : ℤ → K} {γ : ℤ × ℤ → K} (hα : ∀ j, α j ≠ 0) (hβ : ∀ k, β k ≠ 0) (hγ : ∀ p, γ p ≠ 0) :
    IsLatticeSol3D (binomialPoly 4 κ)
      (fun p ↦ (if Even p.1 then κ ^ (p.2.1 * p.2.2) * α p.2.1 * β p.2.2 else 1) *
        (if Even p.1 then γ (p.2.1, p.2.2) else (γ (p.2.1, p.2.2))⁻¹)) := by
  have hu : ∀ p : ℤ × ℤ × ℤ,
      (if Even p.1 then κ ^ (p.2.1 * p.2.2) * α p.2.1 * β p.2.2 else 1) *
        (if Even p.1 then γ (p.2.1, p.2.2) else (γ (p.2.1, p.2.2))⁻¹) ≠ 0 := by
    intro p; split_ifs
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hκ) (hα _)) (hβ _)) (hγ _)
    · exact mul_ne_zero one_ne_zero (inv_ne_zero (hγ _))
  rw [isLatticeSol3D_binomialPoly_4_iff hκ hu]
  refine ⟨fun p ↦ α p.2, fun p ↦ β p.2, fun p ↦ hα p.2, fun p ↦ hβ p.2, fun i j k ↦ ?_⟩
  by_cases hi : Even i
  · have hi1 : ¬ Even (i + 1) := by rw [Int.even_add_one]; exact not_not.mpr hi
    simp only [hi, hi1, ↓reduceIte, one_mul]
    have hg : γ (j, k) ≠ 0 := hγ _
    field_simp [hg]
  · have hi1 : Even (i + 1) := by rw [Int.even_add_one]; exact hi
    simp only [hi, hi1, ↓reduceIte, one_mul]
    have hg : γ (j, k) ≠ 0 := hγ _
    field_simp [hg]

/-! ### Index `i = 7` (`{0, 2, 5, 7}`, face-diagonal split along axis 2) -/

theorem isLatticeSol3D_binomialPoly_7_edgeProd2_iff (κ : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (binomialPoly 7 κ) u ↔
      ∀ i j k : ℤ, edgeProd2 u (i, j, k) * edgeProd2 u (i + 1, j, k + 1) =
        κ * (edgeProd2 u (i + 1, j, k) * edgeProd2 u (i, j, k + 1)) := by
  constructor <;> intro h i j k
  · have hcube := h i j k
    rw [eval_binomialPoly_7, sub_eq_zero] at hcube
    dsimp only [edgeProd2]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7] at hcube
    linear_combination hcube
  · rw [eval_binomialPoly_7, sub_eq_zero]
    have h1 := h i j k
    dsimp only [edgeProd2] at h1
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
    linear_combination h1

/-- **Exact characterization of `binomialPoly 7 κ`** via edge products `P₂`: nonvanishing `u` solves
`binomialPoly 7 κ` iff `u(i,j,k) * u(i,j+1,k) = κ^(i*k) * α(i,j) * β(j,k)`. -/
theorem isLatticeSol3D_binomialPoly_7_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (binomialPoly 7 κ) u ↔
      ∃ α β : ℤ × ℤ → K, (∀ p, α p ≠ 0) ∧ (∀ p, β p ≠ 0) ∧
        ∀ i j k : ℤ, u (i, j, k) * u (i, j + 1, k) = κ ^ (i * k) * α (i, j) * β (j, k) := by
  rw [isLatticeSol3D_binomialPoly_7_edgeProd2_iff]
  constructor
  · intro h
    have hex : ∀ j : ℤ, ∃ αj βj : ℤ → K, (∀ i, αj i ≠ 0) ∧ (∀ k, βj k ≠ 0) ∧
        ∀ i k : ℤ, edgeProd2 u (i, j, k) = κ ^ (i * k) * αj i * βj k := by
      intro j
      exact (mul_sep_2D_iff hκ (f := fun p ↦ edgeProd2 u (p.1, j, p.2))
        (fun p ↦ mul_ne_zero (hu _) (hu _))).mp (fun i k ↦ h i j k)
    choose α' β' hα' hβ' hform using hex
    exact ⟨fun p ↦ α' p.2 p.1, fun p ↦ β' p.1 p.2,
      fun p ↦ hα' p.2 p.1, fun p ↦ hβ' p.1 p.2, fun i j k ↦ hform j i k⟩
  · rintro ⟨α, β, hα, hβ, hform⟩ i j k
    exact (mul_sep_2D_iff hκ (f := fun p ↦ edgeProd2 u (p.1, j, p.2))
      (fun p ↦ mul_ne_zero (hu _) (hu _))).mpr
      ⟨fun i ↦ α (i, j), fun k ↦ β (j, k), fun i ↦ hα _, fun k ↦ hβ _, fun i k ↦ hform i j k⟩ i k

/-- **Full recursive general solution of `binomialPoly 7 κ`** via `integrateAlt2`. -/
theorem isLatticeSol3D_binomialPoly_7_integrateAlt2_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (binomialPoly 7 κ) u ↔
      ∃ (u₀ α β : ℤ × ℤ → K),
        (∀ p, u₀ p ≠ 0) ∧ (∀ p, α p ≠ 0) ∧ (∀ p, β p ≠ 0) ∧
        ∀ i j k : ℤ,
          u (i, j, k) = integrateAlt2 u₀ (fun p ↦ κ ^ (p.1 * p.2.2) * α (p.1, p.2.1) * β (p.2.1, p.2.2))
            (i, j, k) := by
  rw [isLatticeSol3D_binomialPoly_7_iff hκ hu]
  constructor
  · rintro ⟨α, β, hα, hβ, hform⟩
    refine ⟨fun p ↦ u (p.1, 0, p.2), α, β, fun p ↦ hu _, hα, hβ, fun i j k ↦ ?_⟩
    exact eq_integrateAlt_of_mul_succ (f := fun n ↦ u (i, n, k))
      (P := fun n ↦ κ ^ (i * k) * α (i, n) * β (n, k))
      (fun n ↦ hu _) (fun n ↦ hform i n k) j
  · rintro ⟨u₀, α, β, hu₀, hα, hβ, heq⟩
    refine ⟨α, β, hα, hβ, fun i j k ↦ ?_⟩
    rw [heq i j k, heq i (j + 1) k]
    exact integrateAlt_mul_succ (hu₀ (i, k))
      (fun n ↦ mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hκ) (hα _)) (hβ _)) j

/-- Explicit closed-form `ℤ³` solution family of `binomialPoly 7 κ`. -/
theorem isLatticeSol3D_binomialPoly_7_closedForm {κ : K} (hκ : κ ≠ 0)
    {α β : ℤ → K} {γ : ℤ × ℤ → K} (hα : ∀ i, α i ≠ 0) (hβ : ∀ k, β k ≠ 0) (hγ : ∀ p, γ p ≠ 0) :
    IsLatticeSol3D (binomialPoly 7 κ)
      (fun p ↦ (if Even p.2.1 then κ ^ (p.1 * p.2.2) * α p.1 * β p.2.2 else 1) *
        (if Even p.2.1 then γ (p.1, p.2.2) else (γ (p.1, p.2.2))⁻¹)) := by
  have hu : ∀ p : ℤ × ℤ × ℤ,
      (if Even p.2.1 then κ ^ (p.1 * p.2.2) * α p.1 * β p.2.2 else 1) *
        (if Even p.2.1 then γ (p.1, p.2.2) else (γ (p.1, p.2.2))⁻¹) ≠ 0 := by
    intro p; split_ifs
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hκ) (hα _)) (hβ _)) (hγ _)
    · exact mul_ne_zero one_ne_zero (inv_ne_zero (hγ _))
  rw [isLatticeSol3D_binomialPoly_7_iff hκ hu]
  refine ⟨fun p ↦ α p.1, fun p ↦ β p.2, fun p ↦ hα p.1, fun p ↦ hβ p.2, fun i j k ↦ ?_⟩
  by_cases hj : Even j
  · have hj1 : ¬ Even (j + 1) := by rw [Int.even_add_one]; exact not_not.mpr hj
    simp only [hj, hj1, ↓reduceIte, one_mul]
    have hg : γ (i, k) ≠ 0 := hγ _
    field_simp [hg]
  · have hj1 : Even (j + 1) := by rw [Int.even_add_one]; exact hj
    simp only [hj, hj1, ↓reduceIte, one_mul]
    have hg : γ (i, k) ≠ 0 := hγ _
    field_simp [hg]

/-! ### Index `i = 9` (`{0, 3, 4, 7}`, face-diagonal split along axis 3) -/

theorem isLatticeSol3D_binomialPoly_9_edgeProd3_iff (κ : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (binomialPoly 9 κ) u ↔
      ∀ i j k : ℤ, edgeProd3 u (i, j, k) * edgeProd3 u (i + 1, j + 1, k) =
        κ * (edgeProd3 u (i + 1, j, k) * edgeProd3 u (i, j + 1, k)) := by
  constructor <;> intro h i j k
  · have hcube := h i j k
    rw [eval_binomialPoly_9, sub_eq_zero] at hcube
    dsimp only [edgeProd3]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7] at hcube
    linear_combination hcube
  · rw [eval_binomialPoly_9, sub_eq_zero]
    have h1 := h i j k
    dsimp only [edgeProd3] at h1
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
    linear_combination h1

/-- **Exact characterization of `binomialPoly 9 κ`** via edge products `P₃`: nonvanishing `u` solves
`binomialPoly 9 κ` iff `u(i,j,k) * u(i,j,k+1) = κ^(i*j) * α(i,k) * β(j,k)`. -/
theorem isLatticeSol3D_binomialPoly_9_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (binomialPoly 9 κ) u ↔
      ∃ α β : ℤ × ℤ → K, (∀ p, α p ≠ 0) ∧ (∀ p, β p ≠ 0) ∧
        ∀ i j k : ℤ, u (i, j, k) * u (i, j, k + 1) = κ ^ (i * j) * α (i, k) * β (j, k) := by
  rw [isLatticeSol3D_binomialPoly_9_edgeProd3_iff]
  constructor
  · intro h
    have hex : ∀ k : ℤ, ∃ αk βk : ℤ → K, (∀ i, αk i ≠ 0) ∧ (∀ j, βk j ≠ 0) ∧
        ∀ i j : ℤ, edgeProd3 u (i, j, k) = κ ^ (i * j) * αk i * βk j := by
      intro k
      exact (mul_sep_2D_iff hκ (f := fun p ↦ edgeProd3 u (p.1, p.2, k))
        (fun p ↦ mul_ne_zero (hu _) (hu _))).mp (fun i j ↦ h i j k)
    choose α' β' hα' hβ' hform using hex
    exact ⟨fun p ↦ α' p.2 p.1, fun p ↦ β' p.2 p.1,
      fun p ↦ hα' p.2 p.1, fun p ↦ hβ' p.2 p.1, fun i j k ↦ hform k i j⟩
  · rintro ⟨α, β, hα, hβ, hform⟩ i j k
    exact (mul_sep_2D_iff hκ (f := fun p ↦ edgeProd3 u (p.1, p.2, k))
      (fun p ↦ mul_ne_zero (hu _) (hu _))).mpr
      ⟨fun i ↦ α (i, k), fun j ↦ β (j, k), fun i ↦ hα _, fun j ↦ hβ _, fun i j ↦ hform i j k⟩ i j

/-- **Full recursive general solution of `binomialPoly 9 κ`** via `integrateAlt3`. -/
theorem isLatticeSol3D_binomialPoly_9_integrateAlt3_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (binomialPoly 9 κ) u ↔
      ∃ (u₀ α β : ℤ × ℤ → K),
        (∀ p, u₀ p ≠ 0) ∧ (∀ p, α p ≠ 0) ∧ (∀ p, β p ≠ 0) ∧
        ∀ i j k : ℤ,
          u (i, j, k) = integrateAlt3 u₀ (fun p ↦ κ ^ (p.1 * p.2.1) * α (p.1, p.2.2) * β (p.2.1, p.2.2))
            (i, j, k) := by
  rw [isLatticeSol3D_binomialPoly_9_iff hκ hu]
  constructor
  · rintro ⟨α, β, hα, hβ, hform⟩
    refine ⟨fun p ↦ u (p.1, p.2, 0), α, β, fun p ↦ hu _, hα, hβ, fun i j k ↦ ?_⟩
    exact eq_integrateAlt_of_mul_succ (f := fun n ↦ u (i, j, n))
      (P := fun n ↦ κ ^ (i * j) * α (i, n) * β (j, n))
      (fun n ↦ hu _) (fun n ↦ hform i j n) k
  · rintro ⟨u₀, α, β, hu₀, hα, hβ, heq⟩
    refine ⟨α, β, hα, hβ, fun i j k ↦ ?_⟩
    rw [heq i j k, heq i j (k + 1)]
    exact integrateAlt_mul_succ (hu₀ (i, j))
      (fun n ↦ mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hκ) (hα _)) (hβ _)) k

/-- Explicit closed-form `ℤ³` solution family of `binomialPoly 9 κ`. -/
theorem isLatticeSol3D_binomialPoly_9_closedForm {κ : K} (hκ : κ ≠ 0)
    {α β : ℤ → K} {γ : ℤ × ℤ → K} (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0) (hγ : ∀ p, γ p ≠ 0) :
    IsLatticeSol3D (binomialPoly 9 κ)
      (fun p ↦ (if Even p.2.2 then κ ^ (p.1 * p.2.1) * α p.1 * β p.2.1 else 1) *
        (if Even p.2.2 then γ (p.1, p.2.1) else (γ (p.1, p.2.1))⁻¹)) := by
  have hu : ∀ p : ℤ × ℤ × ℤ,
      (if Even p.2.2 then κ ^ (p.1 * p.2.1) * α p.1 * β p.2.1 else 1) *
        (if Even p.2.2 then γ (p.1, p.2.1) else (γ (p.1, p.2.1))⁻¹) ≠ 0 := by
    intro p; split_ifs
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hκ) (hα _)) (hβ _)) (hγ _)
    · exact mul_ne_zero one_ne_zero (inv_ne_zero (hγ _))
  rw [isLatticeSol3D_binomialPoly_9_iff hκ hu]
  refine ⟨fun p ↦ α p.1, fun p ↦ β p.1, fun p ↦ hα p.1, fun p ↦ hβ p.1, fun i j k ↦ ?_⟩
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by rw [Int.even_add_one]; exact not_not.mpr hk
    simp only [hk, hk1, ↓reduceIte, one_mul]
    have hg : γ (i, j) ≠ 0 := hγ _
    field_simp [hg]
  · have hk1 : Even (k + 1) := by rw [Int.even_add_one]; exact hk
    simp only [hk, hk1, ↓reduceIte, one_mul]
    have hg : γ (i, j) ≠ 0 := hγ _
    field_simp [hg]

end FaceDiagonal

/-! ## 4. All three weight-(4, 8) rigid facet splits (`i = 22, 29, 33`) -/

section RigidFacets

variable {K : Type*} [Field K]

/-- 2D plaquette product in the `(j, k)` plane:
`Q₁ u (i, j, k) = u(i,j,k) * u(i,j+1,k) * u(i,j,k+1) * u(i,j+1,k+1)`. -/
def plaquette1 (u : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  u p * u (p.1, p.2.1 + 1, p.2.2) * u (p.1, p.2.1, p.2.2 + 1) * u (p.1, p.2.1 + 1, p.2.2 + 1)

/-- 2D plaquette product in the `(i, k)` plane:
`Q₂ u (i, j, k) = u(i,j,k) * u(i+1,j,k) * u(i,j,k+1) * u(i+1,j,k+1)`. -/
def plaquette2 (u : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  u p * u (p.1 + 1, p.2.1, p.2.2) * u (p.1, p.2.1, p.2.2 + 1) * u (p.1 + 1, p.2.1, p.2.2 + 1)

/-- 2D plaquette product in the `(i, j)` plane:
`Q₃ u (i, j, k) = u(i,j,k) * u(i+1,j,k) * u(i,j+1,k) * u(i+1,j+1,k)`. -/
def plaquette3 (u : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  u p * u (p.1 + 1, p.2.1, p.2.2) * u (p.1, p.2.1 + 1, p.2.2) * u (p.1 + 1, p.2.1 + 1, p.2.2)

/-- Helper: 2D checkerboard plaquette-product-one characterization.
A nonvanishing field `w : ℤ × ℤ → K` has `w(a,b)*w(a+1,b)*w(a,b+1)*w(a+1,b+1) = 1` everywhere
iff `w(a,b) = if Even (a + b) then A a * B b else (A a * B b)⁻¹`. -/
theorem plaquette_2D_eq_one_iff {w : ℤ × ℤ → K} (hw : ∀ p, w p ≠ 0) :
    (∀ a b : ℤ, w (a, b) * w (a + 1, b) * w (a, b + 1) * w (a + 1, b + 1) = 1) ↔
      ∃ A B : ℤ → K, (∀ a, A a ≠ 0) ∧ (∀ b, B b ≠ 0) ∧
        ∀ a b : ℤ, w (a, b) = if Even (a + b) then A a * B b else (A a * B b)⁻¹ := by
  let s : ℤ × ℤ → K := fun p ↦ if Even (p.1 + p.2) then w p else (w p)⁻¹
  have hs0 : ∀ p, s p ≠ 0 := fun p ↦ by
    dsimp only [s]; split_ifs
    · exact hw p
    · exact inv_ne_zero (hw p)
  have hrel : ∀ a b : ℤ,
      w (a, b) * w (a + 1, b) * w (a, b + 1) * w (a + 1, b + 1) = 1 ↔
        s (a, b) * s (a + 1, b + 1) = s (a + 1, b) * s (a, b + 1) := by
    intro a b
    dsimp only [s]
    have e1 : Even (a + 1 + b) ↔ ¬ Even (a + b) := by
      rw [show a + 1 + b = (a + b) + 1 by ring, Int.even_add_one]
    have e2 : Even (a + (b + 1)) ↔ ¬ Even (a + b) := by
      rw [show a + (b + 1) = (a + b) + 1 by ring, Int.even_add_one]
    have e3 : Even (a + 1 + (b + 1)) ↔ Even (a + b) := by
      rw [show a + 1 + (b + 1) = (a + b) + 2 by ring, even_add_two_iff]
    have h00 : w (a, b) ≠ 0 := hw _
    have h10 : w (a + 1, b) ≠ 0 := hw _
    have h01 : w (a, b + 1) ≠ 0 := hw _
    have h11 : w (a + 1, b + 1) ≠ 0 := hw _
    by_cases hpar : Even (a + b)
    · simp only [e1, e2, e3, hpar, not_true_eq_false, ↓reduceIte]
      constructor <;> intro h
      · field_simp [h10, h01]; linear_combination h
      · field_simp [h10, h01] at h; linear_combination h
    · simp only [e1, e2, e3, hpar, not_false_eq_true, ↓reduceIte]
      constructor <;> intro h
      · field_simp [h00, h11]; linear_combination -h
      · field_simp [h00, h11] at h; linear_combination -h
  constructor
  · intro h
    obtain ⟨A, B, hA, hB, hsform⟩ := (mul_sep_2D_one_iff hs0).mp (fun a b ↦ (hrel a b).mp (h a b))
    refine ⟨A, B, hA, hB, fun a b ↦ ?_⟩
    have h1 := hsform a b
    dsimp only [s] at h1
    by_cases hpar : Even (a + b)
    · simp only [hpar, ↓reduceIte] at h1 ⊢; exact h1
    · simp only [hpar, ↓reduceIte] at h1 ⊢
      rw [← inv_inv (w (a, b)), h1]
  · rintro ⟨A, B, hA, hB, hwform⟩ a b
    rw [hrel]
    have hsform : ∀ x y : ℤ, s (x, y) = A x * B y := by
      intro x y
      dsimp only [s]
      rw [hwform x y]
      split_ifs <;> simp
    rw [hsform, hsform, hsform, hsform]
    ring

/-- Exactly one corner of every 2D plaquette `(a,b), (a+1,b), (a,b+1), (a+1,b+1)` has both
coordinates even. -/
private theorem plaquette_even_prod (c : K) (a b : ℤ) :
    (if Even a ∧ Even b then c else 1) *
      (if Even (a + 1) ∧ Even b then c else 1) *
      (if Even a ∧ Even (b + 1) then c else 1) *
      (if Even (a + 1) ∧ Even (b + 1) then c else 1) = c := by
  simp only [even_add_one_iff]
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb]

/-! ### Index `i = 22` (`{1, 4, 5, 7}`, rigid facet along axis 1) -/

theorem isLatticeSol3D_binomialPoly_22_plaquette_iff (κ : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (binomialPoly 22 κ) u ↔
      ∀ i j k : ℤ, plaquette1 u (i + 1, j, k) = κ * plaquette1 u (i, j, k) := by
  constructor <;> intro h i j k
  · have hcube := h i j k
    rw [eval_binomialPoly_22, sub_eq_zero] at hcube
    dsimp only [plaquette1]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7] at hcube
    linear_combination hcube
  · rw [eval_binomialPoly_22, sub_eq_zero]
    have h1 := h i j k
    dsimp only [plaquette1] at h1
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
    linear_combination h1

theorem plaquette1_eq_zpow_of_sol {κ : K} (hκ : κ ≠ 0) {u : ℤ × ℤ × ℤ → K}
    (hu : IsLatticeSol3D (binomialPoly 22 κ) u) (i j k : ℤ) :
    plaquette1 u (i, j, k) = κ ^ i * plaquette1 u (0, j, k) :=
  int_geom_of_step (f := fun n ↦ plaquette1 u (n, j, k)) hκ
    (fun n ↦ (isLatticeSol3D_binomialPoly_22_plaquette_iff κ u).mp hu n j k) i

/-- **Exact complete general solution of `binomialPoly 22 κ`** (`X₁X₄X₅X₇ = κ X₀X₂X₃X₆`). -/
theorem isLatticeSol3D_binomialPoly_22_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (binomialPoly 22 κ) u ↔
      ∃ γ A B : ℤ × ℤ → K,
        (∀ p, γ p ≠ 0) ∧ (∀ p, A p ≠ 0) ∧ (∀ p, B p ≠ 0) ∧
        ∀ i j k : ℤ,
          u (i, j, k) = γ (j, k) * (if Even j ∧ Even k then κ ^ i else 1) *
            (if Even (j + k) then A (i, j) * B (i, k) else (A (i, j) * B (i, k))⁻¹) := by
  constructor
  · intro hsol
    let γ : ℤ × ℤ → K := fun p ↦ u (0, p.1, p.2)
    have hγ : ∀ p, γ p ≠ 0 := fun p ↦ hu _
    let w : ℤ × ℤ × ℤ → K :=
      fun p ↦ u p / (γ (p.2.1, p.2.2) * (if Even p.2.1 ∧ Even p.2.2 then κ ^ p.1 else 1))
    have hbase : ∀ p : ℤ × ℤ × ℤ,
        γ (p.2.1, p.2.2) * (if Even p.2.1 ∧ Even p.2.2 then κ ^ p.1 else 1) ≠ 0 := by
      intro p
      refine mul_ne_zero (hγ _) ?_
      split_ifs
      · exact zpow_ne_zero _ hκ
      · exact one_ne_zero
    have hw0 : ∀ p, w p ≠ 0 := fun p ↦ div_ne_zero (hu p) (hbase p)
    have hw_plaq : ∀ i j k : ℤ,
        w (i, j, k) * w (i, j + 1, k) * w (i, j, k + 1) * w (i, j + 1, k + 1) = 1 := by
      intro i j k
      have hp := plaquette1_eq_zpow_of_sol hκ hsol i j k
      dsimp only [w]
      have h1 := hbase (i, j, k)
      have h2 := hbase (i, j + 1, k)
      have h3 := hbase (i, j, k + 1)
      have h4 := hbase (i, j + 1, k + 1)
      have hev := plaquette_even_prod (κ ^ i) j k
      rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
        div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)]
      calc
        u (i, j, k) * u (i, j + 1, k) * u (i, j, k + 1) * u (i, j + 1, k + 1)
            = κ ^ i * (γ (j, k) * γ (j + 1, k) * γ (j, k + 1) * γ (j + 1, k + 1)) := hp
        _ = (γ (j, k) * γ (j + 1, k) * γ (j, k + 1) * γ (j + 1, k + 1)) *
            ((if Even j ∧ Even k then κ ^ i else 1) *
              (if Even (j + 1) ∧ Even k then κ ^ i else 1) *
              (if Even j ∧ Even (k + 1) then κ ^ i else 1) *
              (if Even (j + 1) ∧ Even (k + 1) then κ ^ i else 1)) := by
            rw [hev]; ring
        _ = γ (j, k) * (if Even j ∧ Even k then κ ^ i else 1) *
            (γ (j + 1, k) * (if Even (j + 1) ∧ Even k then κ ^ i else 1)) *
            (γ (j, k + 1) * (if Even j ∧ Even (k + 1) then κ ^ i else 1)) *
            (γ (j + 1, k + 1) * (if Even (j + 1) ∧ Even (k + 1) then κ ^ i else 1)) := by ring
    have hex : ∀ i : ℤ, ∃ Ai Bi : ℤ → K, (∀ j, Ai j ≠ 0) ∧ (∀ k, Bi k ≠ 0) ∧
        ∀ j k : ℤ, w (i, j, k) = if Even (j + k) then Ai j * Bi k else (Ai j * Bi k)⁻¹ := by
      intro i
      exact (plaquette_2D_eq_one_iff (w := fun p ↦ w (i, p.1, p.2)) (fun p ↦ hw0 _)).mp
        (hw_plaq i)
    choose A' B' hA' hB' hwform using hex
    refine ⟨γ, fun p ↦ A' p.1 p.2, fun p ↦ B' p.1 p.2, hγ,
      fun p ↦ hA' p.1 p.2, fun p ↦ hB' p.1 p.2, fun i j k ↦ ?_⟩
    have h1 := hwform i j k
    dsimp only [w] at h1
    rw [← h1]
    exact (mul_div_cancel₀ _ (hbase (i, j, k))).symm
  · rintro ⟨γ, A, B, hγ, hA, hB, hform⟩
    rw [isLatticeSol3D_binomialPoly_22_plaquette_iff]
    intro i j k
    have hplaq : ∀ n : ℤ,
        plaquette1 u (n, j, k) = κ ^ n * (γ (j, k) * γ (j + 1, k) * γ (j, k + 1) * γ (j + 1, k + 1)) := by
      intro n
      dsimp only [plaquette1]
      rw [hform n j k, hform n (j + 1) k, hform n j (k + 1), hform n (j + 1) (k + 1)]
      have hev := plaquette_even_prod (κ ^ n) j k
      have hchk :
          (if Even (j + k) then A (n, j) * B (n, k) else (A (n, j) * B (n, k))⁻¹) *
          (if Even (j + 1 + k) then A (n, j + 1) * B (n, k) else (A (n, j + 1) * B (n, k))⁻¹) *
          (if Even (j + (k + 1)) then A (n, j) * B (n, k + 1) else (A (n, j) * B (n, k + 1))⁻¹) *
          (if Even (j + 1 + (k + 1)) then A (n, j + 1) * B (n, k + 1)
            else (A (n, j + 1) * B (n, k + 1))⁻¹) = 1 :=
        (plaquette_2D_eq_one_iff (w := fun p ↦
          if Even (p.1 + p.2) then A (n, p.1) * B (n, p.2) else (A (n, p.1) * B (n, p.2))⁻¹)
          (fun p ↦ by split_ifs; exact mul_ne_zero (hA _) (hB _); exact inv_ne_zero (mul_ne_zero (hA _) (hB _)))).mpr
          ⟨fun j' ↦ A (n, j'), fun k' ↦ B (n, k'), fun j' ↦ hA _, fun k' ↦ hB _, fun _ _ ↦ rfl⟩ j k
      calc
        γ (j, k) * (if Even j ∧ Even k then κ ^ n else 1) *
            (if Even (j + k) then A (n, j) * B (n, k) else (A (n, j) * B (n, k))⁻¹) *
          (γ (j + 1, k) * (if Even (j + 1) ∧ Even k then κ ^ n else 1) *
            (if Even (j + 1 + k) then A (n, j + 1) * B (n, k) else (A (n, j + 1) * B (n, k))⁻¹)) *
          (γ (j, k + 1) * (if Even j ∧ Even (k + 1) then κ ^ n else 1) *
            (if Even (j + (k + 1)) then A (n, j) * B (n, k + 1) else (A (n, j) * B (n, k + 1))⁻¹)) *
          (γ (j + 1, k + 1) * (if Even (j + 1) ∧ Even (k + 1) then κ ^ n else 1) *
            (if Even (j + 1 + (k + 1)) then A (n, j + 1) * B (n, k + 1)
              else (A (n, j + 1) * B (n, k + 1))⁻¹))
            = (γ (j, k) * γ (j + 1, k) * γ (j, k + 1) * γ (j + 1, k + 1)) *
              ((if Even j ∧ Even k then κ ^ n else 1) *
                (if Even (j + 1) ∧ Even k then κ ^ n else 1) *
                (if Even j ∧ Even (k + 1) then κ ^ n else 1) *
                (if Even (j + 1) ∧ Even (k + 1) then κ ^ n else 1)) *
              ((if Even (j + k) then A (n, j) * B (n, k) else (A (n, j) * B (n, k))⁻¹) *
                (if Even (j + 1 + k) then A (n, j + 1) * B (n, k) else (A (n, j + 1) * B (n, k))⁻¹) *
                (if Even (j + (k + 1)) then A (n, j) * B (n, k + 1) else (A (n, j) * B (n, k + 1))⁻¹) *
                (if Even (j + 1 + (k + 1)) then A (n, j + 1) * B (n, k + 1)
                  else (A (n, j + 1) * B (n, k + 1))⁻¹)) := by ring
        _ = (γ (j, k) * γ (j + 1, k) * γ (j, k + 1) * γ (j + 1, k + 1)) * κ ^ n * 1 := by
              rw [hev, hchk]
        _ = κ ^ n * (γ (j, k) * γ (j + 1, k) * γ (j, k + 1) * γ (j + 1, k + 1)) := by ring
    rw [hplaq (i + 1), hplaq i, zpow_add₀ hκ, zpow_one]
    ring

/-! ### Index `i = 29` (`{2, 4, 6, 7}`, rigid facet along axis 2) -/

theorem isLatticeSol3D_binomialPoly_29_plaquette_iff (κ : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (binomialPoly 29 κ) u ↔
      ∀ i j k : ℤ, plaquette2 u (i, j + 1, k) = κ * plaquette2 u (i, j, k) := by
  constructor <;> intro h i j k
  · have hcube := h i j k
    rw [eval_binomialPoly_29, sub_eq_zero] at hcube
    dsimp only [plaquette2]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7] at hcube
    linear_combination hcube
  · rw [eval_binomialPoly_29, sub_eq_zero]
    have h1 := h i j k
    dsimp only [plaquette2] at h1
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
    linear_combination h1

theorem plaquette2_eq_zpow_of_sol {κ : K} (hκ : κ ≠ 0) {u : ℤ × ℤ × ℤ → K}
    (hu : IsLatticeSol3D (binomialPoly 29 κ) u) (i j k : ℤ) :
    plaquette2 u (i, j, k) = κ ^ j * plaquette2 u (i, 0, k) :=
  int_geom_of_step (f := fun n ↦ plaquette2 u (i, n, k)) hκ
    (fun n ↦ (isLatticeSol3D_binomialPoly_29_plaquette_iff κ u).mp hu i n k) j

/-- **Exact complete general solution of `binomialPoly 29 κ`** (`X₂X₄X₆X₇ = κ X₀X₁X₃X₅`). -/
theorem isLatticeSol3D_binomialPoly_29_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (binomialPoly 29 κ) u ↔
      ∃ γ A B : ℤ × ℤ → K,
        (∀ p, γ p ≠ 0) ∧ (∀ p, A p ≠ 0) ∧ (∀ p, B p ≠ 0) ∧
        ∀ i j k : ℤ,
          u (i, j, k) = γ (i, k) * (if Even i ∧ Even k then κ ^ j else 1) *
            (if Even (i + k) then A (j, i) * B (j, k) else (A (j, i) * B (j, k))⁻¹) := by
  constructor
  · intro hsol
    let γ : ℤ × ℤ → K := fun p ↦ u (p.1, 0, p.2)
    have hγ : ∀ p, γ p ≠ 0 := fun p ↦ hu _
    let w : ℤ × ℤ × ℤ → K :=
      fun p ↦ u p / (γ (p.1, p.2.2) * (if Even p.1 ∧ Even p.2.2 then κ ^ p.2.1 else 1))
    have hbase : ∀ p : ℤ × ℤ × ℤ,
        γ (p.1, p.2.2) * (if Even p.1 ∧ Even p.2.2 then κ ^ p.2.1 else 1) ≠ 0 := by
      intro p
      refine mul_ne_zero (hγ _) ?_
      split_ifs
      · exact zpow_ne_zero _ hκ
      · exact one_ne_zero
    have hw0 : ∀ p, w p ≠ 0 := fun p ↦ div_ne_zero (hu p) (hbase p)
    have hw_plaq : ∀ j i k : ℤ,
        w (i, j, k) * w (i + 1, j, k) * w (i, j, k + 1) * w (i + 1, j, k + 1) = 1 := by
      intro j i k
      have hp := plaquette2_eq_zpow_of_sol hκ hsol i j k
      dsimp only [w]
      have h1 := hbase (i, j, k)
      have h2 := hbase (i + 1, j, k)
      have h3 := hbase (i, j, k + 1)
      have h4 := hbase (i + 1, j, k + 1)
      have hev := plaquette_even_prod (κ ^ j) i k
      rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
        div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)]
      calc
        u (i, j, k) * u (i + 1, j, k) * u (i, j, k + 1) * u (i + 1, j, k + 1)
            = κ ^ j * (γ (i, k) * γ (i + 1, k) * γ (i, k + 1) * γ (i + 1, k + 1)) := hp
        _ = (γ (i, k) * γ (i + 1, k) * γ (i, k + 1) * γ (i + 1, k + 1)) *
            ((if Even i ∧ Even k then κ ^ j else 1) *
              (if Even (i + 1) ∧ Even k then κ ^ j else 1) *
              (if Even i ∧ Even (k + 1) then κ ^ j else 1) *
              (if Even (i + 1) ∧ Even (k + 1) then κ ^ j else 1)) := by
            rw [hev]; ring
        _ = γ (i, k) * (if Even i ∧ Even k then κ ^ j else 1) *
            (γ (i + 1, k) * (if Even (i + 1) ∧ Even k then κ ^ j else 1)) *
            (γ (i, k + 1) * (if Even i ∧ Even (k + 1) then κ ^ j else 1)) *
            (γ (i + 1, k + 1) * (if Even (i + 1) ∧ Even (k + 1) then κ ^ j else 1)) := by ring
    have hex : ∀ j : ℤ, ∃ Aj Bj : ℤ → K, (∀ i, Aj i ≠ 0) ∧ (∀ k, Bj k ≠ 0) ∧
        ∀ i k : ℤ, w (i, j, k) = if Even (i + k) then Aj i * Bj k else (Aj i * Bj k)⁻¹ := by
      intro j
      exact (plaquette_2D_eq_one_iff (w := fun p ↦ w (p.1, j, p.2)) (fun p ↦ hw0 _)).mp
        (hw_plaq j)
    choose A' B' hA' hB' hwform using hex
    refine ⟨γ, fun p ↦ A' p.1 p.2, fun p ↦ B' p.1 p.2, hγ,
      fun p ↦ hA' p.1 p.2, fun p ↦ hB' p.1 p.2, fun i j k ↦ ?_⟩
    have h1 := hwform j i k
    dsimp only [w] at h1
    rw [← h1]
    exact (mul_div_cancel₀ _ (hbase (i, j, k))).symm
  · rintro ⟨γ, A, B, hγ, hA, hB, hform⟩
    rw [isLatticeSol3D_binomialPoly_29_plaquette_iff]
    intro i j k
    have hplaq : ∀ n : ℤ,
        plaquette2 u (i, n, k) = κ ^ n * (γ (i, k) * γ (i + 1, k) * γ (i, k + 1) * γ (i + 1, k + 1)) := by
      intro n
      dsimp only [plaquette2]
      rw [hform i n k, hform (i + 1) n k, hform i n (k + 1), hform (i + 1) n (k + 1)]
      have hev := plaquette_even_prod (κ ^ n) i k
      have hchk :
          (if Even (i + k) then A (n, i) * B (n, k) else (A (n, i) * B (n, k))⁻¹) *
          (if Even (i + 1 + k) then A (n, i + 1) * B (n, k) else (A (n, i + 1) * B (n, k))⁻¹) *
          (if Even (i + (k + 1)) then A (n, i) * B (n, k + 1) else (A (n, i) * B (n, k + 1))⁻¹) *
          (if Even (i + 1 + (k + 1)) then A (n, i + 1) * B (n, k + 1)
            else (A (n, i + 1) * B (n, k + 1))⁻¹) = 1 :=
        (plaquette_2D_eq_one_iff (w := fun p ↦
          if Even (p.1 + p.2) then A (n, p.1) * B (n, p.2) else (A (n, p.1) * B (n, p.2))⁻¹)
          (fun p ↦ by split_ifs; exact mul_ne_zero (hA _) (hB _); exact inv_ne_zero (mul_ne_zero (hA _) (hB _)))).mpr
          ⟨fun i' ↦ A (n, i'), fun k' ↦ B (n, k'), fun i' ↦ hA _, fun k' ↦ hB _, fun _ _ ↦ rfl⟩ i k
      calc
        γ (i, k) * (if Even i ∧ Even k then κ ^ n else 1) *
            (if Even (i + k) then A (n, i) * B (n, k) else (A (n, i) * B (n, k))⁻¹) *
          (γ (i + 1, k) * (if Even (i + 1) ∧ Even k then κ ^ n else 1) *
            (if Even (i + 1 + k) then A (n, i + 1) * B (n, k) else (A (n, i + 1) * B (n, k))⁻¹)) *
          (γ (i, k + 1) * (if Even i ∧ Even (k + 1) then κ ^ n else 1) *
            (if Even (i + (k + 1)) then A (n, i) * B (n, k + 1) else (A (n, i) * B (n, k + 1))⁻¹)) *
          (γ (i + 1, k + 1) * (if Even (i + 1) ∧ Even (k + 1) then κ ^ n else 1) *
            (if Even (i + 1 + (k + 1)) then A (n, i + 1) * B (n, k + 1)
              else (A (n, i + 1) * B (n, k + 1))⁻¹))
            = (γ (i, k) * γ (i + 1, k) * γ (i, k + 1) * γ (i + 1, k + 1)) *
              ((if Even i ∧ Even k then κ ^ n else 1) *
                (if Even (i + 1) ∧ Even k then κ ^ n else 1) *
                (if Even i ∧ Even (k + 1) then κ ^ n else 1) *
                (if Even (i + 1) ∧ Even (k + 1) then κ ^ n else 1)) *
              ((if Even (i + k) then A (n, i) * B (n, k) else (A (n, i) * B (n, k))⁻¹) *
                (if Even (i + 1 + k) then A (n, i + 1) * B (n, k) else (A (n, i + 1) * B (n, k))⁻¹) *
                (if Even (i + (k + 1)) then A (n, i) * B (n, k + 1) else (A (n, i) * B (n, k + 1))⁻¹) *
                (if Even (i + 1 + (k + 1)) then A (n, i + 1) * B (n, k + 1)
                  else (A (n, i + 1) * B (n, k + 1))⁻¹)) := by ring
        _ = (γ (i, k) * γ (i + 1, k) * γ (i, k + 1) * γ (i + 1, k + 1)) * κ ^ n * 1 := by
              rw [hev, hchk]
        _ = κ ^ n * (γ (i, k) * γ (i + 1, k) * γ (i, k + 1) * γ (i + 1, k + 1)) := by ring
    rw [hplaq (j + 1), hplaq j, zpow_add₀ hκ, zpow_one]
    ring

/-! ### Index `i = 33` (`{3, 5, 6, 7}`, rigid facet along axis 3) -/

theorem isLatticeSol3D_binomialPoly_33_plaquette_iff (κ : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (binomialPoly 33 κ) u ↔
      ∀ i j k : ℤ, plaquette3 u (i, j, k + 1) = κ * plaquette3 u (i, j, k) := by
  constructor <;> intro h i j k
  · have hcube := h i j k
    rw [eval_binomialPoly_33, sub_eq_zero] at hcube
    dsimp only [plaquette3]
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7] at hcube
    linear_combination hcube
  · rw [eval_binomialPoly_33, sub_eq_zero]
    have h1 := h i j k
    dsimp only [plaquette3] at h1
    simp only [cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
    linear_combination h1

theorem plaquette3_eq_zpow_of_sol {κ : K} (hκ : κ ≠ 0) {u : ℤ × ℤ × ℤ → K}
    (hu : IsLatticeSol3D (binomialPoly 33 κ) u) (i j k : ℤ) :
    plaquette3 u (i, j, k) = κ ^ k * plaquette3 u (i, j, 0) :=
  int_geom_of_step (f := fun n ↦ plaquette3 u (i, j, n)) hκ
    (fun n ↦ (isLatticeSol3D_binomialPoly_33_plaquette_iff κ u).mp hu i j n) k

/-- **Exact complete general solution of `binomialPoly 33 κ`** (`X₃X₅X₆X₇ = κ X₀X₁X₂X₄`). -/
theorem isLatticeSol3D_binomialPoly_33_iff {κ : K} (hκ : κ ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (binomialPoly 33 κ) u ↔
      ∃ γ A B : ℤ × ℤ → K,
        (∀ p, γ p ≠ 0) ∧ (∀ p, A p ≠ 0) ∧ (∀ p, B p ≠ 0) ∧
        ∀ i j k : ℤ,
          u (i, j, k) = γ (i, j) * (if Even i ∧ Even j then κ ^ k else 1) *
            (if Even (i + j) then A (k, i) * B (k, j) else (A (k, i) * B (k, j))⁻¹) := by
  constructor
  · intro hsol
    let γ : ℤ × ℤ → K := fun p ↦ u (p.1, p.2, 0)
    have hγ : ∀ p, γ p ≠ 0 := fun p ↦ hu _
    let w : ℤ × ℤ × ℤ → K :=
      fun p ↦ u p / (γ (p.1, p.2.1) * (if Even p.1 ∧ Even p.2.1 then κ ^ p.2.2 else 1))
    have hbase : ∀ p : ℤ × ℤ × ℤ,
        γ (p.1, p.2.1) * (if Even p.1 ∧ Even p.2.1 then κ ^ p.2.2 else 1) ≠ 0 := by
      intro p
      refine mul_ne_zero (hγ _) ?_
      split_ifs
      · exact zpow_ne_zero _ hκ
      · exact one_ne_zero
    have hw0 : ∀ p, w p ≠ 0 := fun p ↦ div_ne_zero (hu p) (hbase p)
    have hw_plaq : ∀ k i j : ℤ,
        w (i, j, k) * w (i + 1, j, k) * w (i, j + 1, k) * w (i + 1, j + 1, k) = 1 := by
      intro k i j
      have hp := plaquette3_eq_zpow_of_sol hκ hsol i j k
      dsimp only [w]
      have h1 := hbase (i, j, k)
      have h2 := hbase (i + 1, j, k)
      have h3 := hbase (i, j + 1, k)
      have h4 := hbase (i + 1, j + 1, k)
      have hev := plaquette_even_prod (κ ^ k) i j
      rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
        div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)]
      calc
        u (i, j, k) * u (i + 1, j, k) * u (i, j + 1, k) * u (i + 1, j + 1, k)
            = κ ^ k * (γ (i, j) * γ (i + 1, j) * γ (i, j + 1) * γ (i + 1, j + 1)) := hp
        _ = (γ (i, j) * γ (i + 1, j) * γ (i, j + 1) * γ (i + 1, j + 1)) *
            ((if Even i ∧ Even j then κ ^ k else 1) *
              (if Even (i + 1) ∧ Even j then κ ^ k else 1) *
              (if Even i ∧ Even (j + 1) then κ ^ k else 1) *
              (if Even (i + 1) ∧ Even (j + 1) then κ ^ k else 1)) := by
            rw [hev]; ring
        _ = γ (i, j) * (if Even i ∧ Even j then κ ^ k else 1) *
            (γ (i + 1, j) * (if Even (i + 1) ∧ Even j then κ ^ k else 1)) *
            (γ (i, j + 1) * (if Even i ∧ Even (j + 1) then κ ^ k else 1)) *
            (γ (i + 1, j + 1) * (if Even (i + 1) ∧ Even (j + 1) then κ ^ k else 1)) := by ring
    have hex : ∀ k : ℤ, ∃ Ak Bk : ℤ → K, (∀ i, Ak i ≠ 0) ∧ (∀ j, Bk j ≠ 0) ∧
        ∀ i j : ℤ, w (i, j, k) = if Even (i + j) then Ak i * Bk j else (Ak i * Bk j)⁻¹ := by
      intro k
      exact (plaquette_2D_eq_one_iff (w := fun p ↦ w (p.1, p.2, k)) (fun p ↦ hw0 _)).mp
        (hw_plaq k)
    choose A' B' hA' hB' hwform using hex
    refine ⟨γ, fun p ↦ A' p.1 p.2, fun p ↦ B' p.1 p.2, hγ,
      fun p ↦ hA' p.1 p.2, fun p ↦ hB' p.1 p.2, fun i j k ↦ ?_⟩
    have h1 := hwform k i j
    dsimp only [w] at h1
    rw [← h1]
    exact (mul_div_cancel₀ _ (hbase (i, j, k))).symm
  · rintro ⟨γ, A, B, hγ, hA, hB, hform⟩
    rw [isLatticeSol3D_binomialPoly_33_plaquette_iff]
    intro i j k
    have hplaq : ∀ n : ℤ,
        plaquette3 u (i, j, n) = κ ^ n * (γ (i, j) * γ (i + 1, j) * γ (i, j + 1) * γ (i + 1, j + 1)) := by
      intro n
      dsimp only [plaquette3]
      rw [hform i j n, hform (i + 1) j n, hform i (j + 1) n, hform (i + 1) (j + 1) n]
      have hev := plaquette_even_prod (κ ^ n) i j
      have hchk :
          (if Even (i + j) then A (n, i) * B (n, j) else (A (n, i) * B (n, j))⁻¹) *
          (if Even (i + 1 + j) then A (n, i + 1) * B (n, j) else (A (n, i + 1) * B (n, j))⁻¹) *
          (if Even (i + (j + 1)) then A (n, i) * B (n, j + 1) else (A (n, i) * B (n, j + 1))⁻¹) *
          (if Even (i + 1 + (j + 1)) then A (n, i + 1) * B (n, j + 1)
            else (A (n, i + 1) * B (n, j + 1))⁻¹) = 1 :=
        (plaquette_2D_eq_one_iff (w := fun p ↦
          if Even (p.1 + p.2) then A (n, p.1) * B (n, p.2) else (A (n, p.1) * B (n, p.2))⁻¹)
          (fun p ↦ by split_ifs; exact mul_ne_zero (hA _) (hB _); exact inv_ne_zero (mul_ne_zero (hA _) (hB _)))).mpr
          ⟨fun i' ↦ A (n, i'), fun j' ↦ B (n, j'), fun i' ↦ hA _, fun j' ↦ hB _, fun _ _ ↦ rfl⟩ i j
      calc
        γ (i, j) * (if Even i ∧ Even j then κ ^ n else 1) *
            (if Even (i + j) then A (n, i) * B (n, j) else (A (n, i) * B (n, j))⁻¹) *
          (γ (i + 1, j) * (if Even (i + 1) ∧ Even j then κ ^ n else 1) *
            (if Even (i + 1 + j) then A (n, i + 1) * B (n, j) else (A (n, i + 1) * B (n, j))⁻¹)) *
          (γ (i, j + 1) * (if Even i ∧ Even (j + 1) then κ ^ n else 1) *
            (if Even (i + (j + 1)) then A (n, i) * B (n, j + 1) else (A (n, i) * B (n, j + 1))⁻¹)) *
          (γ (i + 1, j + 1) * (if Even (i + 1) ∧ Even (j + 1) then κ ^ n else 1) *
            (if Even (i + 1 + (j + 1)) then A (n, i + 1) * B (n, j + 1)
              else (A (n, i + 1) * B (n, j + 1))⁻¹))
            = (γ (i, j) * γ (i + 1, j) * γ (i, j + 1) * γ (i + 1, j + 1)) *
              ((if Even i ∧ Even j then κ ^ n else 1) *
                (if Even (i + 1) ∧ Even j then κ ^ n else 1) *
                (if Even i ∧ Even (j + 1) then κ ^ n else 1) *
                (if Even (i + 1) ∧ Even (j + 1) then κ ^ n else 1)) *
              ((if Even (i + j) then A (n, i) * B (n, j) else (A (n, i) * B (n, j))⁻¹) *
                (if Even (i + 1 + j) then A (n, i + 1) * B (n, j) else (A (n, i + 1) * B (n, j))⁻¹) *
                (if Even (i + (j + 1)) then A (n, i) * B (n, j + 1) else (A (n, i) * B (n, j + 1))⁻¹) *
                (if Even (i + 1 + (j + 1)) then A (n, i + 1) * B (n, j + 1)
                  else (A (n, i + 1) * B (n, j + 1))⁻¹)) := by ring
        _ = (γ (i, j) * γ (i + 1, j) * γ (i, j + 1) * γ (i + 1, j + 1)) * κ ^ n * 1 := by
              rw [hev, hchk]
        _ = κ ^ n * (γ (i, j) * γ (i + 1, j) * γ (i, j + 1) * γ (i + 1, j + 1)) := by ring
    rw [hplaq (k + 1), hplaq k, zpow_add₀ hκ, zpow_one]
    ring

end RigidFacets

/-! ## 5. Abelian-group & tropicalization theory -/

section AbelianTropical

/-- Additive / tropical version of `binomialPoly i` in any commutative additive group `G`
(covering `(ℝ, +)`, `(ℤ, +)`, and elliptic curve groups `E(K)`). -/
def IsAddBinomSol {G : Type*} [AddCommGroup G] (i : Fin 35) (c : G) (φ : ℤ × ℤ × ℤ → G) : Prop :=
  ∀ x y z : ℤ,
    ∑ v ∈ support i, cubeVertices3D φ x y z v =
      c + ∑ v ∈ complement i, cubeVertices3D φ x y z v

private theorem map_finset_sum_to_prod {G K : Type*} [AddCommGroup G] [Field K]
    (e : G → K) (he0 : e 0 = 1) (he_add : ∀ a b, e (a + b) = e a * e b)
    {ι : Type*} (s : Finset ι) (f : ι → G) :
    e (∑ x ∈ s, f x) = ∏ x ∈ s, e (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [he0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, he_add, ih]

/-- **Homomorphism Lift Theorem**: any group homomorphism `e : (G, +) → (Kˣ, *)` lifts every
additive/tropical solution `φ` of `IsAddBinomSol i c` to a multiplicative lattice solution
`e ∘ φ` of `binomialPoly i (e c)`. -/
theorem isLatticeSol3D_binomialPoly_of_isAddBinomSol {G K : Type*} [AddCommGroup G] [Field K]
    (i : Fin 35) (c : G) (φ : ℤ × ℤ × ℤ → G)
    (e : G → K) (he0 : e 0 = 1) (he_add : ∀ a b, e (a + b) = e a * e b)
    (hφ : IsAddBinomSol i c φ) :
    IsLatticeSol3D (binomialPoly i (e c)) (fun p ↦ e (φ p)) := by
  intro x y z
  rw [eval_binomialPoly_eq, sub_eq_zero]
  have hcomp : ∀ v : Fin 8, cubeVertices3D (fun p ↦ e (φ p)) x y z v = e (cubeVertices3D φ x y z v) := by
    intro v; fin_cases v <;> rfl
  simp_rw [hcomp, ← map_finset_sum_to_prod e he0 he_add]
  rw [← he_add, hφ x y z]

/-- **Homomorphism Lift Theorem (bundled `MonoidHom` version)** for `e : Multiplicative G →* Kˣ`. -/
theorem isLatticeSol3D_binomialPoly_of_isAddBinomSol_hom {G K : Type*} [AddCommGroup G] [Field K]
    (i : Fin 35) (c : G) (φ : ℤ × ℤ × ℤ → G)
    (e : Multiplicative G →* Kˣ)
    (hφ : IsAddBinomSol i c φ) :
    IsLatticeSol3D (binomialPoly i ((e (Multiplicative.ofAdd c) : Kˣ) : K))
      (fun p ↦ ((e (Multiplicative.ofAdd (φ p)) : Kˣ) : K)) :=
  isLatticeSol3D_binomialPoly_of_isAddBinomSol i c φ
    (fun g ↦ ((e (Multiplicative.ofAdd g) : Kˣ) : K))
    (by simp)
    (fun a b ↦ by simp [ofAdd_add, map_mul])
    hφ

/-- **Exact complete additive / tropical general solution for `i = 15`** in ANY `AddCommGroup G`:
`φ` solves `IsAddBinomSol 15 c` iff `φ(i, j, k) = (i * j * k) • c + α(i, j) + β(i, k) + γ(j, k)`. -/
theorem isAddBinomSol_15_iff {G : Type*} [AddCommGroup G] (c : G) (φ : ℤ × ℤ × ℤ → G) :
    IsAddBinomSol 15 c φ ↔
      ∃ α β γ : ℤ × ℤ → G,
        ∀ i j k : ℤ, φ (i, j, k) = (i * j * k) • c + α (i, j) + β (i, k) + γ (j, k) := by
  have hs : support 15 = ({1, 2, 3, 7} : Finset (Fin 8)) := by decide
  have hc : complement 15 = ({0, 4, 5, 6} : Finset (Fin 8)) := by decide
  have hsum : ∀ (f : ℤ × ℤ × ℤ → G) (i j k : ℤ),
      (∑ v ∈ support 15, cubeVertices3D f i j k v =
        c + ∑ v ∈ complement 15, cubeVertices3D f i j k v) ↔
      f (i + 1, j, k) + f (i, j + 1, k) + f (i, j, k + 1) + f (i + 1, j + 1, k + 1) =
        c + (f (i, j, k) + f (i + 1, j + 1, k) + f (i + 1, j, k + 1) + f (i, j + 1, k + 1)) := by
    intro f i j k
    rw [hs, hc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true,
      cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
    abel_nf
  constructor
  · intro hsol
    let ψ : ℤ × ℤ × ℤ → G := fun p ↦ φ p - (p.1 * p.2.1 * p.2.2) • c
    have hψ : ∀ i j k : ℤ,
        ψ (i + 1, j, k) + ψ (i, j + 1, k) + ψ (i, j, k + 1) + ψ (i + 1, j + 1, k + 1) =
          ψ (i, j, k) + ψ (i + 1, j + 1, k) + ψ (i + 1, j, k + 1) + ψ (i, j + 1, k + 1) := by
      intro i j k
      have h1 := (hsum φ i j k).mp (hsol i j k)
      have hc_id :
          ((i + 1) * j * k) • c + (i * (j + 1) * k) • c + (i * j * (k + 1)) • c +
            ((i + 1) * (j + 1) * (k + 1)) • c =
          c + ((i * j * k) • c + ((i + 1) * (j + 1) * k) • c +
            ((i + 1) * j * (k + 1)) • c + (i * (j + 1) * (k + 1)) • c) := by
        rw [← add_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul]
        conv_rhs => lhs; rw [← one_zsmul c]
        rw [← add_zsmul]
        congr 1
        ring
      dsimp only [ψ]
      have := congrArg₂ (· - ·) h1 hc_id
      abel_nf at this ⊢
      exact this
    let α : ℤ × ℤ → G := fun p ↦ ψ (p.1, p.2, 0) + ψ (0, 0, 0) - ψ (0, p.2, 0) - ψ (p.1, 0, 0)
    let β : ℤ × ℤ → G := fun p ↦ ψ (p.1, 0, p.2) - ψ (0, 0, p.2)
    let γ : ℤ × ℤ → G := fun p ↦ ψ (0, p.1, p.2)
    let w : ℤ × ℤ × ℤ → G := fun p ↦ α (p.1, p.2.1) + β (p.1, p.2.2) + γ (p.2.1, p.2.2)
    have hw : ∀ i j k : ℤ,
        w (i + 1, j, k) + w (i, j + 1, k) + w (i, j, k + 1) + w (i + 1, j + 1, k + 1) =
          w (i, j, k) + w (i + 1, j + 1, k) + w (i + 1, j, k + 1) + w (i, j + 1, k + 1) := by
      intro i j k; dsimp only [w]; abel
    let r : ℤ × ℤ × ℤ → G := fun p ↦ ψ p - w p
    have hr_i0 : ∀ j k : ℤ, r (0, j, k) = 0 := fun j k ↦ by dsimp only [r, w, α, β, γ]; abel
    have hr_j0 : ∀ i k : ℤ, r (i, 0, k) = 0 := fun i k ↦ by dsimp only [r, w, α, β, γ]; abel
    have hr_k0 : ∀ i j : ℤ, r (i, j, 0) = 0 := fun i j ↦ by dsimp only [r, w, α, β, γ]; abel
    have hr_eq : ∀ i j k : ℤ,
        r (i + 1, j, k) + r (i, j + 1, k) + r (i, j, k + 1) + r (i + 1, j + 1, k + 1) =
          r (i, j, k) + r (i + 1, j + 1, k) + r (i + 1, j, k + 1) + r (i, j + 1, k + 1) := by
      intro i j k
      dsimp only [r]
      have := congrArg₂ (· - ·) (hψ i j k) (hw i j k)
      abel_nf at this ⊢
      exact this
    let d1 : ℤ × ℤ × ℤ → G := fun p ↦ r (p.1, p.2.1, p.2.2 + 1) - r (p.1, p.2.1, p.2.2)
    have hd2_step : ∀ j k i : ℤ,
        d1 (i + 1, j + 1, k) - d1 (i + 1, j, k) = d1 (i, j + 1, k) - d1 (i, j, k) := by
      intro j k i
      have h := hr_eq i j k
      dsimp only [d1]
      rw [← sub_eq_zero] at h ⊢
      abel_nf at h ⊢
      exact h
    have hd1_step_j : ∀ i k j : ℤ, d1 (i, j + 1, k) = d1 (i, j, k) := by
      intro i k j
      have hc := int_const_of_step (f := fun i' ↦ d1 (i', j + 1, k) - d1 (i', j, k)) (hd2_step j k) i
      have h0 : d1 (0, j + 1, k) - d1 (0, j, k) = 0 := by
        dsimp only [d1]; rw [hr_i0, hr_i0, hr_i0, hr_i0]; abel
      exact sub_eq_zero.mp (hc.trans h0)
    have hr_step_k : ∀ i j k : ℤ, r (i, j, k + 1) = r (i, j, k) := by
      intro i j k
      have hc := int_const_of_step (f := fun j' ↦ d1 (i, j', k)) (hd1_step_j i k) j
      have h0 : d1 (i, 0, k) = 0 := by
        dsimp only [d1]; rw [hr_j0, hr_j0, sub_self]
      exact sub_eq_zero.mp (hc.trans h0)
    have hr_zero : ∀ i j k : ℤ, r (i, j, k) = 0 := fun i j k ↦ by
      rw [int_const_of_step (f := fun k' ↦ r (i, j, k')) (hr_step_k i j) k, hr_k0]
    refine ⟨α, β, γ, fun i j k ↦ ?_⟩
    have hψw : ψ (i, j, k) = w (i, j, k) := sub_eq_zero.mp (hr_zero i j k)
    dsimp only [ψ, w] at hψw
    have := eq_add_of_sub_eq hψw
    rw [this]
    abel
  · rintro ⟨α, β, γ, hform⟩ i j k
    rw [hsum]
    simp only [hform]
    have hc_id :
        ((i + 1) * j * k) • c + (i * (j + 1) * k) • c + (i * j * (k + 1)) • c +
          ((i + 1) * (j + 1) * (k + 1)) • c =
        c + ((i * j * k) • c + ((i + 1) * (j + 1) * k) • c +
          ((i + 1) * j * (k + 1)) • c + (i * (j + 1) * (k + 1)) • c) := by
      rw [← add_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul]
      conv_rhs => lhs; rw [← one_zsmul c]
      rw [← add_zsmul]
      congr 1
      ring
    abel_nf
    abel_nf at hc_id
    rw [← sub_eq_zero] at hc_id ⊢
    abel_nf at hc_id ⊢
    exact hc_id

end AbelianTropical

end

end IntegrableSystems.CubeType.O2SolutionTheory
