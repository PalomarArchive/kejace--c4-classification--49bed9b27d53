module

public import IntegrableSystems.Classification.O2SolutionTheory.Basic

/-!
# Solution Theory of the Reducible / Guarded Sector (`O2GuardQuotient.GuardList`)

Proves exact dimensional-reduction and foliation solution theorems on `ℤ³` for all four guarded
kernel strata, and lifts them to arbitrary guarded sources `P = A * R` in
`O2GuardQuotient.GuardedAt` / `O2GuardQuotient.GuardList`:

1. **Vertex kernel** `C l * X 7 + C m` (`l ≠ 0`): exact `iff` constant characterization
   `u ≡ -m / l` (0D reduction), plus content-product lifts `A * (C l * X 7 + C m)`.
2. **Top-edge kernels** `C a * X e * X 7 + C b * X 7 + C c * X e + C d` (`e ∈ {4, 5, 6}`):
   exact `iff` foliation into independent 1D Möbius recurrences along axis `k` (`e = 4`),
   `j` (`e = 5`), or `i` (`e = 6`), with exact geometric `iff` general solutions
   `(-p)^k f(i, j)`, `(-p)^j f(i, k)`, `(-p)^i f(j, k)` for the linear specializations `C p * X e + X 7`.
3. **Face-pairing kernels** on the three principal squares `{1, 4, 5, 7}`, `{2, 4, 6, 7}`,
   `{3, 5, 6, 7}`:
   * Type I (`X 1 * X 7 + C l * X 4 * X 5` and analogues): exact `iff` 2D slice foliation and
     exact complete (`iff`) nonvanishing general solution `(-l)^(j * k) * α(i, j) * β(i, k)`.
   * Type II (`X 4 * X 7 + C l * X 1 * X 5` and analogues): exact `iff` 2D slice foliation and
     exact complete (`iff`) nonvanishing general solution with 2-periodic parity alternation
     `(if Even k then α(i, j) else (-l)^j / α(i, j)) * β(i, k)`.
4. **Cubic-face kernel** on `{1, 4, 5, 7}`:
   `C r₀ * X 4 * X 5 * X 7 + C r₁ * X 1 * X 5 * X 7 + C r₂ * X 1 * X 4 * X 7 + C r₃ * X 1 * X 4 * X 5`
   with `r₀ * r₃ = r₁ * r₂` and `r_m ≠ 0`: exact `iff` 2D slice foliation, exact reciprocal
   linearization `v = 1 / u`, and exact complete (`iff`) nonvanishing general solution
   `u(i, j, k) = 1 / ((-r₁ / r₀)^(-j) * α(i, k) + (-r₂ / r₀)^(-k) * β(i, j))`.
5. **Master guarded-sector foliation corollary**: connects directly to `O2GuardQuotient.GuardedAt`
   and `O2GuardQuotient.GuardList`, showing that every guarded source `P = A * R` inherits the
   exact 0D/1D/2D foliation solutions of its kernel `R`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SolutionTheory

open Function Finset MvPolynomial
open IntegrableSystems.CubeType

noncomputable section

variable {K : Type*} [Field K]

/-! ## Shared 2D separation and linear helpers -/

section Helpers

/-- **2D multiplicative rank-1 separation (`iff`)**: a nonvanishing 2D field `v : ℤ × ℤ → K`
satisfies `v(a, b) v(a+1, b+1) - v(a+1, b) v(a, b+1) = 0` iff `v(a, b) = α(a) * β(b)` with
nonvanishing `α, β`. -/
private theorem rankOne_2D_iff_of_ne_zero {v : ℤ × ℤ → K} (hv : ∀ a b, v (a, b) ≠ 0) :
    (∀ a b : ℤ, v (a, b) * v (a + 1, b + 1) - v (a + 1, b) * v (a, b + 1) = 0) ↔
      ∃ α β : ℤ → K, (∀ a, α a ≠ 0) ∧ (∀ b, β b ≠ 0) ∧ ∀ a b : ℤ, v (a, b) = α a * β b := by
  constructor
  · intro h
    refine ⟨fun a ↦ v (a, 0), fun b ↦ v (0, b) / v (0, 0),
      fun a ↦ hv a 0, fun b ↦ div_ne_zero (hv 0 b) (hv 0 0), fun a b ↦ ?_⟩
    have hstep_b : ∀ a' b' : ℤ,
        v (a' + 1, b' + 1) / v (a', b' + 1) = v (a' + 1, b') / v (a', b') := by
      intro a' b'
      have h1 := hv a' (b' + 1)
      have h2 := hv a' b'
      have heq := h a' b'
      field_simp
      linear_combination heq
    have hratio_b : ∀ a' : ℤ, v (a' + 1, b) / v (a', b) = v (a' + 1, 0) / v (a', 0) :=
      fun a' ↦ int_const_of_step (f := fun b' ↦ v (a' + 1, b') / v (a', b')) (hstep_b a') b
    have hstep_a : ∀ a' : ℤ, v (a' + 1, b) / v (a' + 1, 0) = v (a', b) / v (a', 0) := by
      intro a'
      have h1 := hv (a' + 1) 0
      have h2 := hv a' 0
      have h3 := hv a' b
      have hr := hratio_b a'
      rw [div_eq_div_iff h3 h2] at hr
      rw [div_eq_div_iff h1 h2]
      linear_combination hr
    have hconst_a := int_const_of_step (f := fun a' ↦ v (a', b) / v (a', 0)) hstep_a a
    have h0 := hv a 0
    calc
      v (a, b) = v (a, 0) * (v (a, b) / v (a, 0)) := by field_simp
      _ = v (a, 0) * (v (0, b) / v (0, 0)) := by rw [hconst_a]
  · rintro ⟨α, β, -, -, hv'⟩ a b
    simp only [hv']
    ring

/-- **2D Type-I multiplicative wave equation (`iff`)** for nonvanishing `u : ℤ × ℤ → K` and `l ≠ 0`:
`u(a, b) u(a+1, b+1) + l u(a+1, b) u(a, b+1) = 0` iff
`u(a, b) = (-l)^(a * b) * α(a) * β(b)` with nonvanishing `α, β`. -/
private theorem faceTypeI_2D_iff {l : K} (hl : l ≠ 0) {u : ℤ × ℤ → K} (hu : ∀ a b, u (a, b) ≠ 0) :
    (∀ a b : ℤ, u (a, b) * u (a + 1, b + 1) + l * u (a + 1, b) * u (a, b + 1) = 0) ↔
      ∃ α β : ℤ → K, (∀ a, α a ≠ 0) ∧ (∀ b, β b ≠ 0) ∧
        ∀ a b : ℤ, u (a, b) = (-l) ^ (a * b) * α a * β b := by
  have hnl : -l ≠ 0 := neg_ne_zero.mpr hl
  let v : ℤ × ℤ → K := fun p ↦ (-l) ^ (-(p.1 * p.2)) * u p
  have hv_ne : ∀ a b, v (a, b) ≠ 0 := fun a b ↦ mul_ne_zero (zpow_ne_zero _ hnl) (hu a b)
  have hu_eq : ∀ a b : ℤ, u (a, b) = (-l) ^ (a * b) * v (a, b) := fun a b ↦ by
    simp only [v]
    rw [← mul_assoc, ← zpow_add₀ hnl, add_neg_cancel, zpow_zero, one_mul]
  have hrel : ∀ a b : ℤ,
      u (a, b) * u (a + 1, b + 1) + l * u (a + 1, b) * u (a, b + 1) =
        (-l) ^ (2 * (a * b) + a + b + 1) *
          (v (a, b) * v (a + 1, b + 1) - v (a + 1, b) * v (a, b + 1)) := by
    intro a b
    rw [hu_eq a b, hu_eq (a + 1) (b + 1), hu_eq (a + 1) b, hu_eq a (b + 1)]
    have e1 : (-l) ^ (a * b) * (-l) ^ ((a + 1) * (b + 1)) =
        (-l) ^ (2 * (a * b) + a + b + 1) := by
      rw [← zpow_add₀ hnl]; congr 1; ring
    have e2 : l * ((-l) ^ ((a + 1) * b) * (-l) ^ (a * (b + 1))) =
        -((-l) ^ (2 * (a * b) + a + b + 1)) := by
      rw [← zpow_add₀ hnl]
      have hpow : (-l) ^ (2 * (a * b) + a + b + 1) = (-l) ^ ((a + 1) * b + a * (b + 1)) * (-l) := by
        rw [← zpow_add_one₀ hnl]; congr 1; ring
      rw [hpow]; ring
    calc
      (-l) ^ (a * b) * v (a, b) * ((-l) ^ ((a + 1) * (b + 1)) * v (a + 1, b + 1)) +
          l * ((-l) ^ ((a + 1) * b) * v (a + 1, b)) * ((-l) ^ (a * (b + 1)) * v (a, b + 1))
        = ((-l) ^ (a * b) * (-l) ^ ((a + 1) * (b + 1))) * (v (a, b) * v (a + 1, b + 1)) +
          (l * ((-l) ^ ((a + 1) * b) * (-l) ^ (a * (b + 1)))) * (v (a + 1, b) * v (a, b + 1)) := by
            ring
      _ = (-l) ^ (2 * (a * b) + a + b + 1) * (v (a, b) * v (a + 1, b + 1)) +
          (-((-l) ^ (2 * (a * b) + a + b + 1))) * (v (a + 1, b) * v (a, b + 1)) := by
            rw [e1, e2]
      _ = (-l) ^ (2 * (a * b) + a + b + 1) *
            (v (a, b) * v (a + 1, b + 1) - v (a + 1, b) * v (a, b + 1)) := by ring
  have hiff :
      (∀ a b : ℤ, u (a, b) * u (a + 1, b + 1) + l * u (a + 1, b) * u (a, b + 1) = 0) ↔
        ∀ a b : ℤ, v (a, b) * v (a + 1, b + 1) - v (a + 1, b) * v (a, b + 1) = 0 := by
    constructor <;> intro h a b
    · have ha := h a b
      rw [hrel] at ha
      exact (mul_eq_zero.mp ha).resolve_left (zpow_ne_zero _ hnl)
    · rw [hrel, h a b, mul_zero]
  rw [hiff, rankOne_2D_iff_of_ne_zero hv_ne]
  constructor
  · rintro ⟨α, β, hα, hβ, hv'⟩
    refine ⟨α, β, hα, hβ, fun a b ↦ ?_⟩
    rw [hu_eq, hv']; ring
  · rintro ⟨α, β, hα, hβ, hu'⟩
    refine ⟨α, β, hα, hβ, fun a b ↦ ?_⟩
    simp only [v, hu']
    have h1 : (-l) ^ (-(a * b)) * (-l) ^ (a * b) = 1 := by
      rw [← zpow_add₀ hnl, neg_add_cancel, zpow_zero]
    calc
      (-l) ^ (-(a * b)) * ((-l) ^ (a * b) * α a * β b)
        = ((-l) ^ (-(a * b)) * (-l) ^ (a * b)) * (α a * β b) := by ring
      _ = α a * β b := by rw [h1, one_mul]

/-- **2D Type-II shifted-ratio equation (`iff`)** for nonvanishing `u : ℤ × ℤ → K` and `l ≠ 0`:
`u(a+1, b) u(a+1, b+1) + l u(a, b) u(a, b+1) = 0` iff
`u(a, b) = (if Even b then α a else (-l)^a / α a) * β b` with nonvanishing `α, β`. -/
private theorem faceTypeII_2D_iff {l : K} (hl : l ≠ 0) {u : ℤ × ℤ → K} (hu : ∀ a b, u (a, b) ≠ 0) :
    (∀ a b : ℤ, u (a + 1, b) * u (a + 1, b + 1) + l * u (a, b) * u (a, b + 1) = 0) ↔
      ∃ α β : ℤ → K, (∀ a, α a ≠ 0) ∧ (∀ b, β b ≠ 0) ∧
        ∀ a b : ℤ, u (a, b) = (if Even b then α a else (-l) ^ a / α a) * β b := by
  have hnl : -l ≠ 0 := neg_ne_zero.mpr hl
  constructor
  · intro h
    let α : ℤ → K := fun a ↦ u (a, 0) / u (0, 0)
    let β : ℤ → K := fun b ↦ u (0, b)
    have hα : ∀ a, α a ≠ 0 := fun a ↦ div_ne_zero (hu a 0) (hu 0 0)
    have hβ : ∀ b, β b ≠ 0 := fun b ↦ hu 0 b
    refine ⟨α, β, hα, hβ, fun a b ↦ ?_⟩
    have hprod : ∀ b' : ℤ,
        u (a, b') * u (a, b' + 1) = (-l) ^ a * (u (0, b') * u (0, b' + 1)) := fun b' ↦
      int_geom_of_step (f := fun a' ↦ u (a', b') * u (a', b' + 1)) hnl (fun a' ↦ by
        have h1 := h a' b'
        linear_combination h1) a
    let r : ℤ → K := fun b' ↦ u (a, b') / β b'
    have hr_ne : ∀ b', r b' ≠ 0 := fun b' ↦ div_ne_zero (hu a b') (hβ b')
    have hr_prod : ∀ b', r b' * r (b' + 1) = (-l) ^ a := by
      intro b'
      simp only [r, β]
      have h1 := hu 0 b'
      have h2 := hu 0 (b' + 1)
      have hp := hprod b'
      field_simp
      linear_combination hp
    let q : ℤ → K := fun b' ↦ if Even b' then r b' else (-l) ^ a / r b'
    have hq_step : ∀ b' : ℤ, q (b' + 1) = q b' := by
      intro b'
      simp only [q]
      by_cases he : Even b'
      · have he1 : ¬ Even (b' + 1) := by rw [Int.even_add_one]; exact not_not.mpr he
        simp only [he, he1, ↓reduceIte]
        rw [div_eq_iff (hr_ne (b' + 1))]
        linear_combination -(hr_prod b')
      · have he1 : Even (b' + 1) := by rw [Int.even_add_one]; exact he
        simp only [he, he1, ↓reduceIte]
        symm
        rw [div_eq_iff (hr_ne b')]
        linear_combination -(hr_prod b')
    have hq_const := int_const_of_step hq_step b
    have hq0 : q 0 = α a := by simp [q, r, α, β]
    rw [hq0] at hq_const
    have hβb := hβ b
    by_cases he : Even b
    · simp only [q, he, ↓reduceIte] at hq_const
      simp only [he, ↓reduceIte]
      calc
        u (a, b) = r b * β b := by simp only [r]; field_simp
        _ = α a * β b := by rw [hq_const]
    · simp only [q, he, ↓reduceIte] at hq_const
      simp only [he, ↓reduceIte]
      have hrb : r b = (-l) ^ a / α a := by
        have hrb0 := hr_ne b
        have hαa := hα a
        rw [div_eq_iff hrb0] at hq_const
        rw [eq_div_iff hαa]
        linear_combination -hq_const
      calc
        u (a, b) = r b * β b := by simp only [r]; field_simp
        _ = (-l) ^ a / α a * β b := by rw [hrb]
  · rintro ⟨α, β, hα, -, hu'⟩ a b
    simp only [hu']
    have hαa := hα a
    have hαa1 := hα (a + 1)
    by_cases he : Even b
    · have he1 : ¬ Even (b + 1) := by rw [Int.even_add_one]; exact not_not.mpr he
      simp only [he, he1, ↓reduceIte, zpow_add_one₀ hnl]
      field_simp
      ring
    · have he1 : Even (b + 1) := by rw [Int.even_add_one]; exact he
      simp only [he, he1, ↓reduceIte, zpow_add_one₀ hnl]
      field_simp
      ring

/-- **2D discrete d'Alembert theorem (`iff`)**: `Δ₁ Δ₂ w = 0` on `ℤ²` iff `w(a, b) = A(b) + B(a)`. -/
private theorem diff2D_eq_zero_iff (w : ℤ × ℤ → K) :
    (∀ a b : ℤ, w (a + 1, b + 1) - w (a + 1, b) - w (a, b + 1) + w (a, b) = 0) ↔
      ∃ A B : ℤ → K, ∀ a b : ℤ, w (a, b) = A b + B a := by
  constructor
  · intro hw
    let A : ℤ → K := fun b ↦ w (0, b)
    let B : ℤ → K := fun a ↦ w (a, 0) - w (0, 0)
    let d : ℤ × ℤ → K := fun p ↦ w p - (A p.2 + B p.1)
    have hd_diff : ∀ a b : ℤ, d (a + 1, b + 1) - d (a + 1, b) = d (a, b + 1) - d (a, b) := by
      intro a b
      have h := hw a b
      simp only [d, A, B]
      linear_combination h
    have hd_step_b : ∀ a b : ℤ, d (a, b + 1) = d (a, b) := by
      intro a b
      have hconst := int_const_of_step (f := fun a' ↦ d (a', b + 1) - d (a', b))
        (fun a' ↦ hd_diff a' b) a
      have h0 : d (0, b + 1) - d (0, b) = 0 := by simp only [d, A, B]; ring
      rw [h0] at hconst
      exact sub_eq_zero.mp hconst
    refine ⟨A, B, fun a b ↦ ?_⟩
    have hconst := int_const_of_step (f := fun b' ↦ d (a, b')) (hd_step_b a) b
    have h0 : d (a, 0) = 0 := by simp only [d, A, B]; ring
    rw [h0] at hconst
    exact sub_eq_zero.mp hconst
  · rintro ⟨A, B, hw⟩ a b
    simp only [hw]
    ring

/-- Polynomial evaluation depends only on variables in `R.vars`. -/
private theorem eval_eq_of_agree_vars (R : MvPolynomial (Fin 8) K) {f g : Fin 8 → K}
    (h : ∀ v ∈ R.vars, f v = g v) : eval f R = eval g R := by
  simp only [eval_eq']
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : d v = 0
  · rw [hv, pow_zero, pow_zero]
  · have hmem : v ∈ R.vars := by
      refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
      exact hv (Nat.le_zero.mp ((degreeOf_le_iff.mp h0.le) d hd))
    rw [h v hmem]

end Helpers

/-! ## Class 1: Vertex kernel `C l * X 7 + C m` (`u = 7`) -/

section VertexKernel

/-- **Vertex kernel exact characterization (`iff`)**: for `l ≠ 0`, `u` solves `C l * X 7 + C m`
on `ℤ³` iff `u` is identically `-m / l`. -/
theorem isLatticeSol3D_vertexKernel_iff {l : K} (hl : l ≠ 0) (m : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (C l * X 7 + C m) u ↔ ∀ i j k : ℤ, u (i, j, k) = -m / l := by
  constructor
  · intro h i j k
    have hi := h (i - 1) (j - 1) (k - 1)
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_7, sub_add_cancel] at hi
    rw [eq_div_iff hl]
    linear_combination hi
  · intro h i j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_7, h]
    field_simp
    ring

/-- Content-product lift: `u ≡ -m / l` always solves `A * (C l * X 7 + C m)`. -/
theorem isLatticeSol3D_mul_vertexKernel_const (A : MvPolynomial (Fin 8) K)
    {l : K} (hl : l ≠ 0) (m : K) :
    IsLatticeSol3D (A * (C l * X 7 + C m)) (fun _ ↦ -m / l) :=
  isLatticeSol3D_mul_right ((isLatticeSol3D_vertexKernel_iff hl m _).mpr fun _ _ _ ↦ rfl)

/-- Content-product lift: every solution of the content `A` solves `A * (C l * X 7 + C m)`. -/
theorem isLatticeSol3D_mul_vertexKernel_of_content {A : MvPolynomial (Fin 8) K}
    (l m : K) {u : ℤ × ℤ × ℤ → K} (hA : IsLatticeSol3D A u) :
    IsLatticeSol3D (A * (C l * X 7 + C m)) u :=
  isLatticeSol3D_mul_left hA

end VertexKernel

/-! ## Class 2: Top-edge kernels (`u ∈ {4, 5, 6}`) — 1D Möbius foliations -/

section EdgeKernels

/-- **Top-edge kernel `e = 4` (`{4, 7}`, direction `k`)**: exact `iff` foliation into independent
1D Möbius recurrences along `k` on every fibre `(i, j) = const`. -/
theorem isLatticeSol3D_edgeFour_iff (a b c d : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (C a * X 4 * X 7 + C b * X 7 + C c * X 4 + C d) u ↔
      ∀ i j k : ℤ,
        a * u (i, j, k) * u (i, j, k + 1) + b * u (i, j, k + 1) + c * u (i, j, k) + d = 0 := by
  constructor
  · intro h i j k
    have hi := h (i - 1) (j - 1) k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_4, cubeVertices3D_7,
      sub_add_cancel] at hi
    exact hi
  · intro h i j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_4, cubeVertices3D_7]
    exact h (i + 1) (j + 1) k

/-- **Top-edge kernel `e = 5` (`{5, 7}`, direction `j`)**: exact `iff` foliation into independent
1D Möbius recurrences along `j` on every fibre `(i, k) = const`. -/
theorem isLatticeSol3D_edgeFive_iff (a b c d : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (C a * X 5 * X 7 + C b * X 7 + C c * X 5 + C d) u ↔
      ∀ i j k : ℤ,
        a * u (i, j, k) * u (i, j + 1, k) + b * u (i, j + 1, k) + c * u (i, j, k) + d = 0 := by
  constructor
  · intro h i j k
    have hi := h (i - 1) j (k - 1)
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_5, cubeVertices3D_7,
      sub_add_cancel] at hi
    exact hi
  · intro h i j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_5, cubeVertices3D_7]
    exact h (i + 1) j (k + 1)

/-- **Top-edge kernel `e = 6` (`{6, 7}`, direction `i`)**: exact `iff` foliation into independent
1D Möbius recurrences along `i` on every fibre `(j, k) = const`. -/
theorem isLatticeSol3D_edgeSix_iff (a b c d : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (C a * X 6 * X 7 + C b * X 7 + C c * X 6 + C d) u ↔
      ∀ i j k : ℤ,
        a * u (i, j, k) * u (i + 1, j, k) + b * u (i + 1, j, k) + c * u (i, j, k) + d = 0 := by
  constructor
  · intro h i j k
    have hi := h i (j - 1) (k - 1)
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_6, cubeVertices3D_7,
      sub_add_cancel] at hi
    exact hi
  · intro h i j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_6, cubeVertices3D_7]
    exact h i (j + 1) (k + 1)

/-- **Linear top-edge kernel `C p * X 4 + X 7` (`p ≠ 0`)**: exact `iff` geometric general
solution `u(i, j, k) = (-p)^k * f(i, j)`. -/
theorem isLatticeSol3D_edgeFour_linear_iff {p : K} (hp : p ≠ 0) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (C p * X 4 + X 7) u ↔
      ∃ f : ℤ × ℤ → K, ∀ i j k : ℤ, u (i, j, k) = (-p) ^ k * f (i, j) := by
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  have hpoly : (C p * X 4 + X 7 : MvPolynomial (Fin 8) K) =
      C 0 * X 4 * X 7 + C 1 * X 7 + C p * X 4 + C 0 := by simp; ring
  rw [hpoly, isLatticeSol3D_edgeFour_iff]
  constructor
  · intro h
    refine ⟨fun x ↦ u (x.1, x.2, 0), fun i j k ↦ ?_⟩
    exact int_geom_of_step (f := fun k' ↦ u (i, j, k')) hnp (fun k' ↦ by
      have hk := h i j k'
      linear_combination hk) k
  · rintro ⟨f, hu⟩ i j k
    simp only [hu, zpow_add_one₀ hnp]
    ring

/-- **Linear top-edge kernel `C p * X 5 + X 7` (`p ≠ 0`)**: exact `iff` geometric general
solution `u(i, j, k) = (-p)^j * f(i, k)`. -/
theorem isLatticeSol3D_edgeFive_linear_iff {p : K} (hp : p ≠ 0) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (C p * X 5 + X 7) u ↔
      ∃ f : ℤ × ℤ → K, ∀ i j k : ℤ, u (i, j, k) = (-p) ^ j * f (i, k) := by
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  have hpoly : (C p * X 5 + X 7 : MvPolynomial (Fin 8) K) =
      C 0 * X 5 * X 7 + C 1 * X 7 + C p * X 5 + C 0 := by simp; ring
  rw [hpoly, isLatticeSol3D_edgeFive_iff]
  constructor
  · intro h
    refine ⟨fun x ↦ u (x.1, 0, x.2), fun i j k ↦ ?_⟩
    exact int_geom_of_step (f := fun j' ↦ u (i, j', k)) hnp (fun j' ↦ by
      have hj := h i j' k
      linear_combination hj) j
  · rintro ⟨f, hu⟩ i j k
    simp only [hu, zpow_add_one₀ hnp]
    ring

/-- **Linear top-edge kernel `C p * X 6 + X 7` (`p ≠ 0`)**: exact `iff` geometric general
solution `u(i, j, k) = (-p)^i * f(j, k)`. -/
theorem isLatticeSol3D_edgeSix_linear_iff {p : K} (hp : p ≠ 0) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (C p * X 6 + X 7) u ↔
      ∃ f : ℤ × ℤ → K, ∀ i j k : ℤ, u (i, j, k) = (-p) ^ i * f (j, k) := by
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  have hpoly : (C p * X 6 + X 7 : MvPolynomial (Fin 8) K) =
      C 0 * X 6 * X 7 + C 1 * X 7 + C p * X 6 + C 0 := by simp; ring
  rw [hpoly, isLatticeSol3D_edgeSix_iff]
  constructor
  · intro h
    refine ⟨fun x ↦ u (0, x.1, x.2), fun i j k ↦ ?_⟩
    exact int_geom_of_step (f := fun i' ↦ u (i', j, k)) hnp (fun i' ↦ by
      have hi := h i' j k
      linear_combination hi) i
  · rintro ⟨f, hu⟩ i j k
    simp only [hu, zpow_add_one₀ hnp]
    ring

end EdgeKernels

/-! ## Class 3: Face-pairing kernels on `{1, 4, 5, 7}`, `{2, 4, 6, 7}`, `{3, 5, 6, 7}` -/

section FacePairingKernels

/-! ### Type I: diagonal vs anti-diagonal pairing -/

/-- **Type-I face-pairing foliation on `{1, 4, 5, 7}`** (`i = const` slices). -/
theorem isLatticeSol3D_faceOne_typeI_iff (l : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (X 1 * X 7 + C l * X 4 * X 5) u ↔
      ∀ i j k : ℤ,
        u (i, j, k) * u (i, j + 1, k + 1) + l * u (i, j + 1, k) * u (i, j, k + 1) = 0 := by
  constructor
  · intro h i j k
    have hi := h (i - 1) j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_1, cubeVertices3D_4,
      cubeVertices3D_5, cubeVertices3D_7, sub_add_cancel] at hi
    exact hi
  · intro h i j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_1, cubeVertices3D_4,
      cubeVertices3D_5, cubeVertices3D_7]
    exact h (i + 1) j k

/-- **Type-I face-pairing general solution (`iff`) on `{1, 4, 5, 7}`** for nonvanishing `u`
and `l ≠ 0`: `u(i, j, k) = (-l)^(j * k) * α(i, j) * β(i, k)`. -/
theorem isLatticeSol3D_faceOne_typeI_nonvanishing_iff {l : K} (hl : l ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (X 1 * X 7 + C l * X 4 * X 5) u ↔
      ∃ α β : ℤ × ℤ → K, (∀ i j, α (i, j) ≠ 0) ∧ (∀ i k, β (i, k) ≠ 0) ∧
        ∀ i j k : ℤ, u (i, j, k) = (-l) ^ (j * k) * α (i, j) * β (i, k) := by
  rw [isLatticeSol3D_faceOne_typeI_iff]
  constructor
  · intro h
    have hslice : ∀ i : ℤ, ∃ α β : ℤ → K, (∀ j, α j ≠ 0) ∧ (∀ k, β k ≠ 0) ∧
        ∀ j k : ℤ, u (i, j, k) = (-l) ^ (j * k) * α j * β k :=
      fun i ↦ (faceTypeI_2D_iff (u := fun p ↦ u (i, p.1, p.2)) hl (fun j k ↦ hu (i, j, k))).mp (h i)
    choose α β hα hβ huv using hslice
    exact ⟨fun p ↦ α p.1 p.2, fun p ↦ β p.1 p.2, fun i j ↦ hα i j, fun i k ↦ hβ i k,
      fun i j k ↦ huv i j k⟩
  · rintro ⟨α, β, hα, hβ, hu'⟩ i
    exact (faceTypeI_2D_iff (u := fun p ↦ u (i, p.1, p.2)) hl (fun j k ↦ hu (i, j, k))).mpr
      ⟨fun j ↦ α (i, j), fun k ↦ β (i, k), fun j ↦ hα i j, fun k ↦ hβ i k,
        fun j k ↦ hu' i j k⟩

/-- **Type-I face-pairing foliation on `{2, 4, 6, 7}`** (`j = const` slices). -/
theorem isLatticeSol3D_faceTwo_typeI_iff (l : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (X 2 * X 7 + C l * X 4 * X 6) u ↔
      ∀ i j k : ℤ,
        u (i, j, k) * u (i + 1, j, k + 1) + l * u (i + 1, j, k) * u (i, j, k + 1) = 0 := by
  constructor
  · intro h i j k
    have hi := h i (j - 1) k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_2, cubeVertices3D_4,
      cubeVertices3D_6, cubeVertices3D_7, sub_add_cancel] at hi
    exact hi
  · intro h i j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_2, cubeVertices3D_4,
      cubeVertices3D_6, cubeVertices3D_7]
    exact h i (j + 1) k

/-- **Type-I face-pairing general solution (`iff`) on `{2, 4, 6, 7}`** for nonvanishing `u`
and `l ≠ 0`: `u(i, j, k) = (-l)^(i * k) * α(j, i) * β(j, k)`. -/
theorem isLatticeSol3D_faceTwo_typeI_nonvanishing_iff {l : K} (hl : l ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (X 2 * X 7 + C l * X 4 * X 6) u ↔
      ∃ α β : ℤ × ℤ → K, (∀ j i, α (j, i) ≠ 0) ∧ (∀ j k, β (j, k) ≠ 0) ∧
        ∀ i j k : ℤ, u (i, j, k) = (-l) ^ (i * k) * α (j, i) * β (j, k) := by
  rw [isLatticeSol3D_faceTwo_typeI_iff]
  constructor
  · intro h
    have hslice : ∀ j : ℤ, ∃ α β : ℤ → K, (∀ i, α i ≠ 0) ∧ (∀ k, β k ≠ 0) ∧
        ∀ i k : ℤ, u (i, j, k) = (-l) ^ (i * k) * α i * β k :=
      fun j ↦ (faceTypeI_2D_iff (u := fun p ↦ u (p.1, j, p.2)) hl
        (fun i k ↦ hu (i, j, k))).mp (fun i k ↦ h i j k)
    choose α β hα hβ huv using hslice
    exact ⟨fun p ↦ α p.1 p.2, fun p ↦ β p.1 p.2, fun j i ↦ hα j i, fun j k ↦ hβ j k,
      fun i j k ↦ huv j i k⟩
  · rintro ⟨α, β, hα, hβ, hu'⟩ i j k
    exact (faceTypeI_2D_iff (u := fun p ↦ u (p.1, j, p.2)) hl
      (fun i' k' ↦ hu (i', j, k'))).mpr
      ⟨fun i' ↦ α (j, i'), fun k' ↦ β (j, k'), fun i' ↦ hα j i', fun k' ↦ hβ j k',
        fun i' k' ↦ hu' i' j k'⟩ i k

/-- **Type-I face-pairing foliation on `{3, 5, 6, 7}`** (`k = const` slices). -/
theorem isLatticeSol3D_faceThree_typeI_iff (l : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (X 3 * X 7 + C l * X 5 * X 6) u ↔
      ∀ i j k : ℤ,
        u (i, j, k) * u (i + 1, j + 1, k) + l * u (i + 1, j, k) * u (i, j + 1, k) = 0 := by
  constructor
  · intro h i j k
    have hi := h i j (k - 1)
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_3, cubeVertices3D_5,
      cubeVertices3D_6, cubeVertices3D_7, sub_add_cancel] at hi
    exact hi
  · intro h i j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_3, cubeVertices3D_5,
      cubeVertices3D_6, cubeVertices3D_7]
    exact h i j (k + 1)

/-- **Type-I face-pairing general solution (`iff`) on `{3, 5, 6, 7}`** for nonvanishing `u`
and `l ≠ 0`: `u(i, j, k) = (-l)^(i * j) * α(k, i) * β(k, j)`. -/
theorem isLatticeSol3D_faceThree_typeI_nonvanishing_iff {l : K} (hl : l ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (X 3 * X 7 + C l * X 5 * X 6) u ↔
      ∃ α β : ℤ × ℤ → K, (∀ k i, α (k, i) ≠ 0) ∧ (∀ k j, β (k, j) ≠ 0) ∧
        ∀ i j k : ℤ, u (i, j, k) = (-l) ^ (i * j) * α (k, i) * β (k, j) := by
  rw [isLatticeSol3D_faceThree_typeI_iff]
  constructor
  · intro h
    have hslice : ∀ k : ℤ, ∃ α β : ℤ → K, (∀ i, α i ≠ 0) ∧ (∀ j, β j ≠ 0) ∧
        ∀ i j : ℤ, u (i, j, k) = (-l) ^ (i * j) * α i * β j :=
      fun k ↦ (faceTypeI_2D_iff (u := fun p ↦ u (p.1, p.2, k)) hl
        (fun i j ↦ hu (i, j, k))).mp (fun i j ↦ h i j k)
    choose α β hα hβ huv using hslice
    exact ⟨fun p ↦ α p.1 p.2, fun p ↦ β p.1 p.2, fun k i ↦ hα k i, fun k j ↦ hβ k j,
      fun i j k ↦ huv k i j⟩
  · rintro ⟨α, β, hα, hβ, hu'⟩ i j k
    exact (faceTypeI_2D_iff (u := fun p ↦ u (p.1, p.2, k)) hl
      (fun i' j' ↦ hu (i', j', k))).mpr
      ⟨fun i' ↦ α (k, i'), fun j' ↦ β (k, j'), fun i' ↦ hα k i', fun j' ↦ hβ k j',
        fun i' j' ↦ hu' i' j' k⟩ i j

/-! ### Type II: opposite-edge pairing (shifted-ratio 2D wave equations) -/

/-- **Type-II face-pairing foliation on `{1, 4, 5, 7}`** (`i = const` slices). -/
theorem isLatticeSol3D_faceOne_typeII_iff (l : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (X 4 * X 7 + C l * X 1 * X 5) u ↔
      ∀ i j k : ℤ,
        u (i, j + 1, k) * u (i, j + 1, k + 1) + l * u (i, j, k) * u (i, j, k + 1) = 0 := by
  constructor
  · intro h i j k
    have hi := h (i - 1) j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_1, cubeVertices3D_4,
      cubeVertices3D_5, cubeVertices3D_7, sub_add_cancel] at hi
    exact hi
  · intro h i j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_1, cubeVertices3D_4,
      cubeVertices3D_5, cubeVertices3D_7]
    exact h (i + 1) j k

/-- **Type-II face-pairing general solution (`iff`) on `{1, 4, 5, 7}`** for nonvanishing `u`
and `l ≠ 0`. -/
theorem isLatticeSol3D_faceOne_typeII_nonvanishing_iff {l : K} (hl : l ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (X 4 * X 7 + C l * X 1 * X 5) u ↔
      ∃ α β : ℤ × ℤ → K, (∀ i j, α (i, j) ≠ 0) ∧ (∀ i k, β (i, k) ≠ 0) ∧
        ∀ i j k : ℤ,
          u (i, j, k) = (if Even k then α (i, j) else (-l) ^ j / α (i, j)) * β (i, k) := by
  rw [isLatticeSol3D_faceOne_typeII_iff]
  constructor
  · intro h
    have hslice : ∀ i : ℤ, ∃ α β : ℤ → K, (∀ j, α j ≠ 0) ∧ (∀ k, β k ≠ 0) ∧
        ∀ j k : ℤ, u (i, j, k) = (if Even k then α j else (-l) ^ j / α j) * β k :=
      fun i ↦ (faceTypeII_2D_iff (u := fun p ↦ u (i, p.1, p.2)) hl (fun j k ↦ hu (i, j, k))).mp (h i)
    choose α β hα hβ huv using hslice
    exact ⟨fun p ↦ α p.1 p.2, fun p ↦ β p.1 p.2, fun i j ↦ hα i j, fun i k ↦ hβ i k,
      fun i j k ↦ huv i j k⟩
  · rintro ⟨α, β, hα, hβ, hu'⟩ i
    exact (faceTypeII_2D_iff (u := fun p ↦ u (i, p.1, p.2)) hl (fun j k ↦ hu (i, j, k))).mpr
      ⟨fun j ↦ α (i, j), fun k ↦ β (i, k), fun j ↦ hα i j, fun k ↦ hβ i k,
        fun j k ↦ hu' i j k⟩

/-- **Type-II face-pairing foliation on `{2, 4, 6, 7}`** (`j = const` slices). -/
theorem isLatticeSol3D_faceTwo_typeII_iff (l : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (X 4 * X 7 + C l * X 2 * X 6) u ↔
      ∀ i j k : ℤ,
        u (i + 1, j, k) * u (i + 1, j, k + 1) + l * u (i, j, k) * u (i, j, k + 1) = 0 := by
  constructor
  · intro h i j k
    have hi := h i (j - 1) k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_2, cubeVertices3D_4,
      cubeVertices3D_6, cubeVertices3D_7, sub_add_cancel] at hi
    exact hi
  · intro h i j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_2, cubeVertices3D_4,
      cubeVertices3D_6, cubeVertices3D_7]
    exact h i (j + 1) k

/-- **Type-II face-pairing general solution (`iff`) on `{2, 4, 6, 7}`** for nonvanishing `u`
and `l ≠ 0`. -/
theorem isLatticeSol3D_faceTwo_typeII_nonvanishing_iff {l : K} (hl : l ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (X 4 * X 7 + C l * X 2 * X 6) u ↔
      ∃ α β : ℤ × ℤ → K, (∀ j i, α (j, i) ≠ 0) ∧ (∀ j k, β (j, k) ≠ 0) ∧
        ∀ i j k : ℤ,
          u (i, j, k) = (if Even k then α (j, i) else (-l) ^ i / α (j, i)) * β (j, k) := by
  rw [isLatticeSol3D_faceTwo_typeII_iff]
  constructor
  · intro h
    have hslice : ∀ j : ℤ, ∃ α β : ℤ → K, (∀ i, α i ≠ 0) ∧ (∀ k, β k ≠ 0) ∧
        ∀ i k : ℤ, u (i, j, k) = (if Even k then α i else (-l) ^ i / α i) * β k :=
      fun j ↦ (faceTypeII_2D_iff (u := fun p ↦ u (p.1, j, p.2)) hl
        (fun i k ↦ hu (i, j, k))).mp (fun i k ↦ h i j k)
    choose α β hα hβ huv using hslice
    exact ⟨fun p ↦ α p.1 p.2, fun p ↦ β p.1 p.2, fun j i ↦ hα j i, fun j k ↦ hβ j k,
      fun i j k ↦ huv j i k⟩
  · rintro ⟨α, β, hα, hβ, hu'⟩ i j k
    exact (faceTypeII_2D_iff (u := fun p ↦ u (p.1, j, p.2)) hl
      (fun i' k' ↦ hu (i', j, k'))).mpr
      ⟨fun i' ↦ α (j, i'), fun k' ↦ β (j, k'), fun i' ↦ hα j i', fun k' ↦ hβ j k',
        fun i' k' ↦ hu' i' j k'⟩ i k

/-- **Type-II face-pairing foliation on `{3, 5, 6, 7}`** (`k = const` slices). -/
theorem isLatticeSol3D_faceThree_typeII_iff (l : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (X 5 * X 7 + C l * X 3 * X 6) u ↔
      ∀ i j k : ℤ,
        u (i + 1, j, k) * u (i + 1, j + 1, k) + l * u (i, j, k) * u (i, j + 1, k) = 0 := by
  constructor
  · intro h i j k
    have hi := h i j (k - 1)
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_3, cubeVertices3D_5,
      cubeVertices3D_6, cubeVertices3D_7, sub_add_cancel] at hi
    exact hi
  · intro h i j k
    simp only [map_add, map_mul, eval_C, eval_X, cubeVertices3D_3, cubeVertices3D_5,
      cubeVertices3D_6, cubeVertices3D_7]
    exact h i j (k + 1)

/-- **Type-II face-pairing general solution (`iff`) on `{3, 5, 6, 7}`** for nonvanishing `u`
and `l ≠ 0`. -/
theorem isLatticeSol3D_faceThree_typeII_nonvanishing_iff {l : K} (hl : l ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (X 5 * X 7 + C l * X 3 * X 6) u ↔
      ∃ α β : ℤ × ℤ → K, (∀ k i, α (k, i) ≠ 0) ∧ (∀ k j, β (k, j) ≠ 0) ∧
        ∀ i j k : ℤ,
          u (i, j, k) = (if Even j then α (k, i) else (-l) ^ i / α (k, i)) * β (k, j) := by
  rw [isLatticeSol3D_faceThree_typeII_iff]
  constructor
  · intro h
    have hslice : ∀ k : ℤ, ∃ α β : ℤ → K, (∀ i, α i ≠ 0) ∧ (∀ j, β j ≠ 0) ∧
        ∀ i j : ℤ, u (i, j, k) = (if Even j then α i else (-l) ^ i / α i) * β j :=
      fun k ↦ (faceTypeII_2D_iff (u := fun p ↦ u (p.1, p.2, k)) hl
        (fun i j ↦ hu (i, j, k))).mp (fun i j ↦ h i j k)
    choose α β hα hβ huv using hslice
    exact ⟨fun p ↦ α p.1 p.2, fun p ↦ β p.1 p.2, fun k i ↦ hα k i, fun k j ↦ hβ k j,
      fun i j k ↦ huv k i j⟩
  · rintro ⟨α, β, hα, hβ, hu'⟩ i j k
    exact (faceTypeII_2D_iff (u := fun p ↦ u (p.1, p.2, k)) hl
      (fun i' j' ↦ hu (i', j', k))).mpr
      ⟨fun i' ↦ α (k, i'), fun j' ↦ β (k, j'), fun i' ↦ hα k i', fun j' ↦ hβ k j',
        fun i' j' ↦ hu' i' j' k⟩ i j

end FacePairingKernels

/-! ## Class 4: Cubic-face kernel on `{1, 4, 5, 7}` — exact reciprocal linearization -/

section CubicFaceKernel

/-- The cubic-face kernel on `{1, 4, 5, 7}`:
`r₀ X₄ X₅ X₇ + r₁ X₁ X₅ X₇ + r₂ X₁ X₄ X₇ + r₃ X₁ X₄ X₅`. -/
def cubicFaceOne (r₀ r₁ r₂ r₃ : K) : MvPolynomial (Fin 8) K :=
  C r₀ * X 4 * X 5 * X 7 + C r₁ * X 1 * X 5 * X 7 +
    C r₂ * X 1 * X 4 * X 7 + C r₃ * X 1 * X 4 * X 5

/-- **Cubic-face foliation (`iff`)** into independent 2D equations on each `i = const` slice. -/
theorem isLatticeSol3D_cubicFaceOne_iff (r₀ r₁ r₂ r₃ : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (cubicFaceOne r₀ r₁ r₂ r₃) u ↔
      ∀ i j k : ℤ,
        r₀ * u (i, j + 1, k) * u (i, j, k + 1) * u (i, j + 1, k + 1) +
        r₁ * u (i, j, k) * u (i, j, k + 1) * u (i, j + 1, k + 1) +
        r₂ * u (i, j, k) * u (i, j + 1, k) * u (i, j + 1, k + 1) +
        r₃ * u (i, j, k) * u (i, j + 1, k) * u (i, j, k + 1) = 0 := by
  constructor
  · intro h i j k
    have hi := h (i - 1) j k
    simp only [cubicFaceOne, map_add, map_mul, eval_C, eval_X, cubeVertices3D_1,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_7, sub_add_cancel] at hi
    exact hi
  · intro h i j k
    simp only [cubicFaceOne, map_add, map_mul, eval_C, eval_X, cubeVertices3D_1,
      cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_7]
    exact h (i + 1) j k

/-- **Exact reciprocal linearization (`iff`)**: for nonvanishing `u`, setting `v = 1 / u` transforms
the cubic-face kernel identically into the 2D linear equation
`r₀ v(i,j,k) + r₁ v(i,j+1,k) + r₂ v(i,j,k+1) + r₃ v(i,j+1,k+1) = 0`. -/
theorem isLatticeSol3D_cubicFaceOne_iff_reciprocal (r₀ r₁ r₂ r₃ : K) {u : ℤ × ℤ × ℤ → K}
    (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (cubicFaceOne r₀ r₁ r₂ r₃) u ↔
      ∀ i j k : ℤ,
        r₀ * (u (i, j, k))⁻¹ + r₁ * (u (i, j + 1, k))⁻¹ +
        r₂ * (u (i, j, k + 1))⁻¹ + r₃ * (u (i, j + 1, k + 1))⁻¹ = 0 := by
  rw [isLatticeSol3D_cubicFaceOne_iff]
  constructor <;> intro h i j k
  · have h1 := hu (i, j, k)
    have h2 := hu (i, j + 1, k)
    have h3 := hu (i, j, k + 1)
    have h4 := hu (i, j + 1, k + 1)
    have hi := h i j k
    field_simp
    linear_combination hi
  · have h1 := hu (i, j, k)
    have h2 := hu (i, j + 1, k)
    have h3 := hu (i, j, k + 1)
    have h4 := hu (i, j + 1, k + 1)
    have hi := h i j k
    have hprod : u (i, j, k) * u (i, j + 1, k) * u (i, j, k + 1) * u (i, j + 1, k + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
    have hmul : (u (i, j, k) * u (i, j + 1, k) * u (i, j, k + 1) * u (i, j + 1, k + 1)) *
        (r₀ * (u (i, j, k))⁻¹ + r₁ * (u (i, j + 1, k))⁻¹ +
         r₂ * (u (i, j, k + 1))⁻¹ + r₃ * (u (i, j + 1, k + 1))⁻¹) = 0 := by
      rw [hi, mul_zero]
    field_simp at hmul
    linear_combination hmul

/-- **Complete general nonvanishing solution (`iff`) of the rank-1 cubic-face kernel**:
when `r₀ * r₃ = r₁ * r₂` and `r₀, r₁, r₂ ≠ 0`, a nonvanishing field `u` solves `cubicFaceOne`
iff `u(i, j, k) = 1 / ((-r₁ / r₀)^(-j) * α(i, k) + (-r₂ / r₀)^(-k) * β(i, j))` with nonvanishing
denominator. -/
theorem isLatticeSol3D_cubicFaceOne_nonvanishing_iff {r₀ r₁ r₂ r₃ : K}
    (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hrank : r₀ * r₃ = r₁ * r₂)
    {u : ℤ × ℤ × ℤ → K} (hu : ∀ p, u p ≠ 0) :
    IsLatticeSol3D (cubicFaceOne r₀ r₁ r₂ r₃) u ↔
      ∃ α β : ℤ × ℤ → K,
        (∀ i j k : ℤ, (-r₁ / r₀) ^ (-j) * α (i, k) + (-r₂ / r₀) ^ (-k) * β (i, j) ≠ 0) ∧
        ∀ i j k : ℤ,
          u (i, j, k) = 1 / ((-r₁ / r₀) ^ (-j) * α (i, k) + (-r₂ / r₀) ^ (-k) * β (i, j)) := by
  have hp1 : -r₁ / r₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hr₁) hr₀
  have hp2 : -r₂ / r₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hr₂) hr₀
  have hr3 : r₃ = r₁ * r₂ / r₀ := by
    rw [eq_div_iff hr₀]
    linear_combination hrank
  rw [isLatticeSol3D_cubicFaceOne_iff_reciprocal]
  · have hlin_iff :
        (∀ i j k : ℤ,
          r₀ * (u (i, j, k))⁻¹ + r₁ * (u (i, j + 1, k))⁻¹ +
          r₂ * (u (i, j, k + 1))⁻¹ + r₃ * (u (i, j + 1, k + 1))⁻¹ = 0) ↔
        (∀ i j k : ℤ,
          (-r₁ / r₀) ^ (j + 1) * (-r₂ / r₀) ^ (k + 1) * (u (i, j + 1, k + 1))⁻¹ -
          (-r₁ / r₀) ^ (j + 1) * (-r₂ / r₀) ^ k * (u (i, j + 1, k))⁻¹ -
          (-r₁ / r₀) ^ j * (-r₂ / r₀) ^ (k + 1) * (u (i, j, k + 1))⁻¹ +
          (-r₁ / r₀) ^ j * (-r₂ / r₀) ^ k * (u (i, j, k))⁻¹ = 0) := by
      have hid : ∀ i j k : ℤ,
          (-r₁ / r₀) ^ (j + 1) * (-r₂ / r₀) ^ (k + 1) * (u (i, j + 1, k + 1))⁻¹ -
          (-r₁ / r₀) ^ (j + 1) * (-r₂ / r₀) ^ k * (u (i, j + 1, k))⁻¹ -
          (-r₁ / r₀) ^ j * (-r₂ / r₀) ^ (k + 1) * (u (i, j, k + 1))⁻¹ +
          (-r₁ / r₀) ^ j * (-r₂ / r₀) ^ k * (u (i, j, k))⁻¹ =
          ((-r₁ / r₀) ^ j * (-r₂ / r₀) ^ k / r₀) *
            (r₀ * (u (i, j, k))⁻¹ + r₁ * (u (i, j + 1, k))⁻¹ +
             r₂ * (u (i, j, k + 1))⁻¹ + r₃ * (u (i, j + 1, k + 1))⁻¹) := by
        intro i j k
        rw [zpow_add_one₀ hp1, zpow_add_one₀ hp2, hr3]
        field_simp
        ring
      constructor <;> intro h i j k
      · rw [hid, h i j k, mul_zero]
      · have hi := h i j k
        rw [hid] at hi
        have hfac : (-r₁ / r₀) ^ j * (-r₂ / r₀) ^ k / r₀ ≠ 0 :=
          div_ne_zero (mul_ne_zero (zpow_ne_zero _ hp1) (zpow_ne_zero _ hp2)) hr₀
        exact (mul_eq_zero.mp hi).resolve_left hfac
    rw [hlin_iff]
    constructor
    · intro h
      have hslice : ∀ i : ℤ, ∃ A B : ℤ → K, ∀ j k : ℤ,
          (-r₁ / r₀) ^ j * (-r₂ / r₀) ^ k * (u (i, j, k))⁻¹ = A k + B j :=
        fun i ↦ (diff2D_eq_zero_iff (fun p ↦
          (-r₁ / r₀) ^ p.1 * (-r₂ / r₀) ^ p.2 * (u (i, p.1, p.2))⁻¹)).mp (h i)
      choose A B hAB using hslice
      let α : ℤ × ℤ → K := fun p ↦ (-r₂ / r₀) ^ (-p.2) * A p.1 p.2
      let β : ℤ × ℤ → K := fun p ↦ (-r₁ / r₀) ^ (-p.2) * B p.1 p.2
      have hinv : ∀ i j k : ℤ,
          (u (i, j, k))⁻¹ = (-r₁ / r₀) ^ (-j) * α (i, k) + (-r₂ / r₀) ^ (-k) * β (i, j) := by
        intro i j k
        have h1 : (-r₁ / r₀) ^ (-j) * (-r₁ / r₀) ^ j = 1 := by
          rw [← zpow_add₀ hp1, neg_add_cancel, zpow_zero]
        have h2 : (-r₂ / r₀) ^ (-k) * (-r₂ / r₀) ^ k = 1 := by
          rw [← zpow_add₀ hp2, neg_add_cancel, zpow_zero]
        calc
          (u (i, j, k))⁻¹
            = ((-r₁ / r₀) ^ (-j) * (-r₁ / r₀) ^ j) * ((-r₂ / r₀) ^ (-k) * (-r₂ / r₀) ^ k) *
                (u (i, j, k))⁻¹ := by rw [h1, h2]; ring
          _ = (-r₁ / r₀) ^ (-j) * (-r₂ / r₀) ^ (-k) *
                ((-r₁ / r₀) ^ j * (-r₂ / r₀) ^ k * (u (i, j, k))⁻¹) := by ring
          _ = (-r₁ / r₀) ^ (-j) * (-r₂ / r₀) ^ (-k) * (A i k + B i j) := by rw [hAB]
          _ = (-r₁ / r₀) ^ (-j) * α (i, k) + (-r₂ / r₀) ^ (-k) * β (i, j) := by
                simp only [α, β]; ring
      refine ⟨α, β, fun i j k ↦ ?_, fun i j k ↦ ?_⟩
      · rw [← hinv i j k]
        exact inv_ne_zero (hu (i, j, k))
      · rw [← hinv i j k, one_div, inv_inv]
    · rintro ⟨α, β, hden, hu'⟩ i j k
      have hinv : ∀ j' k' : ℤ,
          (u (i, j', k'))⁻¹ =
            (-r₁ / r₀) ^ (-j') * α (i, k') + (-r₂ / r₀) ^ (-k') * β (i, j') := by
        intro j' k'
        rw [hu' i j' k', one_div, inv_inv]
      have hAB : ∀ j' k' : ℤ,
          (-r₁ / r₀) ^ j' * (-r₂ / r₀) ^ k' * (u (i, j', k'))⁻¹ =
            (-r₂ / r₀) ^ k' * α (i, k') + (-r₁ / r₀) ^ j' * β (i, j') := by
        intro j' k'
        rw [hinv j' k']
        have h1 : (-r₁ / r₀) ^ j' * (-r₁ / r₀) ^ (-j') = 1 := by
          rw [← zpow_add₀ hp1, add_neg_cancel, zpow_zero]
        have h2 : (-r₂ / r₀) ^ k' * (-r₂ / r₀) ^ (-k') = 1 := by
          rw [← zpow_add₀ hp2, add_neg_cancel, zpow_zero]
        calc
          (-r₁ / r₀) ^ j' * (-r₂ / r₀) ^ k' *
              ((-r₁ / r₀) ^ (-j') * α (i, k') + (-r₂ / r₀) ^ (-k') * β (i, j'))
            = ((-r₁ / r₀) ^ j' * (-r₁ / r₀) ^ (-j')) * ((-r₂ / r₀) ^ k' * α (i, k')) +
              ((-r₂ / r₀) ^ k' * (-r₂ / r₀) ^ (-k')) * ((-r₁ / r₀) ^ j' * β (i, j')) := by ring
          _ = (-r₂ / r₀) ^ k' * α (i, k') + (-r₁ / r₀) ^ j' * β (i, j') := by
                rw [h1, h2]; ring
      exact (diff2D_eq_zero_iff (fun p ↦
        (-r₁ / r₀) ^ p.1 * (-r₂ / r₀) ^ p.2 * (u (i, p.1, p.2))⁻¹)).mpr
        ⟨fun k' ↦ (-r₂ / r₀) ^ k' * α (i, k'), fun j' ↦ (-r₁ / r₀) ^ j' * β (i, j'),
          fun j' k' ↦ hAB j' k'⟩ j k
  · exact hu

end CubicFaceKernel

/-! ## General face foliations and Master Guarded-Sector Foliation Corollary -/

section MasterGuardedSector

/-- **General square-1 foliation (`{1, 4, 5, 7}`)**: any polynomial `R` with `R.vars ⊆ {1, 4, 5, 7}`
foliates `ℤ³` into independent 2D face equations `sqQuadOne R = 0` on each `i = const` slice. -/
theorem isLatticeSol3D_sqOne_iff {R : MvPolynomial (Fin 8) K}
    (hRv : R.vars ⊆ principalSupport 1) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D R u ↔
      ∀ i j k : ℤ,
        eval ![u (i, j, k), u (i, j + 1, k), u (i, j, k + 1), u (i, j + 1, k + 1)]
          (sqQuadOne R) = 0 := by
  have heq : ∀ i j k : ℤ,
      eval (cubeVertices3D u i j k) R =
        eval ![u (i + 1, j, k), u (i + 1, j + 1, k), u (i + 1, j, k + 1),
          u (i + 1, j + 1, k + 1)] (sqQuadOne R) := by
    intro i j k
    rw [eval_sqQuadOne]
    refine eval_eq_of_agree_vars R fun v hv ↦ ?_
    have hmem : v ∈ ({1, 4, 5, 7} : Finset (Fin 8)) := by
      have := hRv hv
      simpa [principalSupport] using this
    fin_cases v <;> simp at hmem <;> rfl
  constructor
  · intro h i j k
    have hi := h (i - 1) j k
    rw [heq] at hi
    simpa [sub_add_cancel] using hi
  · intro h i j k
    rw [heq]
    exact h (i + 1) j k

/-- **General square-2 foliation (`{2, 4, 6, 7}`)**: any polynomial `R` with `R.vars ⊆ {2, 4, 6, 7}`
foliates `ℤ³` into independent 2D face equations `midQ R = 0` on each `j = const` slice. -/
theorem isLatticeSol3D_sqTwo_iff {R : MvPolynomial (Fin 8) K}
    (hRv : R.vars ⊆ principalSupport 2) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D R u ↔
      ∀ i j k : ℤ,
        midQ R (u (i, j, k)) (u (i + 1, j, k)) (u (i, j, k + 1)) (u (i + 1, j, k + 1)) = 0 := by
  have heq : ∀ i j k : ℤ,
      eval (cubeVertices3D u i j k) R =
        midQ R (u (i, j + 1, k)) (u (i + 1, j + 1, k)) (u (i, j + 1, k + 1))
          (u (i + 1, j + 1, k + 1)) := by
    intro i j k
    rw [midQ_eq]
    refine eval_eq_of_agree_vars R fun v hv ↦ ?_
    have hmem : v ∈ ({2, 4, 6, 7} : Finset (Fin 8)) := by
      have := hRv hv
      simpa [principalSupport] using this
    fin_cases v <;> simp at hmem <;> rfl
  constructor
  · intro h i j k
    have hi := h i (j - 1) k
    rw [heq] at hi
    simpa [sub_add_cancel] using hi
  · intro h i j k
    rw [heq]
    exact h i (j + 1) k

/-- **General square-3 foliation (`{3, 5, 6, 7}`)**: any polynomial `R` with `R.vars ⊆ {3, 5, 6, 7}`
foliates `ℤ³` into independent 2D face equations `sqQuadThree R = 0` on each `k = const` slice. -/
theorem isLatticeSol3D_sqThree_iff {R : MvPolynomial (Fin 8) K}
    (hRv : R.vars ⊆ principalSupport 3) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D R u ↔
      ∀ i j k : ℤ,
        eval ![u (i, j, k), u (i + 1, j, k), u (i, j + 1, k), u (i + 1, j + 1, k)]
          (sqQuadThree R) = 0 := by
  have heq : ∀ i j k : ℤ,
      eval (cubeVertices3D u i j k) R =
        eval ![u (i, j, k + 1), u (i + 1, j, k + 1), u (i, j + 1, k + 1),
          u (i + 1, j + 1, k + 1)] (sqQuadThree R) := by
    intro i j k
    rw [eval_sqQuadThree]
    refine eval_eq_of_agree_vars R fun v hv ↦ ?_
    have hmem : v ∈ ({3, 5, 6, 7} : Finset (Fin 8)) := by
      have := hRv hv
      simpa [principalSupport] using this
    fin_cases v <;> simp at hmem <;> rfl
  constructor
  · intro h i j k
    have hi := h i j (k - 1)
    rw [heq] at hi
    simpa [sub_add_cancel] using hi
  · intro h i j k
    rw [heq]
    exact h i j (k + 1)

/-- **Master Guarded-Sector Kernel Lift**: every guarded source `P` at stratum `u` splits as
`P = A * R` with `R.vars = principalSupport u`, and every lattice solution of either `A` or `R`
is a global 3D lattice solution of `P`. -/
theorem guardedAt_kernel_lifts {u : Fin 8} {P : MvPolynomial (Fin 8) K}
    (h : O2GuardQuotient.GuardedAt u P) :
    ∃ A R : MvPolynomial (Fin 8) K,
      u ≠ 0 ∧ P = A * R ∧ R.vars = principalSupport u ∧
      (∀ v : ℤ × ℤ × ℤ → K, IsLatticeSol3D R v → IsLatticeSol3D P v) ∧
      (∀ v : ℤ × ℤ × ℤ → K, IsLatticeSol3D A v → IsLatticeSol3D P v) := by
  obtain ⟨A, R, hu, rfl, -, -, -, -, hRv, -, -⟩ := h
  exact ⟨A, R, hu, rfl, hRv, fun _ hv ↦ isLatticeSol3D_mul_right hv,
    fun _ hv ↦ isLatticeSol3D_mul_left hv⟩

/-- **Dimensional-reduction foliation predicate** for a 3D cube polynomial `P`: `P` inherits an
exact 0D (constant vertex), 1D (axial Möbius edge), or 2D (principal-face slice) family of
3D lattice solutions from its guarded kernel. -/
def HasGuardedFoliation (P : MvPolynomial (Fin 8) K) : Prop :=
  -- 0D vertex reduction (`u = 7`)
  (∃ l m : K, l ≠ 0 ∧ ∀ u : ℤ × ℤ × ℤ → K,
      (∀ i j k : ℤ, u (i, j, k) = -m / l) → IsLatticeSol3D P u) ∨
  -- 1D Möbius edge foliation along `k` (`u = 4`)
  (∃ a b c d : K, a * d - b * c ≠ 0 ∧ ∀ u : ℤ × ℤ × ℤ → K,
      (∀ i j k : ℤ, a * u (i, j, k) * u (i, j, k + 1) + b * u (i, j, k + 1) +
        c * u (i, j, k) + d = 0) → IsLatticeSol3D P u) ∨
  -- 1D Möbius edge foliation along `j` (`u = 5`)
  (∃ a b c d : K, a * d - b * c ≠ 0 ∧ ∀ u : ℤ × ℤ × ℤ → K,
      (∀ i j k : ℤ, a * u (i, j, k) * u (i, j + 1, k) + b * u (i, j + 1, k) +
        c * u (i, j, k) + d = 0) → IsLatticeSol3D P u) ∨
  -- 1D Möbius edge foliation along `i` (`u = 6`)
  (∃ a b c d : K, a * d - b * c ≠ 0 ∧ ∀ u : ℤ × ℤ × ℤ → K,
      (∀ i j k : ℤ, a * u (i, j, k) * u (i + 1, j, k) + b * u (i + 1, j, k) +
        c * u (i, j, k) + d = 0) → IsLatticeSol3D P u) ∨
  -- 2D face foliation on `i = const` slices (`u = 1`)
  (∃ R : MvPolynomial (Fin 8) K, R.vars = principalSupport 1 ∧ SqOneNF R ∧
      ∀ u : ℤ × ℤ × ℤ → K,
        (∀ i j k : ℤ, eval ![u (i, j, k), u (i, j + 1, k), u (i, j, k + 1),
          u (i, j + 1, k + 1)] (sqQuadOne R) = 0) → IsLatticeSol3D P u) ∨
  -- 2D face foliation on `j = const` slices (`u = 2`)
  (∃ R : MvPolynomial (Fin 8) K, R.vars = principalSupport 2 ∧ MidNF R ∧
      ∀ u : ℤ × ℤ × ℤ → K,
        (∀ i j k : ℤ, midQ R (u (i, j, k)) (u (i + 1, j, k)) (u (i, j, k + 1))
          (u (i + 1, j, k + 1)) = 0) → IsLatticeSol3D P u) ∨
  -- 2D face foliation on `k = const` slices (`u = 3`)
  (∃ R : MvPolynomial (Fin 8) K, R.vars = principalSupport 3 ∧ SqThreeNF R ∧
      ∀ u : ℤ × ℤ × ℤ → K,
        (∀ i j k : ℤ, eval ![u (i, j, k), u (i + 1, j, k), u (i, j + 1, k),
          u (i + 1, j + 1, k)] (sqQuadThree R) = 0) → IsLatticeSol3D P u)

/-- **Master Guarded-Sector Foliation Corollary (`GuardedAt`)**: every guarded source
`O2GuardQuotient.GuardedAt u P` inherits the exact 0D, 1D, or 2D dimensional-reduction solutions
of its kernel stratum `u`. -/
theorem hasGuardedFoliation_of_guardedAt {u : Fin 8} {P : MvPolynomial (Fin 8) K}
    (h : O2GuardQuotient.GuardedAt u P) : HasGuardedFoliation P := by
  obtain ⟨A, R, hu, rfl, -, -, -, -, hRv, hform, -⟩ := h
  fin_cases u
  · exact absurd rfl hu
  · -- `u = 1`: 2D face foliation on `{1, 4, 5, 7}`
    right; right; right; right; left
    refine ⟨R, hRv, hform, fun v hv ↦ ?_⟩
    exact isLatticeSol3D_mul_right ((isLatticeSol3D_sqOne_iff hRv.le v).mpr hv)
  · -- `u = 2`: 2D face foliation on `{2, 4, 6, 7}`
    right; right; right; right; right; left
    refine ⟨R, hRv, hform, fun v hv ↦ ?_⟩
    exact isLatticeSol3D_mul_right ((isLatticeSol3D_sqTwo_iff hRv.le v).mpr hv)
  · -- `u = 3`: 2D face foliation on `{3, 5, 6, 7}`
    right; right; right; right; right; right
    refine ⟨R, hRv, hform, fun v hv ↦ ?_⟩
    exact isLatticeSol3D_mul_right ((isLatticeSol3D_sqThree_iff hRv.le v).mpr hv)
  · -- `u = 4`: 1D Möbius foliation along `k`
    right; left
    obtain ⟨a, b, c, d, hdet, rfl⟩ : EdgeForm 4 R := hform
    refine ⟨a, b, c, d, hdet, fun v hv ↦ ?_⟩
    exact isLatticeSol3D_mul_right ((isLatticeSol3D_edgeFour_iff a b c d v).mpr hv)
  · -- `u = 5`: 1D Möbius foliation along `j`
    right; right; left
    obtain ⟨a, b, c, d, hdet, rfl⟩ : EdgeForm 5 R := hform
    refine ⟨a, b, c, d, hdet, fun v hv ↦ ?_⟩
    exact isLatticeSol3D_mul_right ((isLatticeSol3D_edgeFive_iff a b c d v).mpr hv)
  · -- `u = 6`: 1D Möbius foliation along `i`
    right; right; right; left
    obtain ⟨a, b, c, d, hdet, rfl⟩ : EdgeForm 6 R := hform
    refine ⟨a, b, c, d, hdet, fun v hv ↦ ?_⟩
    exact isLatticeSol3D_mul_right ((isLatticeSol3D_edgeSix_iff a b c d v).mpr hv)
  · -- `u = 7`: 0D vertex constant reduction
    left
    obtain ⟨l, m, hl, rfl⟩ : VertexForm R := hform
    refine ⟨l, m, hl, fun v hv ↦ ?_⟩
    exact isLatticeSol3D_mul_right ((isLatticeSol3D_vertexKernel_iff hl m v).mpr hv)

/-- **Master Guarded-Sector Foliation Corollary (`GuardList`)**: every member of
`O2GuardQuotient.GuardList` satisfies `HasGuardedFoliation`. -/
theorem hasGuardedFoliation_of_guardList {P : MvPolynomial (Fin 8) K}
    (h : O2GuardQuotient.GuardList P) : HasGuardedFoliation P := by
  obtain ⟨u, hu⟩ := O2GuardQuotient.guardedNF_iff_exists_guardedAt.mp h.2
  exact hasGuardedFoliation_of_guardedAt hu

end MasterGuardedSector

end

end IntegrableSystems.CubeType.O2SolutionTheory
