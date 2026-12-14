module

public import IntegrableSystems.Classification.O2SolutionTheory.Basic
public import IntegrableSystems.Classification.CubeTypeU0EdgeQuad

/-!
# Solution Theory of the Edge-Quadric Family (`u0EdgeQuad a b c`)

Implements the exact Darboux linearization and potential-lift solution theory on `ℤ³` for
`u0EdgeQuad a b c = (a X₀ + b X₂ + c)(b X₇ + a X₅ + c) - (a X₁ + b X₄ + c)(a X₃ + b X₆ + c)`,
covering both the generic branch `E(1, r, 0)` (`r ≠ 0`) and the exceptional branch `E(1, -1, 1)`:

* **Exact potential factorization**: defining `edgePotential a b c u (i,j,k) = a u(i,j,k) +
  b u(i,j+1,k) + c`, the cube polynomial equals the `2 × 2` `(i, k)`-Casoratian
  `w(i,j,k) w(i+1,j,k+1) - w(i+1,j,k) w(i,j,k+1)`.
* **Exact rank-1 separation of variables (`iff`)** for nonvanishing edge potential:
  `w(i, j, k) = α(i, j) * β(j, k)` with `α, β` nonvanishing.
* **Exact 1st-order Darboux integration in `j ∈ ℤ`** (`integrateEdge`): bijective correspondence
  between lattice fields `u` and pairs `(u₀, w)` consisting of the `j = 0` initial slice `u₀(i, k)`
  and edge potential `w(i, j, k)` (when `a ≠ 0`, `b ≠ 0`).
* **Complete Darboux-linearization theorem (`iff`)** for nonvanishing-potential solutions,
  specialized to generic `u0EdgeQuad 1 r 0` and exceptional `u0EdgeQuad 1 (-1) 1`.
* **Explicit closed-form solution families** (zero-potential, exponential, polynomial, rational)
  for both `u0EdgeQuad 1 r 0` and `u0EdgeQuad 1 (-1) 1`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SolutionTheory

open Function Finset MvPolynomial
open IntegrableSystems.CubeType

noncomputable section

variable {K : Type*} [Field K]

/-! ## Edge potential and exact Casoratian factorization -/

section Potential

/-- The edge potential `w(i, j, k) = a u(i, j, k) + b u(i, j + 1, k) + c` along axis `2`. -/
def edgePotential (a b c : K) (u : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) : K :=
  a * u p + b * u (p.1, p.2.1 + 1, p.2.2) + c

/-- **Exact potential factorization identity**: evaluating `u0EdgeQuad a b c` on the elementary
cube at `(i, j, k)` equals the `(i, k)`-determinant of `edgePotential a b c u`. -/
theorem eval_u0EdgeQuad_eq_edgePotential (a b c : K) (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    eval (cubeVertices3D u i j k) (u0EdgeQuad a b c) =
      edgePotential a b c u (i, j, k) * edgePotential a b c u (i + 1, j, k + 1) -
        edgePotential a b c u (i + 1, j, k) * edgePotential a b c u (i, j, k + 1) := by
  simp only [u0EdgeQuad, edgePotential, map_sub, map_mul, map_add, eval_C, eval_X,
    cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2, cubeVertices3D_3,
    cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
  ring

/-- Characterization of `IsLatticeSol3D (u0EdgeQuad a b c)` via vanishing of the potential
Casoratian. -/
theorem isLatticeSol3D_u0EdgeQuad_iff_potential (a b c : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (u0EdgeQuad a b c) u ↔
      ∀ i j k : ℤ,
        edgePotential a b c u (i, j, k) * edgePotential a b c u (i + 1, j, k + 1) -
          edgePotential a b c u (i + 1, j, k) * edgePotential a b c u (i, j, k + 1) = 0 := by
  simp only [IsLatticeSol3D, eval_u0EdgeQuad_eq_edgePotential]

/-- **Rank-1 separation of variables (`iff`)** for a nonvanishing 3D field `w` whose `(i, k)`-2×2
minors vanish on every slice `j = const`. -/
theorem rankOne_ik_iff_of_ne_zero {w : ℤ × ℤ × ℤ → K} (hw : ∀ p, w p ≠ 0) :
    (∀ i j k : ℤ, w (i, j, k) * w (i + 1, j, k + 1) - w (i + 1, j, k) * w (i, j, k + 1) = 0) ↔
      ∃ α β : ℤ × ℤ → K, (∀ i j, α (i, j) ≠ 0) ∧ (∀ j k, β (j, k) ≠ 0) ∧
        ∀ i j k : ℤ, w (i, j, k) = α (i, j) * β (j, k) := by
  constructor
  · intro h
    let α : ℤ × ℤ → K := fun p ↦ w (p.1, p.2, 0)
    let β : ℤ × ℤ → K := fun p ↦ w (0, p.1, p.2) / w (0, p.1, 0)
    refine ⟨α, β, fun i j ↦ hw (i, j, 0), fun j k ↦ div_ne_zero (hw (0, j, k)) (hw (0, j, 0)),
      fun i j k ↦ ?_⟩
    have hstep_k : ∀ i' k' : ℤ,
        w (i' + 1, j, k' + 1) / w (i', j, k' + 1) = w (i' + 1, j, k') / w (i', j, k') := by
      intro i' k'
      have h1 := hw (i', j, k' + 1)
      have h2 := hw (i', j, k')
      have heq := h i' j k'
      field_simp
      linear_combination heq
    have hratio_k : ∀ i' : ℤ,
        w (i' + 1, j, k) / w (i', j, k) = w (i' + 1, j, 0) / w (i', j, 0) :=
      fun i' ↦ int_const_of_step (f := fun k' ↦ w (i' + 1, j, k') / w (i', j, k')) (hstep_k i') k
    have hstep_i : ∀ i' : ℤ,
        w (i' + 1, j, k) / w (i' + 1, j, 0) = w (i', j, k) / w (i', j, 0) := by
      intro i'
      have h1 := hw (i' + 1, j, 0)
      have h2 := hw (i', j, 0)
      have h3 := hw (i', j, k)
      have hr := hratio_k i'
      have hcross : w (i' + 1, j, k) * w (i', j, 0) = w (i' + 1, j, 0) * w (i', j, k) := by
        rw [div_eq_div_iff h3 h2] at hr
        exact hr
      rw [div_eq_div_iff h1 h2]
      linear_combination hcross
    have hconst_i := int_const_of_step (f := fun i' ↦ w (i', j, k) / w (i', j, 0)) hstep_i i
    have hα : w (i, j, 0) ≠ 0 := hw (i, j, 0)
    calc
      w (i, j, k) = w (i, j, 0) * (w (i, j, k) / w (i, j, 0)) := by field_simp
      _ = α (i, j) * β (j, k) := by rw [hconst_i]
  · rintro ⟨α, β, -, -, hsep⟩ i j k
    simp only [hsep]
    ring

/-- **Exact rank-1 separation (`iff`) for nonvanishing-potential solutions of `u0EdgeQuad a b c`**. -/
theorem isLatticeSol3D_u0EdgeQuad_iff_separable {a b c : K} {u : ℤ × ℤ × ℤ → K}
    (hw : ∀ p, edgePotential a b c u p ≠ 0) :
    IsLatticeSol3D (u0EdgeQuad a b c) u ↔
      ∃ α β : ℤ × ℤ → K, (∀ i j, α (i, j) ≠ 0) ∧ (∀ j k, β (j, k) ≠ 0) ∧
        ∀ i j k : ℤ, edgePotential a b c u (i, j, k) = α (i, j) * β (j, k) := by
  rw [isLatticeSol3D_u0EdgeQuad_iff_potential]
  exact rankOne_ik_iff_of_ne_zero hw

end Potential

/-! ## Exact 1st-order Darboux integration in `j ∈ ℤ` -/

section DarbouxIntegration

/-- Forward recursion along `j ≥ 0` for `a u(j) + b u(j + 1) + c = w(j)`. -/
def integrateEdgePos (a b c : K) (u₀ : K) (w : ℤ → K) : ℕ → K
  | 0 => u₀
  | n + 1 => (w (n : ℤ) - c - a * integrateEdgePos a b c u₀ w n) / b

/-- Backward recursion along `j = -(n + 1) < 0` for `a u(j) + b u(j + 1) + c = w(j)`. -/
def integrateEdgeNeg (a b c : K) (u₀ : K) (w : ℤ → K) : ℕ → K
  | 0 => (w (-1) - c - b * u₀) / a
  | n + 1 => (w (Int.negSucc (n + 1)) - c - b * integrateEdgeNeg a b c u₀ w n) / a

/-- **Exact 1st-order Darboux integration in `j ∈ ℤ`**: reconstructs the unique field `u : ℤ³ → K`
having initial slice `u(i, 0, k) = u₀(i, k)` and edge potential `edgePotential a b c u = w`. -/
def integrateEdge (a b c : K) (u₀ : ℤ × ℤ → K) (w : ℤ × ℤ × ℤ → K) : ℤ × ℤ × ℤ → K
  | (i, Int.ofNat n, k) => integrateEdgePos a b c (u₀ (i, k)) (fun j ↦ w (i, j, k)) n
  | (i, Int.negSucc n, k) => integrateEdgeNeg a b c (u₀ (i, k)) (fun j ↦ w (i, j, k)) n

/-- Initial slice condition at `j = 0`. -/
theorem integrateEdge_zero (a b c : K) (u₀ : ℤ × ℤ → K) (w : ℤ × ℤ × ℤ → K) (i k : ℤ) :
    integrateEdge a b c u₀ w (i, 0, k) = u₀ (i, k) :=
  rfl

/-- **Exact potential recovery**: for `a ≠ 0` and `b ≠ 0`, `edgePotential a b c (integrateEdge a b c u₀ w) = w`
everywhere on `ℤ³`. -/
theorem edgePotential_integrateEdge {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (u₀ : ℤ × ℤ → K) (w : ℤ × ℤ × ℤ → K) (p : ℤ × ℤ × ℤ) :
    edgePotential a b c (integrateEdge a b c u₀ w) p = w p := by
  rcases p with ⟨i, j, k⟩
  cases j with
  | ofNat n =>
    change a * integrateEdgePos a b c (u₀ (i, k)) (fun j ↦ w (i, j, k)) n +
      b * integrateEdgePos a b c (u₀ (i, k)) (fun j ↦ w (i, j, k)) (n + 1) + c = w (i, n, k)
    simp only [integrateEdgePos]
    field_simp
    ring
  | negSucc n =>
    cases n with
    | zero =>
      change a * integrateEdgeNeg a b c (u₀ (i, k)) (fun j ↦ w (i, j, k)) 0 +
        b * integrateEdgePos a b c (u₀ (i, k)) (fun j ↦ w (i, j, k)) 0 + c = w (i, -1, k)
      simp only [integrateEdgeNeg, integrateEdgePos]
      field_simp
      ring
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      simp only [edgePotential, hsucc, integrateEdge, integrateEdgeNeg]
      field_simp
      ring

/-- **Uniqueness of 1st-order Darboux integration**: any field `u` is uniquely reconstructed from
its `j = 0` initial slice and its edge potential `w = edgePotential a b c u`. -/
theorem eq_integrateEdge_of_edgePotential {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (u : ℤ × ℤ × ℤ → K) (u₀ : ℤ × ℤ → K) (w : ℤ × ℤ × ℤ → K)
    (h0 : ∀ i k : ℤ, u (i, 0, k) = u₀ (i, k))
    (hw : ∀ p : ℤ × ℤ × ℤ, edgePotential a b c u p = w p) :
    ∀ p : ℤ × ℤ × ℤ, u p = integrateEdge a b c u₀ w p := by
  rintro ⟨i, j, k⟩
  cases j with
  | ofNat n =>
    induction n with
    | zero => exact h0 i k
    | succ n ih =>
      have hstep := hw (i, Int.ofNat n, k)
      simp only [edgePotential] at hstep
      have hsucc : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := rfl
      rw [hsucc] at hstep
      change u (i, Int.ofNat (n + 1), k) =
        (w (i, Int.ofNat n, k) - c - a * integrateEdgePos a b c (u₀ (i, k)) (fun j ↦ w (i, j, k)) n) / b
      have ih' : u (i, Int.ofNat n, k) =
          integrateEdgePos a b c (u₀ (i, k)) (fun j ↦ w (i, j, k)) n := ih
      rw [← ih', eq_div_iff hb]
      linear_combination hstep
  | negSucc n =>
    induction n with
    | zero =>
      have hstep := hw (i, -1, k)
      simp only [edgePotential, neg_add_cancel] at hstep
      change u (i, -1, k) = (w (i, -1, k) - c - b * u₀ (i, k)) / a
      rw [← h0 i k, eq_div_iff ha]
      linear_combination hstep
    | succ m ih =>
      have hstep := hw (i, Int.negSucc (m + 1), k)
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      simp only [edgePotential, hsucc] at hstep
      change u (i, Int.negSucc (m + 1), k) =
        (w (i, Int.negSucc (m + 1), k) - c -
          b * integrateEdgeNeg a b c (u₀ (i, k)) (fun j ↦ w (i, j, k)) m) / a
      have ih' : u (i, Int.negSucc m, k) =
          integrateEdgeNeg a b c (u₀ (i, k)) (fun j ↦ w (i, j, k)) m := ih
      rw [← ih', eq_div_iff ha]
      linear_combination hstep

/-- **Unconditional sufficiency of separable Darboux integration**: for ANY `u₀, α, β` (no
nonvanishing hypothesis required!), integrating the separable potential `α(i, j) * β(j, k)`
produces a global 3D lattice solution of `u0EdgeQuad a b c`. -/
theorem isLatticeSol3D_u0EdgeQuad_of_separable {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (u₀ α β : ℤ × ℤ → K) :
    IsLatticeSol3D (u0EdgeQuad a b c)
      (integrateEdge a b c u₀ (fun p ↦ α (p.1, p.2.1) * β (p.2.1, p.2.2))) := by
  rw [isLatticeSol3D_u0EdgeQuad_iff_potential]
  intro i j k
  simp only [edgePotential_integrateEdge ha hb]
  ring

/-- **Complete Darboux-linearization theorem (`iff`) for `u0EdgeQuad a b c`**:
for `a ≠ 0`, `b ≠ 0`, and any lattice field `u` with nonvanishing edge potential, `u` solves
`u0EdgeQuad a b c` iff `u` is the 1st-order Darboux integral of a nonvanishing separable potential
`α(i, j) * β(j, k)` from an arbitrary `j = 0` initial slice `u₀(i, k)`. -/
theorem isLatticeSol3D_u0EdgeQuad_iff_darboux {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {u : ℤ × ℤ × ℤ → K} (hw : ∀ p, edgePotential a b c u p ≠ 0) :
    IsLatticeSol3D (u0EdgeQuad a b c) u ↔
      ∃ (u₀ α β : ℤ × ℤ → K), (∀ i j, α (i, j) ≠ 0) ∧ (∀ j k, β (j, k) ≠ 0) ∧
        ∀ p : ℤ × ℤ × ℤ,
          u p = integrateEdge a b c u₀ (fun q ↦ α (q.1, q.2.1) * β (q.2.1, q.2.2)) p := by
  constructor
  · intro hsol
    obtain ⟨α, β, hα, hβ, hsep⟩ := (isLatticeSol3D_u0EdgeQuad_iff_separable hw).mp hsol
    refine ⟨fun x ↦ u (x.1, 0, x.2), α, β, hα, hβ, ?_⟩
    exact eq_integrateEdge_of_edgePotential ha hb u (fun x ↦ u (x.1, 0, x.2))
      (fun q ↦ α (q.1, q.2.1) * β (q.2.1, q.2.2)) (fun _ _ ↦ rfl)
      (fun ⟨i, j, k⟩ ↦ hsep i j k)
  · rintro ⟨u₀, α, β, -, -, hu⟩
    have hfun : u = integrateEdge a b c u₀ (fun q ↦ α (q.1, q.2.1) * β (q.2.1, q.2.2)) :=
      funext hu
    rw [hfun]
    exact isLatticeSol3D_u0EdgeQuad_of_separable ha hb u₀ α β

/-- **Generic edge-quadric Darboux linearization (`E(1, r, 0)`, `r ≠ 0`)**. -/
theorem isLatticeSol3D_u0EdgeQuad_generic_iff {r : K} (hr : r ≠ 0) {u : ℤ × ℤ × ℤ → K}
    (hw : ∀ p, edgePotential 1 r 0 u p ≠ 0) :
    IsLatticeSol3D (u0EdgeQuad 1 r 0) u ↔
      ∃ (u₀ α β : ℤ × ℤ → K), (∀ i j, α (i, j) ≠ 0) ∧ (∀ j k, β (j, k) ≠ 0) ∧
        ∀ p : ℤ × ℤ × ℤ,
          u p = integrateEdge 1 r 0 u₀ (fun q ↦ α (q.1, q.2.1) * β (q.2.1, q.2.2)) p :=
  isLatticeSol3D_u0EdgeQuad_iff_darboux one_ne_zero hr hw

/-- **Exceptional edge-quadric Darboux linearization (`E(1, -1, 1)`)**. -/
theorem isLatticeSol3D_u0EdgeQuad_exceptional_iff {u : ℤ × ℤ × ℤ → K}
    (hw : ∀ p, edgePotential 1 (-1) 1 u p ≠ 0) :
    IsLatticeSol3D (u0EdgeQuad 1 (-1) 1) u ↔
      ∃ (u₀ α β : ℤ × ℤ → K), (∀ i j, α (i, j) ≠ 0) ∧ (∀ j k, β (j, k) ≠ 0) ∧
        ∀ p : ℤ × ℤ × ℤ,
          u p = integrateEdge 1 (-1) 1 u₀ (fun q ↦ α (q.1, q.2.1) * β (q.2.1, q.2.2)) p :=
  isLatticeSol3D_u0EdgeQuad_iff_darboux one_ne_zero (neg_ne_zero.mpr one_ne_zero) hw

end DarbouxIntegration

/-! ## Explicit closed-form solution families for `E(1, r, 0)` and `E(1, -1, 1)` -/

section ExplicitFamilies

/-- **Generic `E(1, r, 0)` zero-potential family**: `u(i, j, k) = (-r)^(-j) * φ(i, k)` has
identically vanishing edge potential, hence solves `u0EdgeQuad 1 r 0`. -/
theorem isLatticeSol3D_u0EdgeQuad_generic_zeroPot {r : K} (hr : r ≠ 0) (φ : ℤ × ℤ → K) :
    IsLatticeSol3D (u0EdgeQuad 1 r 0) (fun p ↦ (-r) ^ (-p.2.1) * φ (p.1, p.2.2)) := by
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
  have hw0 : ∀ p : ℤ × ℤ × ℤ,
      edgePotential 1 r 0 (fun q ↦ (-r) ^ (-q.2.1) * φ (q.1, q.2.2)) p = 0 := by
    rintro ⟨i, j, k⟩
    simp only [edgePotential]
    have hstep : (-r) ^ (-(j + 1)) = (-r) ^ (-j) * (-r)⁻¹ := by
      rw [show -(j + 1) = -j + (-1 : ℤ) by ring, zpow_add₀ hnr, zpow_neg_one]
    rw [hstep]
    have hcancel : 1 + r * (-r)⁻¹ = 0 := by field_simp; ring
    linear_combination (-r) ^ (-j) * φ (i, k) * hcancel
  rw [isLatticeSol3D_u0EdgeQuad_iff_potential]
  intro i j k
  simp only [hw0, mul_zero, sub_self]

/-- **Generic `E(1, r, 0)` factorized-plus-homogeneous family**:
`u(i, j, k) = f(i) * g(j) * h(k) + (-r)^(-j) * φ(i, k)` has separable edge potential
`f(i) * (g(j) + r * g(j + 1)) * h(k)` and solves `u0EdgeQuad 1 r 0` for arbitrary `f, g, h, φ`. -/
theorem isLatticeSol3D_u0EdgeQuad_generic_factorized {r : K} (hr : r ≠ 0)
    (f g h : ℤ → K) (φ : ℤ × ℤ → K) :
    IsLatticeSol3D (u0EdgeQuad 1 r 0)
      (fun p ↦ f p.1 * g p.2.1 * h p.2.2 + (-r) ^ (-p.2.1) * φ (p.1, p.2.2)) := by
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
  have hw : ∀ i j k : ℤ,
      edgePotential 1 r 0
        (fun p ↦ f p.1 * g p.2.1 * h p.2.2 + (-r) ^ (-p.2.1) * φ (p.1, p.2.2)) (i, j, k) =
        (f i * (g j + r * g (j + 1))) * h k := by
    intro i j k
    simp only [edgePotential]
    have hstep : (-r) ^ (-(j + 1)) = (-r) ^ (-j) * (-r)⁻¹ := by
      rw [show -(j + 1) = -j + (-1 : ℤ) by ring, zpow_add₀ hnr, zpow_neg_one]
    rw [hstep]
    have hcancel : 1 + r * (-r)⁻¹ = 0 := by field_simp; ring
    linear_combination (-r) ^ (-j) * φ (i, k) * hcancel
  rw [isLatticeSol3D_u0EdgeQuad_iff_potential]
  intro i j k
  simp only [hw]
  ring

/-- **Generic `E(1, r, 0)` exponential + homogeneous family**:
`u(i, j, k) = c₀ * λ^i * μ^j * ν^k + (-r)^(-j) * φ(i, k)` solves `u0EdgeQuad 1 r 0`. -/
theorem isLatticeSol3D_u0EdgeQuad_generic_exp {r : K} (hr : r ≠ 0)
    (c₀ lam mu nu : K) (φ : ℤ × ℤ → K) :
    IsLatticeSol3D (u0EdgeQuad 1 r 0)
      (fun p ↦ c₀ * lam ^ p.1 * mu ^ p.2.1 * nu ^ p.2.2 + (-r) ^ (-p.2.1) * φ (p.1, p.2.2)) := by
  have h := isLatticeSol3D_u0EdgeQuad_generic_factorized hr
    (fun i ↦ c₀ * lam ^ i) (fun j ↦ mu ^ j) (fun k ↦ nu ^ k) φ
  convert h using 1

/-- **Generic `E(1, r, 0)` rational / polynomial family**:
`u(i, j, k) = (a₁ * i + a₀) * (b₁ * j + b₀) / (c₁ * k + c₀)` (for arbitrary denominator `c₁ * k + c₀`,
with `0⁻¹ = 0` in Lean's field division) solves `u0EdgeQuad 1 r 0`. -/
theorem isLatticeSol3D_u0EdgeQuad_generic_rational (r a₁ a₀ b₁ b₀ c₁ c₀ : K) :
    IsLatticeSol3D (u0EdgeQuad 1 r 0)
      (fun p ↦ (a₁ * (p.1 : K) + a₀) * (b₁ * (p.2.1 : K) + b₀) / (c₁ * (p.2.2 : K) + c₀)) := by
  rw [isLatticeSol3D_u0EdgeQuad_iff_potential]
  intro i j k
  simp only [edgePotential]
  ring

/-- **Exceptional `E(1, -1, 1)` zero-potential affine-drift family**:
`u(i, j, k) = j + φ(i, k)` has identically vanishing edge potential (`w ≡ 0`), hence solves
`u0EdgeQuad 1 (-1) 1`. -/
theorem isLatticeSol3D_u0EdgeQuad_exceptional_zeroPot (φ : ℤ × ℤ → K) :
    IsLatticeSol3D (u0EdgeQuad 1 (-1) 1) (fun p ↦ (p.2.1 : K) + φ (p.1, p.2.2)) := by
  rw [isLatticeSol3D_u0EdgeQuad_iff_potential]
  intro i j k
  simp only [edgePotential, Int.cast_add, Int.cast_one]
  ring

/-- **Exceptional `E(1, -1, 1)` general linear-in-`j` separable-potential family**:
`u(i, j, k) = (1 - c₀ * f(i) * h(k)) * j + φ(i, k)` has separable edge potential
`w(i, j, k) = c₀ * f(i) * h(k)`, hence solves `u0EdgeQuad 1 (-1) 1`. -/
theorem isLatticeSol3D_u0EdgeQuad_exceptional_sepDrift (c₀ : K) (f h : ℤ → K)
    (φ : ℤ × ℤ → K) :
    IsLatticeSol3D (u0EdgeQuad 1 (-1) 1)
      (fun p ↦ (1 - c₀ * f p.1 * h p.2.2) * (p.2.1 : K) + φ (p.1, p.2.2)) := by
  have hw : ∀ i j k : ℤ,
      edgePotential 1 (-1) 1
        (fun p ↦ (1 - c₀ * f p.1 * h p.2.2) * (p.2.1 : K) + φ (p.1, p.2.2)) (i, j, k) =
        c₀ * f i * h k := by
    intro i j k
    simp only [edgePotential, Int.cast_add, Int.cast_one]
    ring
  rw [isLatticeSol3D_u0EdgeQuad_iff_potential]
  intro i j k
  simp only [hw]
  ring

/-- **Exceptional `E(1, -1, 1)` exponential-drift family**:
`u(i, j, k) = (1 - c₀ * λ^i * μ^k) * j + φ(i, k)` solves `u0EdgeQuad 1 (-1) 1`. -/
theorem isLatticeSol3D_u0EdgeQuad_exceptional_exp (c₀ lam mu : K) (φ : ℤ × ℤ → K) :
    IsLatticeSol3D (u0EdgeQuad 1 (-1) 1)
      (fun p ↦ (1 - c₀ * lam ^ p.1 * mu ^ p.2.2) * (p.2.1 : K) + φ (p.1, p.2.2)) :=
  isLatticeSol3D_u0EdgeQuad_exceptional_sepDrift c₀ (fun i ↦ lam ^ i) (fun k ↦ mu ^ k) φ

/-- **Exceptional `E(1, -1, 1)` polynomial-drift family**:
`u(i, j, k) = (1 - (a₁ * i + a₀) * (b₁ * k + b₀)) * j + φ(i, k)` solves `u0EdgeQuad 1 (-1) 1`. -/
theorem isLatticeSol3D_u0EdgeQuad_exceptional_poly (a₁ a₀ b₁ b₀ : K) (φ : ℤ × ℤ → K) :
    IsLatticeSol3D (u0EdgeQuad 1 (-1) 1)
      (fun p ↦ (1 - (a₁ * (p.1 : K) + a₀) * (b₁ * (p.2.2 : K) + b₀)) * (p.2.1 : K) +
        φ (p.1, p.2.2)) := by
  have h := isLatticeSol3D_u0EdgeQuad_exceptional_sepDrift 1
    (fun i ↦ a₁ * (i : K) + a₀) (fun k ↦ b₁ * (k : K) + b₀) φ
  convert h using 1
  ext p
  ring

end ExplicitFamilies

end

end IntegrableSystems.CubeType.O2SolutionTheory
