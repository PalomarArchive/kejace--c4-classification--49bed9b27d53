module

public import IntegrableSystems.Classification.O2SolutionTheory.Basic
public import IntegrableSystems.Classification.CubeTypeU0DeclAffine

/-!
# Solution Theory of the Rank-One Affine Family (`u0AffPoly 1 p q r c`)

Implements the complete discrete d'Alembert / Darboux solution theory on `ℤ³` (and 4D lifts on `ℤ⁴`)
for the rank-one affine cube equations `u0AffPoly 1 p q r c`:

* **Factorized shift-operator identity**: `eval (cubeVertices3D u i j k) (u0AffPoly 1 p q r c) =
  affOp p q r u (i, j, k) + c` where `affOp p q r = (I + p T₁)(I + q T₂)(I + r T₃)`.
* **Exact complete general solution (`iff`) on `ℤ³`** for homogeneous `u0AffPoly 1 p q r 0`
  over any field `K` with `p ≠ 0`, `q ≠ 0`, `r ≠ 0`:
  `u (i, j, k) = (-p)^(-i) * f₁ (j, k) + (-q)^(-j) * f₂ (i, k) + (-r)^(-k) * f₃ (i, j)`.
* **Non-resonant constant-solution theorem**: for `c ≠ 0`, `u0AffPoly 1 p q r c` admits a constant
  solution iff `(1 + p) * (1 + q) * (1 + r) ≠ 0`, with unique value `-c / ((1 + p) * (1 + q) * (1 + r))`.
* **Essential affine resonance theorem** (`c = 1`, `(1 + p) * (1 + q) * (1 + r) = 0`):
  no constant solution exists, explicit secular polynomial-drift particular solutions exist for all
  three resonance multiplicities (simple, double, and triple roots), and superposition yields the
  exact complete general solution (`iff`).
* **4D lattice lifts** (`IsLatticeSol4D`) for general `(p, q, r)` pair modes and isotropic
  `p = q = r` six-mode superpositions.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SolutionTheory

open Function Finset MvPolynomial
open IntegrableSystems.CubeType

noncomputable section

variable {K : Type*} [Field K]

/-! ## Shift operators, forward differences, and factorized affine operator -/

section Operators

/-- Lattice unit shift in direction `1` (`i ↦ i + 1`). -/
def shift1 (u : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) : K :=
  u (x.1 + 1, x.2.1, x.2.2)

/-- Lattice unit shift in direction `2` (`j ↦ j + 1`). -/
def shift2 (u : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) : K :=
  u (x.1, x.2.1 + 1, x.2.2)

/-- Lattice unit shift in direction `3` (`k ↦ k + 1`). -/
def shift3 (u : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) : K :=
  u (x.1, x.2.1, x.2.2 + 1)

/-- Elementary linear shift factor `(I + p T₁) u`. -/
def linShift1 (p : K) (u : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) : K :=
  u x + p * shift1 u x

/-- Elementary linear shift factor `(I + q T₂) u`. -/
def linShift2 (q : K) (u : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) : K :=
  u x + q * shift2 u x

/-- Elementary linear shift factor `(I + r T₃) u`. -/
def linShift3 (r : K) (u : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) : K :=
  u x + r * shift3 u x

/-- Factorized rank-one affine difference operator `(I + p T₁)(I + q T₂)(I + r T₃) u`. -/
def affOp (p q r : K) (u : ℤ × ℤ × ℤ → K) : ℤ × ℤ × ℤ → K :=
  linShift1 p (linShift2 q (linShift3 r u))

/-- Forward difference `Δ₁ u = T₁ u - u`. -/
def diff1 (u : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) : K :=
  shift1 u x - u x

/-- Forward difference `Δ₂ u = T₂ u - u`. -/
def diff2 (u : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) : K :=
  shift2 u x - u x

/-- Forward difference `Δ₃ u = T₃ u - u`. -/
def diff3 (u : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) : K :=
  shift3 u x - u x

/-- **Factorized shift-operator identity**: evaluating `u0AffPoly 1 p q r c` on the elementary
cube at `(i, j, k)` equals `(I + p T₁)(I + q T₂)(I + r T₃) u (i, j, k) + c`. -/
theorem eval_u0AffPoly_eq_affOp (p q r c : K) (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    eval (cubeVertices3D u i j k) (u0AffPoly 1 p q r c) = affOp p q r u (i, j, k) + c := by
  simp only [u0AffPoly, affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3,
    map_add, map_mul, eval_C, eval_X, cubeVertices3D_0, cubeVertices3D_1, cubeVertices3D_2,
    cubeVertices3D_3, cubeVertices3D_4, cubeVertices3D_5, cubeVertices3D_6, cubeVertices3D_7]
  ring

/-- `affOp p q r` is additive. -/
theorem affOp_add (p q r : K) (u v : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) :
    affOp p q r (fun y ↦ u y + v y) x = affOp p q r u x + affOp p q r v x := by
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3]
  ring

/-- `affOp p q r` preserves subtraction. -/
theorem affOp_sub (p q r : K) (u v : ℤ × ℤ × ℤ → K) (x : ℤ × ℤ × ℤ) :
    affOp p q r (fun y ↦ u y - v y) x = affOp p q r u x - affOp p q r v x := by
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3]
  ring

/-- `affOp p q r` on a constant field `u ≡ a` multiplies `a` by `(1 + p)(1 + q)(1 + r)`. -/
theorem affOp_const (p q r a : K) (x : ℤ × ℤ × ℤ) :
    affOp p q r (fun _ ↦ a) x = a * ((1 + p) * (1 + q) * (1 + r)) := by
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3]
  ring

/-- Characterization of `IsLatticeSol3D (u0AffPoly 1 p q r c)` via `affOp`. -/
theorem isLatticeSol3D_u0AffPoly_iff_affOp (p q r c : K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (u0AffPoly 1 p q r c) u ↔ ∀ i j k : ℤ, affOp p q r u (i, j, k) + c = 0 := by
  simp only [IsLatticeSol3D, eval_u0AffPoly_eq_affOp]

end Operators

/-! ## Discrete d'Alembert / Darboux general solution of the homogeneous equation -/

section Homogeneous

/-- **Uniqueness of the 3D discrete Goursat problem**: if `Δ₁ Δ₂ Δ₃ d = 0` on `ℤ³` and `d`
vanishes on the three coordinate planes `i = 0`, `j = 0`, `k = 0`, then `d ≡ 0`. -/
theorem eq_zero_of_diff123_eq_zero {d : ℤ × ℤ × ℤ → K}
    (hdiff : ∀ i j k : ℤ, diff1 (diff2 (diff3 d)) (i, j, k) = 0)
    (hi0 : ∀ j k : ℤ, d (0, j, k) = 0)
    (hj0 : ∀ i k : ℤ, d (i, 0, k) = 0)
    (hk0 : ∀ i j : ℤ, d (i, j, 0) = 0) :
    ∀ i j k : ℤ, d (i, j, k) = 0 := by
  have h23 : ∀ i j k : ℤ, diff2 (diff3 d) (i, j, k) = 0 := by
    intro i j k
    have hstep : ∀ n : ℤ, diff2 (diff3 d) (n + 1, j, k) = diff2 (diff3 d) (n, j, k) := by
      intro n
      have hn := hdiff n j k
      simp only [diff1, shift1] at hn
      exact sub_eq_zero.mp hn
    have hconst := int_const_of_step (f := fun n ↦ diff2 (diff3 d) (n, j, k)) hstep i
    rw [hconst]
    simp only [diff2, diff3, shift2, shift3, hi0, sub_self]
  have h3 : ∀ i j k : ℤ, diff3 d (i, j, k) = 0 := by
    intro i j k
    have hstep : ∀ n : ℤ, diff3 d (i, n + 1, k) = diff3 d (i, n, k) := by
      intro n
      have hn := h23 i n k
      simp only [diff2, shift2] at hn
      exact sub_eq_zero.mp hn
    have hconst := int_const_of_step (f := fun n ↦ diff3 d (i, n, k)) hstep j
    rw [hconst]
    simp only [diff3, shift3, hj0, sub_self]
  intro i j k
  have hstep : ∀ n : ℤ, d (i, j, n + 1) = d (i, j, n) := by
    intro n
    have hn := h3 i j n
    simp only [diff3, shift3] at hn
    exact sub_eq_zero.mp hn
  have hconst := int_const_of_step (f := fun n ↦ d (i, j, n)) hstep k
  rw [hconst, hk0]

/-- **Exact 3D discrete d'Alembert theorem**: `Δ₁ Δ₂ Δ₃ v = 0` on `ℤ³` iff `v` splits as a sum of
three 2-variable wave profiles `A(j, k) + B(i, k) + C(i, j)`. -/
theorem diff123_eq_zero_iff (v : ℤ × ℤ × ℤ → K) :
    (∀ i j k : ℤ, diff1 (diff2 (diff3 v)) (i, j, k) = 0) ↔
      ∃ A B C : ℤ × ℤ → K, ∀ i j k : ℤ, v (i, j, k) = A (j, k) + B (i, k) + C (i, j) := by
  constructor
  · intro hv
    let A : ℤ × ℤ → K := fun p ↦ v (0, p.1, p.2)
    let B : ℤ × ℤ → K := fun p ↦ v (p.1, 0, p.2) - v (0, 0, p.2)
    let C : ℤ × ℤ → K := fun p ↦
      v (p.1, p.2, 0) - v (0, p.2, 0) - v (p.1, 0, 0) + v (0, 0, 0)
    let d : ℤ × ℤ × ℤ → K := fun p ↦
      v p - (A (p.2.1, p.2.2) + B (p.1, p.2.2) + C (p.1, p.2.1))
    have hd : ∀ i j k : ℤ, d (i, j, k) = 0 := by
      refine eq_zero_of_diff123_eq_zero ?_ ?_ ?_ ?_
      · intro i j k
        have hvi := hv i j k
        simp only [diff1, diff2, diff3, shift1, shift2, shift3, d, A, B, C] at hvi ⊢
        linear_combination hvi
      · intro j k; simp only [d, A, B, C]; ring
      · intro i k; simp only [d, A, B, C]; ring
      · intro i j; simp only [d, A, B, C]; ring
    exact ⟨A, B, C, fun i j k ↦ sub_eq_zero.mp (hd i j k)⟩
  · rintro ⟨A, B, C, hv⟩ i j k
    simp only [diff1, diff2, diff3, shift1, shift2, shift3, hv]
    ring

/-- **Gauge equivalence between `affOp p q r` and `Δ₁ Δ₂ Δ₃`**: for `v(i,j,k) = (-p)^i (-q)^j (-r)^k u(i,j,k)`,
`Δ₁ Δ₂ Δ₃ v(i,j,k) = -((-p)^i (-q)^j (-r)^k) * affOp p q r u(i,j,k)`. -/
theorem diff123_gauge_eq {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    diff1 (diff2 (diff3 (fun x ↦ (-p) ^ x.1 * (-q) ^ x.2.1 * (-r) ^ x.2.2 * u x))) (i, j, k) =
      -((-p) ^ i * (-q) ^ j * (-r) ^ k) * affOp p q r u (i, j, k) := by
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
  simp only [diff1, diff2, diff3, affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3,
    zpow_add_one₀ hnp, zpow_add_one₀ hnq, zpow_add_one₀ hnr]
  ring

/-- **Exact complete general solution (`iff`) on `ℤ³` for homogeneous `u0AffPoly 1 p q r 0`**:
for any field `K` and nonzero parameters `p, q, r`, `u` is a global 3D lattice solution iff
`u (i, j, k) = (-p)^(-i) * f₁ (j, k) + (-q)^(-j) * f₂ (i, k) + (-r)^(-k) * f₃ (i, j)`. -/
theorem isLatticeSol3D_u0AffPoly_hom_iff {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (u0AffPoly 1 p q r 0) u ↔
      ∃ f₁ f₂ f₃ : ℤ × ℤ → K, ∀ i j k : ℤ,
        u (i, j, k) =
          (-p) ^ (-i) * f₁ (j, k) + (-q) ^ (-j) * f₂ (i, k) + (-r) ^ (-k) * f₃ (i, j) := by
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
  let v : ℤ × ℤ × ℤ → K := fun x ↦ (-p) ^ x.1 * (-q) ^ x.2.1 * (-r) ^ x.2.2 * u x
  have hsol_iff : IsLatticeSol3D (u0AffPoly 1 p q r 0) u ↔
      ∀ i j k : ℤ, diff1 (diff2 (diff3 v)) (i, j, k) = 0 := by
    rw [isLatticeSol3D_u0AffPoly_iff_affOp]
    constructor <;> intro h i j k
    · have hi := h i j k
      rw [add_zero] at hi
      rw [diff123_gauge_eq hp hq hr u i j k, hi, mul_zero]
    · have hi := h i j k
      rw [diff123_gauge_eq hp hq hr u i j k] at hi
      have hfac : -((-p) ^ i * (-q) ^ j * (-r) ^ k) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (zpow_ne_zero i hnp) (zpow_ne_zero j hnq))
          (zpow_ne_zero k hnr))
      rw [add_zero]
      exact (mul_eq_zero.mp hi).resolve_left hfac
  rw [hsol_iff, diff123_eq_zero_iff]
  constructor
  · rintro ⟨A, B, C, hv⟩
    refine ⟨fun x ↦ (-q) ^ (-x.1) * (-r) ^ (-x.2) * A x,
      fun x ↦ (-p) ^ (-x.1) * (-r) ^ (-x.2) * B x,
      fun x ↦ (-p) ^ (-x.1) * (-q) ^ (-x.2) * C x, fun i j k ↦ ?_⟩
    have hvi : (-p) ^ i * (-q) ^ j * (-r) ^ k * u (i, j, k) =
        A (j, k) + B (i, k) + C (i, j) := hv i j k
    have hp1 : (-p) ^ (-i) * (-p) ^ i = 1 := by
      rw [← zpow_add₀ hnp, neg_add_cancel, zpow_zero]
    have hq1 : (-q) ^ (-j) * (-q) ^ j = 1 := by
      rw [← zpow_add₀ hnq, neg_add_cancel, zpow_zero]
    have hr1 : (-r) ^ (-k) * (-r) ^ k = 1 := by
      rw [← zpow_add₀ hnr, neg_add_cancel, zpow_zero]
    calc
      u (i, j, k) =
          ((-p) ^ (-i) * (-p) ^ i) * ((-q) ^ (-j) * (-q) ^ j) * ((-r) ^ (-k) * (-r) ^ k) *
            u (i, j, k) := by rw [hp1, hq1, hr1]; ring
      _ = (-p) ^ (-i) * (-q) ^ (-j) * (-r) ^ (-k) *
            ((-p) ^ i * (-q) ^ j * (-r) ^ k * u (i, j, k)) := by ring
      _ = (-p) ^ (-i) * (-q) ^ (-j) * (-r) ^ (-k) * (A (j, k) + B (i, k) + C (i, j)) := by
            rw [hvi]
      _ = (-p) ^ (-i) * ((-q) ^ (-j) * (-r) ^ (-k) * A (j, k)) +
          (-q) ^ (-j) * ((-p) ^ (-i) * (-r) ^ (-k) * B (i, k)) +
          (-r) ^ (-k) * ((-p) ^ (-i) * (-q) ^ (-j) * C (i, j)) := by ring
  · rintro ⟨f₁, f₂, f₃, hu⟩
    refine ⟨fun x ↦ (-q) ^ x.1 * (-r) ^ x.2 * f₁ x,
      fun x ↦ (-p) ^ x.1 * (-r) ^ x.2 * f₂ x,
      fun x ↦ (-p) ^ x.1 * (-q) ^ x.2 * f₃ x, fun i j k ↦ ?_⟩
    have hp1 : (-p) ^ i * (-p) ^ (-i) = 1 := by
      rw [← zpow_add₀ hnp, add_neg_cancel, zpow_zero]
    have hq1 : (-q) ^ j * (-q) ^ (-j) = 1 := by
      rw [← zpow_add₀ hnq, add_neg_cancel, zpow_zero]
    have hr1 : (-r) ^ k * (-r) ^ (-k) = 1 := by
      rw [← zpow_add₀ hnr, add_neg_cancel, zpow_zero]
    simp only [v, hu]
    calc
      (-p) ^ i * (-q) ^ j * (-r) ^ k *
          ((-p) ^ (-i) * f₁ (j, k) + (-q) ^ (-j) * f₂ (i, k) + (-r) ^ (-k) * f₃ (i, j))
        = ((-p) ^ i * (-p) ^ (-i)) * ((-q) ^ j * (-r) ^ k * f₁ (j, k)) +
          ((-q) ^ j * (-q) ^ (-j)) * ((-p) ^ i * (-r) ^ k * f₂ (i, k)) +
          ((-r) ^ k * (-r) ^ (-k)) * ((-p) ^ i * (-q) ^ j * f₃ (i, j)) := by ring
      _ = (-q) ^ j * (-r) ^ k * f₁ (j, k) + (-p) ^ i * (-r) ^ k * f₂ (i, k) +
          (-p) ^ i * (-q) ^ j * f₃ (i, j) := by rw [hp1, hq1, hr1]; ring

end Homogeneous

/-! ## Constant solutions and non-resonant / resonant trichotomy -/

section ConstantSolutions

/-- A constant field `u ≡ a` solves `u0AffPoly 1 p q r c` iff `a * (1 + p)(1 + q)(1 + r) + c = 0`. -/
theorem isLatticeSol3D_u0AffPoly_const_iff (p q r c a : K) :
    IsLatticeSol3D (u0AffPoly 1 p q r c) (fun _ ↦ a) ↔
      a * ((1 + p) * (1 + q) * (1 + r)) + c = 0 := by
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  simp only [affOp_const]
  exact ⟨fun h ↦ h 0 0 0, fun h _ _ _ ↦ h⟩

/-- **Non-resonant constant-solution theorem**: when `c ≠ 0`, `u0AffPoly 1 p q r c` admits a
constant solution iff `(1 + p) * (1 + q) * (1 + r) ≠ 0`. -/
theorem exists_const_sol_u0AffPoly_iff {p q r c : K} (hc : c ≠ 0) :
    (∃ a : K, IsLatticeSol3D (u0AffPoly 1 p q r c) (fun _ ↦ a)) ↔
      (1 + p) * (1 + q) * (1 + r) ≠ 0 := by
  simp only [isLatticeSol3D_u0AffPoly_const_iff]
  constructor
  · rintro ⟨a, ha⟩ hzero
    rw [hzero, mul_zero, zero_add] at ha
    exact hc ha
  · intro hne
    refine ⟨-c / ((1 + p) * (1 + q) * (1 + r)), ?_⟩
    rw [div_mul_cancel₀ _ hne, neg_add_cancel]

/-- **Unique constant solution in the non-resonant regime**: when `(1 + p)(1 + q)(1 + r) ≠ 0`,
`u ≡ a` solves `u0AffPoly 1 p q r c` iff `a = -c / ((1 + p)(1 + q)(1 + r))`. -/
theorem isLatticeSol3D_u0AffPoly_const_unique_iff {p q r c a : K}
    (hne : (1 + p) * (1 + q) * (1 + r) ≠ 0) :
    IsLatticeSol3D (u0AffPoly 1 p q r c) (fun _ ↦ a) ↔
      a = -c / ((1 + p) * (1 + q) * (1 + r)) := by
  rw [isLatticeSol3D_u0AffPoly_const_iff]
  constructor
  · intro h
    rw [eq_div_iff hne]
    linear_combination h
  · intro h
    rw [h, div_mul_cancel₀ _ hne, neg_add_cancel]

/-- **No constant solution in the essential resonant regime**: when `(1 + p)(1 + q)(1 + r) = 0`,
`u0AffPoly 1 p q r 1` admits no constant lattice solution. -/
theorem no_const_sol_essential_affine {p q r : K} (hres : (1 + p) * (1 + q) * (1 + r) = 0)
    (a : K) : ¬ IsLatticeSol3D (u0AffPoly 1 p q r 1) (fun _ ↦ a) := by
  rw [isLatticeSol3D_u0AffPoly_const_iff, hres, mul_zero, zero_add]
  exact one_ne_zero

end ConstantSolutions

/-! ## Essential affine resonance: secular polynomial-drift particular solutions and superposition -/

section EssentialResonance

/-- **Simple-root secular drift (axis 1)**: for `p = -1, q ≠ -1, r ≠ -1`,
`u(i, j, k) = i / ((1 + q)(1 + r))` solves `u0AffPoly 1 (-1) q r 1`. -/
theorem isLatticeSol3D_secular_simple1 {q r : K} (hq : q ≠ -1) (hr : r ≠ -1) :
    IsLatticeSol3D (u0AffPoly 1 (-1) q r 1)
      (fun x ↦ (x.1 : K) / ((1 + q) * (1 + r))) := by
  have hq' : 1 + q ≠ 0 := fun h ↦ hq (eq_neg_of_add_eq_zero_right h)
  have hr' : 1 + r ≠ 0 := fun h ↦ hr (eq_neg_of_add_eq_zero_right h)
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  intro i j k
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3, Int.cast_add,
    Int.cast_one]
  field_simp
  ring

/-- **Simple-root secular drift (axis 2)**: for `q = -1, p ≠ -1, r ≠ -1`,
`u(i, j, k) = j / ((1 + p)(1 + r))` solves `u0AffPoly 1 p (-1) r 1`. -/
theorem isLatticeSol3D_secular_simple2 {p r : K} (hp : p ≠ -1) (hr : r ≠ -1) :
    IsLatticeSol3D (u0AffPoly 1 p (-1) r 1)
      (fun x ↦ (x.2.1 : K) / ((1 + p) * (1 + r))) := by
  have hp' : 1 + p ≠ 0 := fun h ↦ hp (eq_neg_of_add_eq_zero_right h)
  have hr' : 1 + r ≠ 0 := fun h ↦ hr (eq_neg_of_add_eq_zero_right h)
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  intro i j k
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3, Int.cast_add,
    Int.cast_one]
  field_simp
  ring

/-- **Simple-root secular drift (axis 3)**: for `r = -1, p ≠ -1, q ≠ -1`,
`u(i, j, k) = k / ((1 + p)(1 + q))` solves `u0AffPoly 1 p q (-1) 1`. -/
theorem isLatticeSol3D_secular_simple3 {p q : K} (hp : p ≠ -1) (hq : q ≠ -1) :
    IsLatticeSol3D (u0AffPoly 1 p q (-1) 1)
      (fun x ↦ (x.2.2 : K) / ((1 + p) * (1 + q))) := by
  have hp' : 1 + p ≠ 0 := fun h ↦ hp (eq_neg_of_add_eq_zero_right h)
  have hq' : 1 + q ≠ 0 := fun h ↦ hq (eq_neg_of_add_eq_zero_right h)
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  intro i j k
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3, Int.cast_add,
    Int.cast_one]
  field_simp
  ring

/-- **Double-root secular drift (axes 1, 2)**: for `p = q = -1, r ≠ -1`,
`u(i, j, k) = -(i * j) / (1 + r)` solves `u0AffPoly 1 (-1) (-1) r 1`. -/
theorem isLatticeSol3D_secular_double12 {r : K} (hr : r ≠ -1) :
    IsLatticeSol3D (u0AffPoly 1 (-1) (-1) r 1)
      (fun x ↦ -((x.1 : K) * (x.2.1 : K)) / (1 + r)) := by
  have hr' : 1 + r ≠ 0 := fun h ↦ hr (eq_neg_of_add_eq_zero_right h)
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  intro i j k
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3, Int.cast_add,
    Int.cast_one]
  field_simp
  ring

/-- **Double-root secular drift (axes 1, 3)**: for `p = r = -1, q ≠ -1`,
`u(i, j, k) = -(i * k) / (1 + q)` solves `u0AffPoly 1 (-1) q (-1) 1`. -/
theorem isLatticeSol3D_secular_double13 {q : K} (hq : q ≠ -1) :
    IsLatticeSol3D (u0AffPoly 1 (-1) q (-1) 1)
      (fun x ↦ -((x.1 : K) * (x.2.2 : K)) / (1 + q)) := by
  have hq' : 1 + q ≠ 0 := fun h ↦ hq (eq_neg_of_add_eq_zero_right h)
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  intro i j k
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3, Int.cast_add,
    Int.cast_one]
  field_simp
  ring

/-- **Double-root secular drift (axes 2, 3)**: for `q = r = -1, p ≠ -1`,
`u(i, j, k) = -(j * k) / (1 + p)` solves `u0AffPoly 1 p (-1) (-1) 1`. -/
theorem isLatticeSol3D_secular_double23 {p : K} (hp : p ≠ -1) :
    IsLatticeSol3D (u0AffPoly 1 p (-1) (-1) 1)
      (fun x ↦ -((x.2.1 : K) * (x.2.2 : K)) / (1 + p)) := by
  have hp' : 1 + p ≠ 0 := fun h ↦ hp (eq_neg_of_add_eq_zero_right h)
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  intro i j k
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3, Int.cast_add,
    Int.cast_one]
  field_simp
  ring

/-- **Triple-root secular drift**: for `p = q = r = -1`,
`u(i, j, k) = i * j * k` solves `u0AffPoly 1 (-1) (-1) (-1) 1`. -/
theorem isLatticeSol3D_secular_triple :
    IsLatticeSol3D (u0AffPoly (K := K) 1 (-1) (-1) (-1) 1)
      (fun x ↦ (x.1 : K) * (x.2.1 : K) * (x.2.2 : K)) := by
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  intro i j k
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3, Int.cast_add,
    Int.cast_one]
  ring

/-- **Unified existence of a secular particular solution**: for every resonant parameter triple
`(p, q, r)` with `(1 + p) * (1 + q) * (1 + r) = 0` over any field `K`, `u0AffPoly 1 p q r 1`
admits an explicit polynomial-drift particular solution. -/
theorem exists_secular_particular_sol {p q r : K} (hres : (1 + p) * (1 + q) * (1 + r) = 0) :
    ∃ u_p : ℤ × ℤ × ℤ → K, IsLatticeSol3D (u0AffPoly 1 p q r 1) u_p := by
  by_cases hp : p = -1
  · subst hp
    by_cases hq : q = -1
    · subst hq
      by_cases hr : r = -1
      · subst hr
        exact ⟨_, isLatticeSol3D_secular_triple⟩
      · exact ⟨_, isLatticeSol3D_secular_double12 hr⟩
    · by_cases hr : r = -1
      · subst hr
        exact ⟨_, isLatticeSol3D_secular_double13 hq⟩
      · exact ⟨_, isLatticeSol3D_secular_simple1 hq hr⟩
  · by_cases hq : q = -1
    · subst hq
      by_cases hr : r = -1
      · subst hr
        exact ⟨_, isLatticeSol3D_secular_double23 hp⟩
      · exact ⟨_, isLatticeSol3D_secular_simple2 hp hr⟩
    · by_cases hr : r = -1
      · subst hr
        exact ⟨_, isLatticeSol3D_secular_simple3 hp hq⟩
      · exfalso
        have hp' : 1 + p ≠ 0 := fun h ↦ hp (eq_neg_of_add_eq_zero_right h)
        have hq' : 1 + q ≠ 0 := fun h ↦ hq (eq_neg_of_add_eq_zero_right h)
        have hr' : 1 + r ≠ 0 := fun h ↦ hr (eq_neg_of_add_eq_zero_right h)
        exact mul_ne_zero (mul_ne_zero hp' hq') hr' hres

/-- **Affine superposition principle**: given any particular solution `u_p` of `u0AffPoly 1 p q r c`,
`u` solves `u0AffPoly 1 p q r c` iff `u - u_p` solves the homogeneous equation `u0AffPoly 1 p q r 0`. -/
theorem isLatticeSol3D_u0AffPoly_sub_iff {p q r c : K} {u_p : ℤ × ℤ × ℤ → K}
    (hp_sol : IsLatticeSol3D (u0AffPoly 1 p q r c) u_p) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (u0AffPoly 1 p q r c) u ↔
      IsLatticeSol3D (u0AffPoly 1 p q r 0) (fun x ↦ u x - u_p x) := by
  rw [isLatticeSol3D_u0AffPoly_iff_affOp, isLatticeSol3D_u0AffPoly_iff_affOp]
  rw [isLatticeSol3D_u0AffPoly_iff_affOp] at hp_sol
  constructor <;> intro h i j k
  · rw [affOp_sub, add_zero]
    linear_combination h i j k - hp_sol i j k
  · have hi := h i j k
    rw [affOp_sub, add_zero] at hi
    linear_combination hi + hp_sol i j k

/-- **Complete general solution (`iff`) for inhomogeneous `u0AffPoly 1 p q r c`**: given any
particular solution `u_p` and `p ≠ 0, q ≠ 0, r ≠ 0`, `u` solves `u0AffPoly 1 p q r c` iff
`u = u_p + (-p)^(-i) f₁(j,k) + (-q)^(-j) f₂(i,k) + (-r)^(-k) f₃(i,j)`. -/
theorem isLatticeSol3D_u0AffPoly_general_iff {p q r c : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {u_p : ℤ × ℤ × ℤ → K} (hp_sol : IsLatticeSol3D (u0AffPoly 1 p q r c) u_p)
    (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (u0AffPoly 1 p q r c) u ↔
      ∃ f₁ f₂ f₃ : ℤ × ℤ → K, ∀ i j k : ℤ,
        u (i, j, k) = u_p (i, j, k) +
          (-p) ^ (-i) * f₁ (j, k) + (-q) ^ (-j) * f₂ (i, k) + (-r) ^ (-k) * f₃ (i, j) := by
  rw [isLatticeSol3D_u0AffPoly_sub_iff hp_sol, isLatticeSol3D_u0AffPoly_hom_iff hp hq hr]
  constructor
  · rintro ⟨f₁, f₂, f₃, h⟩
    refine ⟨f₁, f₂, f₃, fun i j k ↦ ?_⟩
    linear_combination h i j k
  · rintro ⟨f₁, f₂, f₃, h⟩
    refine ⟨f₁, f₂, f₃, fun i j k ↦ ?_⟩
    linear_combination h i j k

/-- **Complete general solution (`iff`) for the essential resonant affine family `u0AffPoly 1 p q r 1`**:
specialized corollary of `isLatticeSol3D_u0AffPoly_general_iff`. -/
theorem isLatticeSol3D_u0AffPoly_essential_iff {p q r : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {u_p : ℤ × ℤ × ℤ → K} (hp_sol : IsLatticeSol3D (u0AffPoly 1 p q r 1) u_p)
    (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (u0AffPoly 1 p q r 1) u ↔
      ∃ f₁ f₂ f₃ : ℤ × ℤ → K, ∀ i j k : ℤ,
        u (i, j, k) = u_p (i, j, k) +
          (-p) ^ (-i) * f₁ (j, k) + (-q) ^ (-j) * f₂ (i, k) + (-r) ^ (-k) * f₃ (i, j) :=
  isLatticeSol3D_u0AffPoly_general_iff hp hq hr hp_sol u

end EssentialResonance

/-! ## 4D lattice lifts of homogeneous rank-one affine solutions -/

section FourDLifts

/-- Single geometric mode in slot 1 (`(-p)^(-i) * f (j, k)`) solves `u0AffPoly 1 p q r 0`. -/
private theorem isLatticeSol3D_mode1 {p q r : K} (hp : p ≠ 0) (f : ℤ × ℤ → K) :
    IsLatticeSol3D (u0AffPoly 1 p q r 0) (fun x ↦ (-p) ^ (-x.1) * f (x.2.1, x.2.2)) := by
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  intro i j k
  have h1 : (-p) ^ (-(i + 1)) = (-p) ^ (-i) * (-p)⁻¹ := by
    rw [show -(i + 1) = -i + (-1 : ℤ) by ring, zpow_add₀ hnp, zpow_neg_one]
  have hcancel : 1 + p * (-p)⁻¹ = 0 := by field_simp; ring
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3, h1, add_zero]
  linear_combination
    (-p) ^ (-i) * (f (j, k) + r * f (j, k + 1) + q * f (j + 1, k) + q * r * f (j + 1, k + 1)) *
      hcancel

/-- Single geometric mode in slot 2 (`(-q)^(-j) * f (i, k)`) solves `u0AffPoly 1 p q r 0`. -/
private theorem isLatticeSol3D_mode2 {p q r : K} (hq : q ≠ 0) (f : ℤ × ℤ → K) :
    IsLatticeSol3D (u0AffPoly 1 p q r 0) (fun x ↦ (-q) ^ (-x.2.1) * f (x.1, x.2.2)) := by
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  intro i j k
  have h2 : (-q) ^ (-(j + 1)) = (-q) ^ (-j) * (-q)⁻¹ := by
    rw [show -(j + 1) = -j + (-1 : ℤ) by ring, zpow_add₀ hnq, zpow_neg_one]
  have hcancel : 1 + q * (-q)⁻¹ = 0 := by field_simp; ring
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3, h2, add_zero]
  linear_combination
    (-q) ^ (-j) * (f (i, k) + r * f (i, k + 1) + p * f (i + 1, k) + p * r * f (i + 1, k + 1)) *
      hcancel

/-- Single geometric mode in slot 3 (`(-r)^(-k) * f (i, j)`) solves `u0AffPoly 1 p q r 0`. -/
private theorem isLatticeSol3D_mode3 {p q r : K} (hr : r ≠ 0) (f : ℤ × ℤ → K) :
    IsLatticeSol3D (u0AffPoly 1 p q r 0) (fun x ↦ (-r) ^ (-x.2.2) * f (x.1, x.2.1)) := by
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
  rw [isLatticeSol3D_u0AffPoly_iff_affOp]
  intro i j k
  have h3 : (-r) ^ (-(k + 1)) = (-r) ^ (-k) * (-r)⁻¹ := by
    rw [show -(k + 1) = -k + (-1 : ℤ) by ring, zpow_add₀ hnr, zpow_neg_one]
  have hcancel : 1 + r * (-r)⁻¹ = 0 := by field_simp; ring
  simp only [affOp, linShift1, linShift2, linShift3, shift1, shift2, shift3, h3, add_zero]
  linear_combination
    (-r) ^ (-k) * (f (i, j) + q * f (i, j + 1) + p * f (i + 1, j) + p * q * f (i + 1, j + 1)) *
      hcancel

/-- Homogeneous `u0AffPoly 1 p q r 0` solutions are closed under pointwise addition. -/
theorem isLatticeSol3D_u0AffPoly_hom_add {p q r : K} {u v : ℤ × ℤ × ℤ → K}
    (hu : IsLatticeSol3D (u0AffPoly 1 p q r 0) u)
    (hv : IsLatticeSol3D (u0AffPoly 1 p q r 0) v) :
    IsLatticeSol3D (u0AffPoly 1 p q r 0) (fun x ↦ u x + v x) := by
  rw [isLatticeSol3D_u0AffPoly_iff_affOp] at hu hv ⊢
  intro i j k
  rw [affOp_add, add_zero]
  linear_combination hu i j k + hv i j k

/-- **4D lattice lift for general `(p, q, r)`**: for any `p ≠ 0`, `r ≠ 0` and arbitrary profile
`f : ℤ × ℤ → K`, `U(i, j, k, l) = (-p)^(-i) * (-r)^(-l) * f(j, k)` is a global 4D lattice
solution of `u0AffPoly 1 p q r 0`. -/
theorem isLatticeSol4D_u0AffPoly_pair14 {p q r : K} (hp : p ≠ 0) (hr : r ≠ 0)
    (f : ℤ × ℤ → K) :
    IsLatticeSol4D (u0AffPoly 1 p q r 0)
      (fun x ↦ (-p) ^ (-x.1) * (-r) ^ (-x.2.2.2) * f (x.2.1, x.2.2.1)) := by
  refine ⟨fun l ↦ ?_, fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · have h := isLatticeSol3D_mode1 (q := q) (r := r) hp (fun y ↦ (-r) ^ (-l) * f (y.1, y.2))
    convert h using 1; ext x; ring
  · have h := isLatticeSol3D_mode1 (q := q) (r := r) hp (fun y ↦ (-r) ^ (-y.2) * f (y.1, k))
    convert h using 1; ext x; ring
  · have h := isLatticeSol3D_mode1 (q := q) (r := r) hp (fun y ↦ (-r) ^ (-y.2) * f (j, y.1))
    convert h using 1; ext x; ring
  · have h := isLatticeSol3D_mode3 (p := p) (q := q) hr (fun y ↦ (-p) ^ (-i) * f (y.1, y.2))
    convert h using 1; ext x; ring

/-- **4D lattice lift for isotropic `u0AffPoly 1 p p p 0`**: any superposition of all six pair
modes `(-p)^(-a) * (-p)^(-b) * f_{ab}(c, d)` is a global 4D lattice solution. -/
theorem isLatticeSol4D_u0AffPoly_isotropic {p : K} (hp : p ≠ 0)
    (f₁₂ f₁₃ f₁₄ f₂₃ f₂₄ f₃₄ : ℤ × ℤ → K) :
    IsLatticeSol4D (u0AffPoly 1 p p p 0) (fun x ↦
      (-p) ^ (-x.1) * (-p) ^ (-x.2.1) * f₁₂ (x.2.2.1, x.2.2.2) +
      (-p) ^ (-x.1) * (-p) ^ (-x.2.2.1) * f₁₃ (x.2.1, x.2.2.2) +
      (-p) ^ (-x.1) * (-p) ^ (-x.2.2.2) * f₁₄ (x.2.1, x.2.2.1) +
      (-p) ^ (-x.2.1) * (-p) ^ (-x.2.2.1) * f₂₃ (x.1, x.2.2.2) +
      (-p) ^ (-x.2.1) * (-p) ^ (-x.2.2.2) * f₂₄ (x.1, x.2.2.1) +
      (-p) ^ (-x.2.2.1) * (-p) ^ (-x.2.2.2) * f₃₄ (x.1, x.2.1)) := by
  have add6 : ∀ {u₁ u₂ u₃ u₄ u₅ u₆ : ℤ × ℤ × ℤ → K},
      IsLatticeSol3D (u0AffPoly 1 p p p 0) u₁ →
      IsLatticeSol3D (u0AffPoly 1 p p p 0) u₂ →
      IsLatticeSol3D (u0AffPoly 1 p p p 0) u₃ →
      IsLatticeSol3D (u0AffPoly 1 p p p 0) u₄ →
      IsLatticeSol3D (u0AffPoly 1 p p p 0) u₅ →
      IsLatticeSol3D (u0AffPoly 1 p p p 0) u₆ →
      IsLatticeSol3D (u0AffPoly 1 p p p 0)
        (fun y ↦ u₁ y + u₂ y + u₃ y + u₄ y + u₅ y + u₆ y) := fun h1 h2 h3 h4 h5 h6 ↦
    isLatticeSol3D_u0AffPoly_hom_add
      (isLatticeSol3D_u0AffPoly_hom_add
        (isLatticeSol3D_u0AffPoly_hom_add
          (isLatticeSol3D_u0AffPoly_hom_add
            (isLatticeSol3D_u0AffPoly_hom_add h1 h2) h3) h4) h5) h6
  refine ⟨fun l ↦ ?_, fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · refine add6 ?_ ?_ ?_ ?_ ?_ ?_
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.1) * f₁₂ (y.2, l)) using 1; ext y; ring
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.2) * f₁₃ (y.1, l)) using 1; ext y; ring
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-l) * f₁₄ (y.1, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode2 (p := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.2) * f₂₃ (y.1, l)) using 1; ext y; ring
    · convert isLatticeSol3D_mode2 (p := p) (r := p) hp
        (fun y ↦ (-p) ^ (-l) * f₂₄ (y.1, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode3 (p := p) (q := p) hp
        (fun y ↦ (-p) ^ (-l) * f₃₄ (y.1, y.2)) using 1; ext y; ring
  · refine add6 ?_ ?_ ?_ ?_ ?_ ?_
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.1) * f₁₂ (k, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-k) * f₁₃ (y.1, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.2) * f₁₄ (y.1, k)) using 1; ext y; ring
    · convert isLatticeSol3D_mode2 (p := p) (r := p) hp
        (fun y ↦ (-p) ^ (-k) * f₂₃ (y.1, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode2 (p := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.2) * f₂₄ (y.1, k)) using 1; ext y; ring
    · convert isLatticeSol3D_mode3 (p := p) (q := p) hp
        (fun y ↦ (-p) ^ (-k) * f₃₄ (y.1, y.2)) using 1; ext y; ring
  · refine add6 ?_ ?_ ?_ ?_ ?_ ?_
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-j) * f₁₂ (y.1, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.1) * f₁₃ (j, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.2) * f₁₄ (j, y.1)) using 1; ext y; ring
    · convert isLatticeSol3D_mode2 (p := p) (r := p) hp
        (fun y ↦ (-p) ^ (-j) * f₂₃ (y.1, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode3 (p := p) (q := p) hp
        (fun y ↦ (-p) ^ (-j) * f₂₄ (y.1, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode2 (p := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.2) * f₃₄ (y.1, j)) using 1; ext y; ring
  · refine add6 ?_ ?_ ?_ ?_ ?_ ?_
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-i) * f₁₂ (y.1, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode2 (p := p) (r := p) hp
        (fun y ↦ (-p) ^ (-i) * f₁₃ (y.1, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode3 (p := p) (q := p) hp
        (fun y ↦ (-p) ^ (-i) * f₁₄ (y.1, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.1) * f₂₃ (i, y.2)) using 1; ext y; ring
    · convert isLatticeSol3D_mode1 (q := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.2) * f₂₄ (i, y.1)) using 1; ext y; ring
    · convert isLatticeSol3D_mode2 (p := p) (r := p) hp
        (fun y ↦ (-p) ^ (-y.2) * f₃₄ (i, y.1)) using 1; ext y; ring

end FourDLifts

end

end IntegrableSystems.CubeType.O2SolutionTheory
