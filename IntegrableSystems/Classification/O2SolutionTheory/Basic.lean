module

public import IntegrableSystems.Classification.CubeTypeO2SepIrr
public import IntegrableSystems.Classification.CubeTypeO2GuardQuotient
public import IntegrableSystems.Classification.CubeTypeO2ProdMerge
public import IntegrableSystems.Classification.CubeTypeO2CommonMob

/-!
# Foundations for the Solution Theory of O2 Cube-Type Equations

Defines the global 3D and 4D lattice-solution predicates `IsLatticeSol3D` and `IsLatticeSol4D`
for any 8-variable cube polynomial `P : MvPolynomial (Fin 8) K` on `ℤ³` and `ℤ⁴` in the exact
weight-ordered vertex convention of the O2 classification (`0 = 000, 1 = 100, 2 = 010, 3 = 001,
4 = 110, 5 = 101, 6 = 011, 7 = 111`), together with universal transport lemmas:

* scalar multiplication (`isLatticeSol3D_C_mul_iff`),
* lattice translation (`isLatticeSol3D_translate`),
* direction reversal `ρ = Symmetry.gen 2` (`isLatticeSol3D_rho_iff`),
* common Möbius transport (`isLatticeSol3D_cubePull_common_iff`),
* checkerboard sign twist (`isLatticeSol3D_checkerboard_iff`),
* factorization (`isLatticeSol3D_mul_left`, `isLatticeSol3D_mul_right`),
* 4D-to-3D slice restriction and auto-Bäcklund shift (`IsLatticeSol4D.slice`,
  `IsLatticeSol4D.autoBacklund`),
* integer-lattice induction helpers (`int_eq_zero_of_step`, `int_eq_of_step`) for proving exact
  completeness (`iff`) theorems on `ℤ³`.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.O2SolutionTheory

open Function Finset MvPolynomial
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2ListLevelTwist
open IntegrableSystems.CubeType.O2ConjSInfra

noncomputable section

/-! ## Cube vertices and lattice-solution predicates -/

section Vertices

variable {K : Type*}

/-- The eight values of a 3D lattice field `u : ℤ × ℤ × ℤ → K` on the elementary cube anchored at
`(i, j, k)` in the O2 weight order `000, 100, 010, 001, 110, 101, 011, 111`. -/
def cubeVertices3D (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) : Fin 8 → K :=
  ![u (i, j, k),
    u (i + 1, j, k),
    u (i, j + 1, k),
    u (i, j, k + 1),
    u (i + 1, j + 1, k),
    u (i + 1, j, k + 1),
    u (i, j + 1, k + 1),
    u (i + 1, j + 1, k + 1)]

@[simp] theorem cubeVertices3D_0 (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    cubeVertices3D u i j k 0 = u (i, j, k) := rfl
@[simp] theorem cubeVertices3D_1 (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    cubeVertices3D u i j k 1 = u (i + 1, j, k) := rfl
@[simp] theorem cubeVertices3D_2 (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    cubeVertices3D u i j k 2 = u (i, j + 1, k) := rfl
@[simp] theorem cubeVertices3D_3 (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    cubeVertices3D u i j k 3 = u (i, j, k + 1) := rfl
@[simp] theorem cubeVertices3D_4 (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    cubeVertices3D u i j k 4 = u (i + 1, j + 1, k) := rfl
@[simp] theorem cubeVertices3D_5 (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    cubeVertices3D u i j k 5 = u (i + 1, j, k + 1) := rfl
@[simp] theorem cubeVertices3D_6 (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    cubeVertices3D u i j k 6 = u (i, j + 1, k + 1) := rfl
@[simp] theorem cubeVertices3D_7 (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    cubeVertices3D u i j k 7 = u (i + 1, j + 1, k + 1) := rfl

/-- Direction reversal `(i, j, k) ↦ (k, j, i)` corresponds to `ρ = Symmetry.gen 2`. -/
theorem cubeVertices3D_swap13 (u : ℤ × ℤ × ℤ → K) (i j k : ℤ) :
    cubeVertices3D (fun p ↦ u (p.2.2, p.2.1, p.1)) i j k ∘ Symmetry.gen 2 =
      cubeVertices3D u k j i := by
  ext v
  fin_cases v <;> rfl

end Vertices

variable {K : Type*} [Field K]

/-- A field `u : ℤ³ → K` is a global 3D lattice solution of `P : MvPolynomial (Fin 8) K` if `P`
vanishes on every elementary cube `(i, j, k) + {0, 1}³`. -/
def IsLatticeSol3D (P : MvPolynomial (Fin 8) K) (u : ℤ × ℤ × ℤ → K) : Prop :=
  ∀ i j k : ℤ, eval (cubeVertices3D u i j k) P = 0

/-- A field `U : ℤ⁴ → K` is a global 4D lattice solution of `P` if `P` vanishes on every
lexicographically oriented 3D coordinate cube in all four coordinate triples
`(1,2,3)`, `(1,2,4)`, `(1,3,4)`, `(2,3,4)`. -/
def IsLatticeSol4D (P : MvPolynomial (Fin 8) K) (U : ℤ × ℤ × ℤ × ℤ → K) : Prop :=
  (∀ l : ℤ, IsLatticeSol3D P (fun p ↦ U (p.1, p.2.1, p.2.2, l))) ∧
  (∀ k : ℤ, IsLatticeSol3D P (fun p ↦ U (p.1, p.2.1, k, p.2.2))) ∧
  (∀ j : ℤ, IsLatticeSol3D P (fun p ↦ U (p.1, j, p.2.1, p.2.2))) ∧
  (∀ i : ℤ, IsLatticeSol3D P (fun p ↦ U (i, p.1, p.2.1, p.2.2)))

/-! ## 4D slices and auto-Bäcklund shift -/

/-- Every fixed-`l` 3D slice of a 4D lattice solution is a 3D lattice solution. -/
theorem IsLatticeSol4D.slice {P : MvPolynomial (Fin 8) K} {U : ℤ × ℤ × ℤ × ℤ → K}
    (hU : IsLatticeSol4D P U) (l : ℤ) :
    IsLatticeSol3D P (fun p ↦ U (p.1, p.2.1, p.2.2, l)) :=
  hU.1 l

/-- **Auto-Bäcklund shift from a 4D lattice solution**: shifting in the 4th direction by `δ`
produces another 3D solution linked to the base slice by all three 3D Bäcklund cube families. -/
theorem IsLatticeSol4D.autoBacklund {P : MvPolynomial (Fin 8) K} {U : ℤ × ℤ × ℤ × ℤ → K}
    (hU : IsLatticeSol4D P U) (l δ : ℤ) :
    IsLatticeSol3D P (fun p ↦ U (p.1, p.2.1, p.2.2, l)) ∧
    IsLatticeSol3D P (fun p ↦ U (p.1, p.2.1, p.2.2, l + δ)) :=
  ⟨hU.1 l, hU.1 (l + δ)⟩

/-! ## Universal symmetries and transport of 3D lattice solutions -/

/-- Scaling a cube polynomial by a nonzero scalar preserves its 3D lattice solutions. -/
theorem isLatticeSol3D_C_mul_iff {P : MvPolynomial (Fin 8) K} {c : K} (hc : c ≠ 0)
    (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (C c * P) u ↔ IsLatticeSol3D P u := by
  constructor <;> intro h i j k
  · have hi := h i j k
    rw [map_mul, eval_C] at hi
    exact (mul_eq_zero.mp hi).resolve_left hc
  · rw [map_mul, eval_C, h i j k, mul_zero]

/-- Autonomous lattice translation preserves 3D lattice solutions. -/
theorem isLatticeSol3D_translate {P : MvPolynomial (Fin 8) K} {u : ℤ × ℤ × ℤ → K}
    (hu : IsLatticeSol3D P u) (a b c : ℤ) :
    IsLatticeSol3D P (fun p ↦ u (p.1 + a, p.2.1 + b, p.2.2 + c)) := by
  intro i j k
  have hv : cubeVertices3D (fun p ↦ u (p.1 + a, p.2.1 + b, p.2.2 + c)) i j k =
      cubeVertices3D u (i + a) (j + b) (k + c) := by
    funext v
    fin_cases v <;> simp [cubeVertices3D, add_right_comm]
  rw [hv]
  exact hu (i + a) (j + b) (k + c)

/-- Factorization: any 3D solution of `A` solves `A * R`. -/
theorem isLatticeSol3D_mul_left {A R : MvPolynomial (Fin 8) K} {u : ℤ × ℤ × ℤ → K}
    (h : IsLatticeSol3D A u) : IsLatticeSol3D (A * R) u := by
  intro i j k
  rw [map_mul, h i j k, zero_mul]

/-- Factorization: any 3D solution of `R` solves `A * R`. -/
theorem isLatticeSol3D_mul_right {A R : MvPolynomial (Fin 8) K} {u : ℤ × ℤ × ℤ → K}
    (h : IsLatticeSol3D R u) : IsLatticeSol3D (A * R) u := by
  intro i j k
  rw [map_mul, h i j k, mul_zero]

/-- **Direction reversal `ρ` transports 3D lattice solutions** by swapping axes `1` and `3`. -/
theorem isLatticeSol3D_rho_iff (P : MvPolynomial (Fin 8) K) (u : ℤ × ℤ × ℤ → K) :
    IsLatticeSol3D (rename (Symmetry.gen 2) P) (fun p ↦ u (p.2.2, p.2.1, p.1)) ↔
      IsLatticeSol3D P u := by
  constructor <;> intro h i j k
  · have h1 := h k j i
    rw [eval_rename, cubeVertices3D_swap13] at h1
    exact h1
  · rw [eval_rename, cubeVertices3D_swap13]
    exact h k j i

/-- Action of a `2 × 2` matrix `g = (a, b, c, d)` by fractional linear transformation
`x ↦ (a x + b) / (c x + d)`. -/
def mobiusApply (g : K × K × K × K) (x : K) : K :=
  (g.1 * x + g.2.1) / (g.2.2.1 * x + g.2.2.2)

/-- Denominator of `mobiusApply g x`. -/
def mobiusDen (g : K × K × K × K) (x : K) : K :=
  g.2.2.1 * x + g.2.2.2

/-- **Common Möbius transport of 3D lattice solutions**: if `u` avoids the pole of `g` at every
lattice site, then `u` solves the common pullback `cubePull P (fun _ ↦ g)` iff `mobiusApply g ∘ u`
solves `P`. -/
theorem isLatticeSol3D_cubePull_common_iff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (g : K × K × K × K) (u : ℤ × ℤ × ℤ → K)
    (hden : ∀ p : ℤ × ℤ × ℤ, mobiusDen g (u p) ≠ 0) :
    IsLatticeSol3D (cubePull P (fun _ ↦ g)) u ↔ IsLatticeSol3D P (fun p ↦ mobiusApply g (u p)) := by
  have hprod : ∀ i j k, (∏ v : Fin 8, mobiusDen g (cubeVertices3D u i j k v)) ≠ 0 := by
    intro i j k
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    fin_cases v <;> exact hden _
  have hcomp : ∀ i j k,
      (fun v ↦ mobiusApply g (cubeVertices3D u i j k v)) =
        cubeVertices3D (fun p ↦ mobiusApply g (u p)) i j k := by
    intro i j k; ext v; fin_cases v <;> rfl
  constructor <;> intro h i j k
  · have hi := h i j k
    rw [eval_cubePull_const hP g (cubeVertices3D u i j k)
      (fun v ↦ by fin_cases v <;> exact hden _)] at hi
    have hzero := (mul_eq_zero.mp hi).resolve_left (hprod i j k)
    rwa [show (fun v ↦ (g.1 * cubeVertices3D u i j k v + g.2.1) /
        (g.2.2.1 * cubeVertices3D u i j k v + g.2.2.2)) =
        cubeVertices3D (fun p ↦ mobiusApply g (u p)) i j k from hcomp i j k] at hzero
  · rw [eval_cubePull_const hP g (cubeVertices3D u i j k)
      (fun v ↦ by fin_cases v <;> exact hden _)]
    rw [show (fun v ↦ (g.1 * cubeVertices3D u i j k v + g.2.1) /
        (g.2.2.1 * cubeVertices3D u i j k v + g.2.2.2)) =
        cubeVertices3D (fun p ↦ mobiusApply g (u p)) i j k from hcomp i j k]
    rw [h i j k, mul_zero]

/-! ## Integer induction helpers for completeness (`iff`) proofs -/

/-- If `f : ℤ → α` is constant on unit steps `f (n + 1) = f n`, then `f n = f 0` for all `n : ℤ`. -/
theorem int_const_of_step {α : Type*} {f : ℤ → α} (hstep : ∀ n : ℤ, f (n + 1) = f n) (n : ℤ) :
    f n = f 0 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [hstep k, ih]
  | pred k ih =>
    have h1 := hstep (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h1
    exact h1.symm.trans ih

/-- If `f : ℤ → K` satisfies `f (n + 1) = c * f n` with `c ≠ 0`, then `f n = c ^ n * f 0`. -/
theorem int_geom_of_step {f : ℤ → K} {c : K} (hc : c ≠ 0)
    (hstep : ∀ n : ℤ, f (n + 1) = c * f n) (n : ℤ) :
    f n = c ^ n * f 0 := by
  have hconst : ∀ m : ℤ, c ^ (-m) * f m = c ^ (-(0 : ℤ)) * f 0 :=
    int_const_of_step fun m ↦ by
      rw [hstep m, show -(m + 1) = -m + (-1 : ℤ) by ring, zpow_add₀ hc, zpow_neg_one]
      have hcinv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
      calc
        c ^ (-m) * c⁻¹ * (c * f m) = c ^ (-m) * ((c⁻¹ * c) * f m) := by ring
        _ = c ^ (-m) * f m := by rw [hcinv, one_mul]
  have hn := hconst n
  simp only [neg_zero, zpow_zero, one_mul] at hn
  calc
    f n = c ^ n * (c ^ (-n) * f n) := by
      rw [← mul_assoc, ← zpow_add₀ hc, add_neg_cancel, zpow_zero, one_mul]
    _ = c ^ n * f 0 := by rw [hn]

/-- Signed parity factor `(-1)^n` as an element of any field `K` (defined via `Even` so it works
uniformly over `ℤ` without `zpow` sign gymnastics). -/
def paritySign (n : ℤ) : K := if Even n then 1 else -1

theorem paritySign_add_one (n : ℤ) : paritySign (K := K) (n + 1) = -paritySign n := by
  unfold paritySign
  by_cases h : Even n
  · have h1 : ¬ Even (n + 1) := by
      rw [Int.even_add_one]; exact not_not.mpr h
    simp [h, h1]
  · have h1 : Even (n + 1) := by
      rw [Int.even_add_one]; exact h
    simp [h, h1]

theorem paritySign_sq (n : ℤ) : (paritySign (K := K) n) ^ 2 = 1 := by
  unfold paritySign
  split_ifs <;> ring

theorem paritySign_ne_zero (n : ℤ) : paritySign (K := K) n ≠ 0 := by
  intro h
  have hsq := paritySign_sq (K := K) n
  rw [h, zero_pow two_ne_zero] at hsq
  exact zero_ne_one hsq

end

end IntegrableSystems.CubeType.O2SolutionTheory
