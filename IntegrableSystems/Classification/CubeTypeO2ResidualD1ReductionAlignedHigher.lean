/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionAligned

/-!
# Affine-Binary D1 Order-4 Jet Ring & Proposition 24.1 (`C₂|_H = 0`)

This module continues the unconditional affine-binary D1 reduction from
`CubeTypeO2ResidualD1ReductionAligned.lean` (Proposition 23.1 & equation (23.1)), discharging
**Proposition 24.1** (`docs/conjectures/o2-rds-astra.md` §24): `C₂|_H = 0` unconditionally
(given `G 3 = G 4 = G 5 = 0`).

## Main results

1. **Section 1 (Order-4 truncated jet ring `Jet4 L ≅ L[ε]/(ε⁵)`)**:
   - `Jet4 L`, `CommRing`, `Algebra K`, `toJet3`, `isUnit_of_c0_ne_zero`, `polyJet₄L`, `locJet₄L`,
     `aeval_jet4_c0_c1_c2`.
2. **Section 2 (Lower quadratic term `N` and order-4 cleared cross `cleared_cross_order4`)**:
   - `lowerQuadMat`, `lowerQuad`, `lowVec`: exact symmetric matrix of the homogeneous quadratic
     term `N` of the regular lower solve at `(a₀, a₁, a₂, a₃, G)`.
   - `locJet₄L_c2_upNum_X`: exact `.c2` component of `ratLocMapHom (upNum R u) _ (X i)` (`0` for
     raw coordinates `i < 4`, `N(lowVec ℓ v)` for lower-solve slots `i ∈ {4, 5, 6}`).
   - `cleared_cross_order4`: when `A(μ) = B(μ) = 0`, `C₁ = 0`, and `∀ u, A₁(V_u v) = 0`,
     `C₂(V_u v) * a_k(v) = C₂(V_k v) * a_u(v)` where `a_u(v) = A₂(V_u v) + ∑ α_{j+4} N(lowVec ...)`.
3. **Section 3 (All-degree four-pullback gcd-1 proportionality lemma)**:
   - `proportional_of_four_pullback_cross`: for any nonzero homogeneous `F : MvPolynomial (Fin 6) L`
     of degree `d`, its four pullbacks `F ∘ V_u` under `G = ![κ, -κ, κ, 0, 0, 0]` have gcd `1`,
     so any four degree-`d` homogeneous polynomials `a u` satisfying `a u * F_k = a k * F_u` satisfy
     `∃ lam : L, ∀ u, a u = C lam * F_u`.
4. **Section 4 (Unconditional Proposition 24.1)**:
   - `affine_binary_alternating_C2_H_eq_zero`: proves `Q₀ i.succ j.succ = sgn_i * sgn_j * α₀`
     for all `i ∈ {0, 1, 2}, j ∈ {3, 4, 5}`, hence `C₂|_H = 0` identically!
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.CubeType.O2ResidualD1ReductionAlignedHigher

open MvPolynomial Function Matrix
open IntegrableSystems.CubeType
open IntegrableSystems.CubeType.O2MainConditional
open IntegrableSystems.CubeType.O2Thm5Statement
open IntegrableSystems.CubeType.O2LevelIdeal
open IntegrableSystems.CubeType.O2Residual
open IntegrableSystems.CubeType.O2ResidualFactors
open IntegrableSystems.CubeType.O2ResidualPivot
open IntegrableSystems.CubeType.O2ResidualWeightedCube
open IntegrableSystems.CubeType.O2ResidualJacobianRational
open IntegrableSystems.CubeType.O2ConjS
open IntegrableSystems.CubeType.O2ConjS2
open IntegrableSystems.CubeType.O2ResidualD1Reduction
open IntegrableSystems.CubeType.O2ResidualD1ReductionAligned

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-! ## Section 1: Order-4 truncated jet ring `Jet4 L ≅ L[ε]/(ε⁵)` -/

/-- Order-4 truncated jet ring `L[ε]/(ε⁵)`. -/
@[ext]
structure Jet4 (L : Type*) where
  c0 : L
  c1 : L
  c2 : L
  c3 : L
  c4 : L

namespace Jet4

instance : Zero (Jet4 L) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One (Jet4 L) := ⟨⟨1, 0, 0, 0, 0⟩⟩
instance : Add (Jet4 L) := ⟨fun x y =>
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4⟩⟩
instance : Neg (Jet4 L) := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4⟩⟩
instance : Sub (Jet4 L) := ⟨fun x y =>
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4⟩⟩
instance : Mul (Jet4 L) := ⟨fun x y =>
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0,
   x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0⟩⟩

@[simp] lemma zero_c0 : (0 : Jet4 L).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Jet4 L).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Jet4 L).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : Jet4 L).c3 = 0 := rfl
@[simp] lemma zero_c4 : (0 : Jet4 L).c4 = 0 := rfl
@[simp] lemma one_c0 : (1 : Jet4 L).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Jet4 L).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Jet4 L).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : Jet4 L).c3 = 0 := rfl
@[simp] lemma one_c4 : (1 : Jet4 L).c4 = 0 := rfl
@[simp] lemma add_c0 (x y : Jet4 L) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : Jet4 L) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : Jet4 L) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : Jet4 L) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma add_c4 (x y : Jet4 L) : (x + y).c4 = x.c4 + y.c4 := rfl
@[simp] lemma neg_c0 (x : Jet4 L) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : Jet4 L) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : Jet4 L) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : Jet4 L) : (-x).c3 = -x.c3 := rfl
@[simp] lemma neg_c4 (x : Jet4 L) : (-x).c4 = -x.c4 := rfl
@[simp] lemma sub_c0 (x y : Jet4 L) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : Jet4 L) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : Jet4 L) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : Jet4 L) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] lemma sub_c4 (x y : Jet4 L) : (x - y).c4 = x.c4 - y.c4 := rfl
@[simp] lemma mul_c0 (x y : Jet4 L) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] lemma mul_c1 (x y : Jet4 L) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] lemma mul_c2 (x y : Jet4 L) : (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl
@[simp] lemma mul_c3 (x y : Jet4 L) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 := rfl
@[simp] lemma mul_c4 (x y : Jet4 L) :
    (x * y).c4 = x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0 := rfl

instance : CommRing (Jet4 L) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Constant embedding `L →+* Jet4 L`. -/
def ofScalar : L →+* Jet4 L where
  toFun r := ⟨r, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance : Algebra L (Jet4 L) := RingHom.toAlgebra ofScalar
instance : Algebra K (Jet4 L) := RingHom.toAlgebra (ofScalar.comp (algebraMap K L))

@[simp] lemma algebraMap_K_c0 (r : K) : (algebraMap K (Jet4 L) r).c0 = algebraMap K L r := rfl
@[simp] lemma algebraMap_K_c1 (r : K) : (algebraMap K (Jet4 L) r).c1 = 0 := rfl
@[simp] lemma algebraMap_K_c2 (r : K) : (algebraMap K (Jet4 L) r).c2 = 0 := rfl
@[simp] lemma algebraMap_K_c3 (r : K) : (algebraMap K (Jet4 L) r).c3 = 0 := rfl
@[simp] lemma algebraMap_K_c4 (r : K) : (algebraMap K (Jet4 L) r).c4 = 0 := rfl

/-- Projection `Jet4 L →+* Jet3 L` keeping orders `0..3`. -/
def toJet3 : Jet4 L →+* Jet3 L where
  toFun x := ⟨x.c0, x.c1, x.c2, x.c3⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

/-- Every element of `Jet4 L` with nonzero constant term is a unit. -/
theorem isUnit_of_c0_ne_zero {x : Jet4 L} (hx : x.c0 ≠ 0) : IsUnit x := by
  let y0 : L := x.c0⁻¹
  let y1 : L := -(x.c1 * y0) * y0
  let y2 : L := -(x.c1 * y1 + x.c2 * y0) * y0
  let y3 : L := -(x.c1 * y2 + x.c2 * y1 + x.c3 * y0) * y0
  let y4 : L := -(x.c1 * y3 + x.c2 * y2 + x.c3 * y1 + x.c4 * y0) * y0
  refine isUnit_iff_exists_inv.mpr ⟨⟨y0, y1, y2, y3, y4⟩, ?_⟩
  ext
  · simp [y0, mul_inv_cancel₀ hx]
  · simp only [mul_c1, one_c1]
    have h0 : x.c0 * y0 = 1 := mul_inv_cancel₀ hx
    dsimp only [y1]; linear_combination -(x.c1 * y0) * h0
  · simp only [mul_c2, one_c2]
    have h0 : x.c0 * y0 = 1 := mul_inv_cancel₀ hx
    dsimp only [y2]; linear_combination -(x.c1 * y1 + x.c2 * y0) * h0
  · simp only [mul_c3, one_c3]
    have h0 : x.c0 * y0 = 1 := mul_inv_cancel₀ hx
    dsimp only [y3]; linear_combination -(x.c1 * y2 + x.c2 * y1 + x.c3 * y0) * h0
  · simp only [mul_c4, one_c4]
    have h0 : x.c0 * y0 = 1 := mul_inv_cancel₀ hx
    dsimp only [y4]; linear_combination -(x.c1 * y3 + x.c2 * y2 + x.c3 * y1 + x.c4 * y0) * h0

end Jet4

/-- Order-4 polynomial jet homomorphism at `w₀` in direction `v`. -/
def polyJet₄L {m : ℕ} (w₀ v : Fin m → L) : MvPolynomial (Fin m) K →ₐ[K] Jet4 L :=
  aeval (fun j => (⟨w₀ j, v j, 0, 0, 0⟩ : Jet4 L))

/-- `Jet4.toJet3 ∘ polyJet₄L = polyJet₃L`. -/
theorem toJet3_polyJet₄L {m : ℕ} (w₀ v : Fin m → L) (P : MvPolynomial (Fin m) K) :
    Jet4.toJet3 (polyJet₄L w₀ v P) = polyJet₃L w₀ v P := by
  induction P using MvPolynomial.induction_on with
  | C r => ext <;> simp [Jet4.toJet3, polyJet₄L, polyJet₃L]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp]; ext <;> simp [Jet4.toJet3, polyJet₄L, polyJet₃L]

/-- Order-4 jet homomorphism lifted to `Localization.Away h` at `w₀` (`aeval w₀ h ≠ 0`). -/
def locJet₄L {m : ℕ} (w₀ v : Fin m → L) {h : MvPolynomial (Fin m) K} (hh : aeval w₀ h ≠ 0) :
    Localization.Away h →+* Jet4 L :=
  IsLocalization.Away.lift (x := h) (g := (polyJet₄L w₀ v).toRingHom)
    (Jet4.isUnit_of_c0_ne_zero (by
      have h3 := congrArg Jet3.c0 (toJet3_polyJet₄L w₀ v h)
      have h1 := congrArg (fun z : DualNumber L => z.fst) (toDual_polyJet₃L w₀ v h)
      simp only [Jet4.toJet3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h3
      simp only [Jet3.toDual, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        polyJet₁L_fst] at h1
      change (polyJet₄L w₀ v h).c0 ≠ 0
      rw [h3, h1]; exact hh))

@[simp]
theorem locJet₄L_algebraMap {m : ℕ} (w₀ v : Fin m → L) {h : MvPolynomial (Fin m) K}
    (hh : aeval w₀ h ≠ 0) (P : MvPolynomial (Fin m) K) :
    locJet₄L w₀ v hh (algebraMap (MvPolynomial (Fin m) K) (Localization.Away h) P) =
      polyJet₄L w₀ v P :=
  IsLocalization.Away.lift_eq _ _ P

/-- `Jet4.toJet3 ∘ locJet₄L = locJet₃L`. -/
theorem toJet3_locJet₄L {m : ℕ} (w₀ v : Fin m → L) {h : MvPolynomial (Fin m) K}
    (hh : aeval w₀ h ≠ 0) (z : Localization.Away h) :
    Jet4.toJet3 (locJet₄L w₀ v hh z) = locJet₃L w₀ v hh z := by
  have hcomp : Jet4.toJet3.comp (locJet₄L w₀ v hh) = locJet₃L w₀ v hh := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, locJet₄L_algebraMap, locJet₃L_algebraMap, toJet3_polyJet₄L]
    · intro j
      simp only [RingHom.comp_apply, locJet₄L_algebraMap, locJet₃L_algebraMap, toJet3_polyJet₄L]
  exact RingHom.congr_fun hcomp z

lemma locJet₄L_c0 {m : ℕ} (w₀ v : Fin m → L) {h : MvPolynomial (Fin m) K} (hh : aeval w₀ h ≠ 0)
    (z : Localization.Away h) : (locJet₄L w₀ v hh z).c0 = locEvalL w₀ hh z := by
  have h3 := congrArg Jet3.c0 (toJet3_locJet₄L w₀ v hh z)
  have h1 := congrArg (fun d : DualNumber L => d.fst) (toDual_locJet₃L w₀ v hh z)
  simp only [Jet4.toJet3, Jet3.toDual, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
    locJet₁L_fst] at h3 h1
  exact h3.trans h1

lemma locJet₄L_c1 {m : ℕ} (w₀ v : Fin m → L) {h : MvPolynomial (Fin m) K} (hh : aeval w₀ h ≠ 0)
    (z : Localization.Away h) : (locJet₄L w₀ v hh z).c1 = (locJet₁L w₀ v hh z).snd := by
  have h3 := congrArg Jet3.c1 (toJet3_locJet₄L w₀ v hh z)
  have h1 := congrArg (fun d : DualNumber L => d.snd) (toDual_locJet₃L w₀ v hh z)
  simp only [Jet4.toJet3, Jet3.toDual, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h3 h1
  exact h3.trans h1

/-- General Taylor expansion through order 2 in `Jet4 L` for any `P : MvPolynomial (Fin n) K`
and `U : Fin n → Jet4 L`:
- `(aeval U P).c0 = aeval (fun i => (U i).c0) P`
- `(aeval U P).c1 = ∑ i, (U i).c1 * aeval (fun j => (U j).c0) (pderiv i P)`
- `(aeval U P).c2 = (polyJet₃L (fun i => (U i).c0) (fun i => (U i).c1) P).c2 +
    ∑ i, (U i).c2 * aeval (fun j => (U j).c0) (pderiv i P)`. -/
theorem aeval_jet4_c0_c1_c2 {n : ℕ} (U : Fin n → Jet4 L) (P : MvPolynomial (Fin n) K) :
    (aeval U P).c0 = aeval (fun i => (U i).c0) P ∧
    (aeval U P).c1 = ∑ i : Fin n, (U i).c1 * aeval (fun j => (U j).c0) (pderiv i P) ∧
    (aeval U P).c2 =
      (polyJet₃L (fun i => (U i).c0) (fun i => (U i).c1) P).c2 +
        ∑ i : Fin n, (U i).c2 * aeval (fun j => (U j).c0) (pderiv i P) := by
  have h3 : Jet4.toJet3 (aeval U P) = aeval (fun i => Jet4.toJet3 (U i)) P := by
    induction P using MvPolynomial.induction_on with
    | C r => ext <;> simp [Jet4.toJet3]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, aeval_X]
  have hres := aeval_jet3_c0_c1_c2 (fun i => Jet4.toJet3 (U i)) P
  rw [← h3] at hres
  exact ⟨hres.1, hres.2.1, hres.2.2⟩

/-! ## Section 2: Quadratic term `N` of the regular lower solve & order-4 cleared cross -/

/-- The 4 lower cube input-vector maps `lowVec ℓ : (Fin 10 → L) → (Fin 7 → L)` (with zero base
deviation `0`, three singleton deviations, and three pair deviations). -/
def lowVec (ℓ : Fin 4) (v : Fin 10 → L) : Fin 7 → L :=
  match ℓ with
  | 0 => ![0, v 0, v 1, v 2, v 4, v 5, v 7]
  | 1 => ![0, v 0, v 1, v 3, v 4, v 6, v 8]
  | 2 => ![0, v 0, v 2, v 3, v 5, v 6, v 9]
  | 3 => ![0, v 1, v 2, v 3, v 7, v 8, v 9]

/-- The 3 lower-solve indices `(P, Q, R, S)` appearing in slots `4, 5, 6` of upper cube `u`. -/
def upLowerIdx : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 3
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 3

/-- Exact quadratic term `lowerQuad R a₀ a₁ a₂ a₃ G (z : Fin 6 → L)` of the regular lower solve
at `(a₀, a₁, a₂, a₃, G)`:
`N(z) = -((B(lower + ε z)).c2 + a₃ * (A(lower + ε z)).c2 + (∑ G k * z k) * (A(lower + ε z)).c1) / a`. -/
def lowerQuad (R : MvPolynomial (Fin 8) K) (a₀ a₁ a₂ a₃ : L) (G : Fin 6 → L) (z : Fin 6 → L) : L :=
  let low := lowerLevel7 a₀ a₁ a₂
  let dz : Fin 7 → L := Fin.cons 0 z
  let a := aeval low (pivot7Free R)
  (-((polyJet₃L low dz (const7Free R)).c2 + a₃ * (polyJet₃L low dz (pivot7Free R)).c2 +
    (∑ k : Fin 6, G k * z k) * (polyJet₃L low dz (pivot7Free R)).c1)) / a

/-- Exact symmetric matrix `lowerQuadMat` of `2 * lowerQuad` (`Fin 6 → Fin 6 → L`):
`2 * lowerQuad z = ∑ i, ∑ j, z i * z j * lowerQuadMat i j`. -/
def lowerQuadMat (R : MvPolynomial (Fin 8) K) (a₀ a₁ a₂ a₃ : L) (G : Fin 6 → L) (i j : Fin 6) : L :=
  let low := lowerLevel7 a₀ a₁ a₂
  let a := aeval low (pivot7Free R)
  (-((aeval low (pderiv i.succ (pderiv j.succ (const7Free R))) +
      a₃ * aeval low (pderiv i.succ (pderiv j.succ (pivot7Free R)))) +
    G i * aeval low (pderiv j.succ (pivot7Free R)) +
    G j * aeval low (pderiv i.succ (pivot7Free R)))) / a

lemma lowerQuadMat_symm (R : MvPolynomial (Fin 8) K) (a₀ a₁ a₂ a₃ : L) (G : Fin 6 → L) (i j : Fin 6) :
    lowerQuadMat R a₀ a₁ a₂ a₃ G i j = lowerQuadMat R a₀ a₁ a₂ a₃ G j i := by
  simp only [lowerQuadMat, pderiv_comm_fin i.succ j.succ]
  ring

theorem two_mul_lowerQuad (R : MvPolynomial (Fin 8) K) (a₀ a₁ a₂ a₃ : L) (G : Fin 6 → L) (z : Fin 6 → L) :
    2 * lowerQuad R a₀ a₁ a₂ a₃ G z =
      ∑ i : Fin 6, ∑ j : Fin 6, z i * z j * lowerQuadMat R a₀ a₁ a₂ a₃ G i j := by
  let low := lowerLevel7 a₀ a₁ a₂
  let dz : Fin 7 → L := Fin.cons 0 z
  let a := aeval low (pivot7Free R)
  have hB2 := two_mul_polyJet₃L_c2 low dz (const7Free R)
  have hA2 := two_mul_polyJet₃L_c2 low dz (pivot7Free R)
  have hA1 : (polyJet₃L low dz (pivot7Free R)).c1 =
      ∑ j : Fin 6, z j * aeval low (pderiv j.succ (pivot7Free R)) := by
    have h1 := (aeval_jet3_c0_c1_c2 (fun i => (⟨low i, dz i, 0, 0⟩ : Jet3 L)) (pivot7Free R)).2.1
    change (polyJet₃L low dz (pivot7Free R)).c1 = ∑ i : Fin 7, dz i * aeval low (pderiv i (pivot7Free R)) at h1
    rw [h1, Fin.sum_univ_succ]; simp [dz]
  have hsum7 : ∀ P : MvPolynomial (Fin 7) K,
      ∑ i : Fin 7, ∑ j : Fin 7, dz i * dz j * aeval low (pderiv i (pderiv j P)) =
        ∑ i : Fin 6, ∑ j : Fin 6, z i * z j * aeval low (pderiv i.succ (pderiv j.succ P)) := fun P => by
    rw [Fin.sum_univ_succ]; simp only [dz, Fin.cons_zero, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]; simp
  have hG1 : 2 * ((∑ k : Fin 6, G k * z k) * (∑ j : Fin 6, z j * aeval low (pderiv j.succ (pivot7Free R)))) =
      ∑ i : Fin 6, ∑ j : Fin 6, z i * z j *
        (G i * aeval low (pderiv j.succ (pivot7Free R)) + G j * aeval low (pderiv i.succ (pivot7Free R))) := by
    have h1 : (∑ i : Fin 6, G i * z i) * (∑ j : Fin 6, z j * aeval low (pderiv j.succ (pivot7Free R))) =
        ∑ i : Fin 6, ∑ j : Fin 6, z i * z j * (G i * aeval low (pderiv j.succ (pivot7Free R))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i : Fin 6, ∑ j : Fin 6, z i * z j * (G j * aeval low (pderiv i.succ (pivot7Free R))) =
        ∑ i : Fin 6, ∑ j : Fin 6, z i * z j * (G i * aeval low (pderiv j.succ (pivot7Free R))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [mul_add, Finset.sum_add_distrib, h2, ← h1]; ring
  dsimp only [lowerQuad, lowerQuadMat]
  rw [mul_div_assoc', mul_neg, show 2 * ((polyJet₃L low dz (const7Free R)).c2 +
      a₃ * (polyJet₃L low dz (pivot7Free R)).c2 +
      (∑ k : Fin 6, G k * z k) * (polyJet₃L low dz (pivot7Free R)).c1) =
    (2 * (polyJet₃L low dz (const7Free R)).c2) + a₃ * (2 * (polyJet₃L low dz (pivot7Free R)).c2) +
      2 * ((∑ k : Fin 6, G k * z k) * (polyJet₃L low dz (pivot7Free R)).c1) by ring,
    hB2, hA2, hA1, hsum7, hsum7, hG1]
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => by dsimp only [low]; ring

/-- Exact `.c2` component of `locJet₄L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R u) (dvd_refl _) (X i))`:
- `0` for raw coordinates `i < 4`;
- `lowerQuad R a₀ a₁ a₂ a₃ G (fun k => lowVec (upLowerIdx u j) v k.succ)` for `i = j + 4`. -/
theorem locJet₄L_c2_upNum_X [Infinite K] {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {a₀ a₁ a₂ a₃ : L} {G : Fin 6 → L}
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * G k))
    (hq_ne : aeval (lowerLevel11 a₀ a₁ a₂) (lowDen R) ≠ 0)
    (u : Fin 4) (v : Fin 10 → L) :
    let U := fun i : Fin 7 =>
      locJet₄L (lowerLevel11 a₀ a₁ a₂) (Fin.cons 0 v) hq_ne
        (ratLocMapHom (upNum R u) (dvd_refl _) (X i))
    (U 0).c2 = 0 ∧ (U 1).c2 = 0 ∧ (U 2).c2 = 0 ∧ (U 3).c2 = 0 ∧
    (∀ j : Fin 3, (U ⟨j.val + 4, by omega⟩).c2 =
      lowerQuad R a₀ a₁ a₂ a₃ G (fun k : Fin 6 => lowVec (upLowerIdx u j) v k.succ)) := by
  intro U
  set w₀ := lowerLevel11 a₀ a₁ a₂
  set v11 : Fin 11 → L := Fin.cons 0 v
  set a := aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R)
  have hraw : ∀ (i : Fin 7) (k : Fin 11), upNum R u i = lowDen R * X k → (U i).c2 = 0 := by
    intro i k hik
    have hmul : (U i) * polyJet₄L w₀ v11 (lowDen R) =
        polyJet₄L w₀ v11 (upNum R u i) := by
      have h1 := ratLocHom_X_mul_q (upNum R u) (dvd_refl (lowDen R)) (Localization.Away (lowDen R)) i
      have h2 := congrArg (locJet₄L w₀ v11 hq_ne) h1
      dsimp only [U, ratLocMapHom]
      simpa only [map_mul, locJet₄L_algebraMap] using h2
    rw [hik, map_mul] at hmul
    have hunit : IsUnit (polyJet₄L w₀ v11 (lowDen R)) :=
      Jet4.isUnit_of_c0_ne_zero (by
        have := locJet₄L_c0 w₀ v11 hq_ne (algebraMap _ _ (lowDen R))
        rw [locJet₄L_algebraMap, locEvalL_algebraMap] at this
        rwa [this])
    have hUeq : U i = polyJet₄L w₀ v11 (X k) := hunit.mul_right_cancel (by rw [hmul, mul_comm])
    rw [hUeq]; simp [polyJet₄L]
  -- Helper for each lower solve slot `ℓ : Fin 4`: `U i * polyJet₄L (lowerA ℓ) + polyJet₄L (lowerB ℓ) = 0`
  have hsolve : ∀ (i : Fin 7) (ℓ : Fin 4) (M : MvPolynomial (Fin 11) K),
      lowDen R = lowerA (evalP R) ℓ * M →
      upNum R u i = -lowerB (evalP R) ℓ * M →
      aeval w₀ M ≠ 0 →
      (U i).c2 = lowerQuad R a₀ a₁ a₂ a₃ G (fun k : Fin 6 => lowVec ℓ v k.succ) := by
    intro i ℓ M hden hnum hM_ne
    have hmul : (U i) * polyJet₄L w₀ v11 (lowDen R) = polyJet₄L w₀ v11 (upNum R u i) := by
      have h1 := ratLocHom_X_mul_q (upNum R u) (dvd_refl (lowDen R)) (Localization.Away (lowDen R)) i
      have h2 := congrArg (locJet₄L w₀ v11 hq_ne) h1
      dsimp only [U, ratLocMapHom]
      simpa only [map_mul, locJet₄L_algebraMap] using h2
    rw [hden, hnum, map_mul, map_mul, map_neg] at hmul
    have hM_unit : IsUnit (polyJet₄L w₀ v11 M) :=
      Jet4.isUnit_of_c0_ne_zero (by
        have := locJet₄L_c0 w₀ v11 hq_ne (algebraMap _ _ M)
        rw [locJet₄L_algebraMap, locEvalL_algebraMap] at this
        rwa [this])
    have hBA : U i * polyJet₄L w₀ v11 (lowerA (evalP R) ℓ) + polyJet₄L w₀ v11 (lowerB (evalP R) ℓ) = 0 := by
      have h1 : U i * polyJet₄L w₀ v11 (lowerA (evalP R) ℓ) = -polyJet₄L w₀ v11 (lowerB (evalP R) ℓ) :=
        hM_unit.mul_right_cancel (by rw [mul_assoc, hmul])
      linear_combination h1
    have hlowA : lowerA (evalP R) ℓ = rename (lowerFaceMap ℓ) (pivot7Free R) := lowerA_eq_rename hR ℓ
    have hlowB : lowerB (evalP R) ℓ = rename (lowerFaceMap ℓ) (const7Free R) := lowerB_eq_rename hR ℓ
    have hjet_ren : ∀ P : MvPolynomial (Fin 7) K,
        Jet4.toJet3 (polyJet₄L w₀ v11 (rename (lowerFaceMap ℓ) P)) =
          polyJet₃L (lowerLevel7 a₀ a₁ a₂) (lowVec ℓ v) P := fun P => by
      rw [toJet3_polyJet₄L]
      induction P using MvPolynomial.induction_on with
      | C r => ext <;> simp [polyJet₃L]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, map_mul, map_mul, rename_X, hp]
        have hXj : polyJet₃L w₀ v11 (X (lowerFaceMap ℓ j) : MvPolynomial (Fin 11) K) =
            polyJet₃L (lowerLevel7 a₀ a₁ a₂) (lowVec ℓ v) (X j : MvPolynomial (Fin 7) K) := by
          simp only [polyJet₃L, aeval_X]
          fin_cases ℓ <;> fin_cases j <;> ext <;>
            simp [lowerFaceMap, w₀, v11, lowerLevel11, lowerLevel7, lowVec] <;> rfl
        rw [hXj]
    have hA_c0 : (polyJet₄L w₀ v11 (lowerA (evalP R) ℓ)).c0 = a := by
      rw [hlowA]
      have := congrArg Jet3.c0 (hjet_ren (pivot7Free R))
      have h0 := (aeval_jet3_c0_c1_c2 (fun j => (⟨lowerLevel7 a₀ a₁ a₂ j, lowVec ℓ v j, 0, 0⟩ : Jet3 L)) (pivot7Free R)).1
      exact this.trans h0
    have hA_c1 : (polyJet₄L w₀ v11 (lowerA (evalP R) ℓ)).c1 =
        (polyJet₃L (lowerLevel7 a₀ a₁ a₂) (lowVec ℓ v) (pivot7Free R)).c1 := by
      rw [hlowA]; exact congrArg Jet3.c1 (hjet_ren (pivot7Free R))
    have hA_c2 : (polyJet₄L w₀ v11 (lowerA (evalP R) ℓ)).c2 =
        (polyJet₃L (lowerLevel7 a₀ a₁ a₂) (lowVec ℓ v) (pivot7Free R)).c2 := by
      rw [hlowA]; exact congrArg Jet3.c2 (hjet_ren (pivot7Free R))
    have hB_c2 : (polyJet₄L w₀ v11 (lowerB (evalP R) ℓ)).c2 =
        (polyJet₃L (lowerLevel7 a₀ a₁ a₂) (lowVec ℓ v) (const7Free R)).c2 := by
      rw [hlowB]; exact congrArg Jet3.c2 (hjet_ren (const7Free R))
    have hU_c0 : (U i).c0 = a₃ := by
      have h0 := congrArg Jet4.c0 hBA
      simp only [Jet4.add_c0, Jet4.mul_c0, Jet4.zero_c0, hA_c0] at h0
      have hB0 : (polyJet₄L w₀ v11 (lowerB (evalP R) ℓ)).c0 = aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) := by
        rw [hlowB]
        have := congrArg Jet3.c0 (hjet_ren (const7Free R))
        have h' := (aeval_jet3_c0_c1_c2 (fun j => (⟨lowerLevel7 a₀ a₁ a₂ j, lowVec ℓ v j, 0, 0⟩ : Jet3 L)) (const7Free R)).1
        exact this.trans h'
      rw [hB0] at h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h0 - hsol : ((U i).c0 - a₃) * a = 0)).resolve_right ha_ne)
    have hU_c1 : (U i).c1 = ∑ k : Fin 6, G k * lowVec ℓ v k.succ := by
      have h1 := congrArg Jet4.c1 hBA
      simp only [Jet4.add_c1, Jet4.mul_c1, Jet4.zero_c1, hA_c0, hU_c0, hA_c1] at h1
      have hB1 : (polyJet₄L w₀ v11 (lowerB (evalP R) ℓ)).c1 =
          (polyJet₃L (lowerLevel7 a₀ a₁ a₂) (lowVec ℓ v) (const7Free R)).c1 := by
        rw [hlowB]; exact congrArg Jet3.c1 (hjet_ren (const7Free R))
      rw [hB1] at h1
      have hA1' := (aeval_jet3_c0_c1_c2 (fun j => (⟨lowerLevel7 a₀ a₁ a₂ j, lowVec ℓ v j, 0, 0⟩ : Jet3 L)) (pivot7Free R)).2.1
      have hB1' := (aeval_jet3_c0_c1_c2 (fun j => (⟨lowerLevel7 a₀ a₁ a₂ j, lowVec ℓ v j, 0, 0⟩ : Jet3 L)) (const7Free R)).2.1
      change (polyJet₃L (lowerLevel7 a₀ a₁ a₂) (lowVec ℓ v) (pivot7Free R)).c1 = _ at hA1'
      change (polyJet₃L (lowerLevel7 a₀ a₁ a₂) (lowVec ℓ v) (const7Free R)).c1 = _ at hB1'
      have hv0 : lowVec ℓ v 0 = 0 := by fin_cases ℓ <;> rfl
      have hsum_succ : ∀ f : Fin 7 → L, f 0 = 0 → ∑ r : Fin 7, f r = ∑ k : Fin 6, f k.succ := fun f hf => by
        rw [Fin.sum_univ_succ, hf, zero_add]
      rw [hA1', hB1'] at h1
      dsimp only at h1
      rw [hsum_succ _ (by simp [hv0]), hsum_succ _ (by simp [hv0])] at h1
      have hsum : (∑ k : Fin 6, lowVec ℓ v k.succ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R))) +
          a₃ * (∑ k : Fin 6, lowVec ℓ v k.succ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R))) =
          -(a * ∑ k : Fin 6, G k * lowVec ℓ v k.succ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by linear_combination lowVec ℓ v k.succ * hgrad k
      have h1' : (U i).c1 * a +
          ((∑ k : Fin 6, lowVec ℓ v k.succ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R))) +
            a₃ * ∑ k : Fin 6, lowVec ℓ v k.succ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R))) = 0 := by
        linear_combination h1
      rw [hsum] at h1'
      have hmul : ((U i).c1 - ∑ k : Fin 6, G k * lowVec ℓ v k.succ) * a = 0 := by
        linear_combination h1'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ha_ne)
    have h2 := congrArg Jet4.c2 hBA
    simp only [Jet4.add_c2, Jet4.mul_c2, Jet4.zero_c2, hA_c0, hU_c0, hU_c1, hA_c1, hA_c2, hB_c2] at h2
    have hdz : Fin.cons 0 (fun k : Fin 6 => lowVec ℓ v k.succ) = lowVec ℓ v := by
      funext j; cases j using Fin.cases with
      | zero => fin_cases ℓ <;> rfl
      | succ k => rfl
    dsimp only [lowerQuad]
    rw [hdz, eq_div_iff ha_ne]
    linear_combination h2
  -- Extract nonvanishing of `lowerA ℓ` at `w₀` from `hq_ne`
  have hA_ne : ∀ ℓ : Fin 4, aeval w₀ (lowerA (evalP R) ℓ) ≠ 0 := by
    have hq' : aeval w₀ (lowerA (evalP R) 0) * aeval w₀ (lowerA (evalP R) 1) *
        aeval w₀ (lowerA (evalP R) 2) * aeval w₀ (lowerA (evalP R) 3) ≠ 0 := by
      simpa [lowDen, map_mul] using hq_ne
    intro ℓ; fin_cases ℓ
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq'))
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq'))
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul hq')
    · exact right_ne_zero_of_mul hq'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · fin_cases u <;> exact hraw 0 _ rfl
  · fin_cases u <;> exact hraw 1 _ rfl
  · fin_cases u <;> exact hraw 2 _ rfl
  · fin_cases u <;> exact hraw 3 _ rfl
  · intro j
    let cof : Fin 4 → MvPolynomial (Fin 11) K
      | 0 => lowerA (evalP R) 1 * lowerA (evalP R) 2 * lowerA (evalP R) 3
      | 1 => lowerA (evalP R) 0 * lowerA (evalP R) 2 * lowerA (evalP R) 3
      | 2 => lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 3
      | 3 => lowerA (evalP R) 0 * lowerA (evalP R) 1 * lowerA (evalP R) 2
    have hcof_den : ∀ ℓ : Fin 4, lowDen R = lowerA (evalP R) ℓ * cof ℓ := fun ℓ => by
      match ℓ with
      | 0 | 1 | 2 | 3 => dsimp only [lowDen, cof]; ring
    have hcof_ne : ∀ ℓ : Fin 4, aeval w₀ (cof ℓ) ≠ 0 := fun ℓ => by
      match ℓ with
      | 0 | 1 | 2 | 3 =>
        dsimp only [cof]; simp only [map_mul]
        exact mul_ne_zero (mul_ne_zero (hA_ne _) (hA_ne _)) (hA_ne _)
    refine hsolve _ (upLowerIdx u j) (cof (upLowerIdx u j)) (hcof_den _) ?_ (hcof_ne _)
    match u, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 =>
      dsimp only [upNum, upLowerIdx, cof]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      try ring

/-- **Order-4 cleared GA identity for actual `GoodRule R` when `C₁ = 0` and `A₁ ∘ V_u = 0`**:
at a regular lower level datum `(a₀, a₁, a₂, a₃, G)` with singular upper point `μ = upperLevel7 a₁ a₂ a₃`,
if `A(μ) = 0`, `B(μ) = 0`, `C₁ = 0`, and `∀ u, A₁(V_u v) = 0`, then for ALL `u, k : Fin 4` and
ALL `v : Fin 10 → L`:
`C₂(V_u v) * a_k(v) = C₂(V_k v) * a_u(v)`
where
`a_u(v) = (polyJet₃L μ (V_u v) A).c2 + ∑ j : Fin 3, α (j + 4) * lowerQuad R a₀ a₁ a₂ a₃ G (lowVec (upLowerIdx u j) v ∘ Fin.succ)`! -/
theorem cleared_cross_order4 [Infinite K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {a₀ a₁ a₂ a₃ a₄ : L} {G : Fin 6 → L}
    (ha_ne : aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) ≠ 0)
    (hsol : aeval (lowerLevel7 a₀ a₁ a₂) (const7Free R) +
      a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) = 0)
    (hgrad : ∀ k : Fin 6,
      aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (const7Free R)) +
        a₃ * aeval (lowerLevel7 a₀ a₁ a₂) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 a₀ a₁ a₂) (pivot7Free R) * G k))
    (hupA : aeval (upperLevel7 a₁ a₂ a₃) (pivot7Free R) = 0)
    (hupB : aeval (upperLevel7 a₁ a₂ a₃) (const7Free R) = 0)
    (hC1 : ∀ j : Fin 7,
      aeval (upperLevel7 a₁ a₂ a₃) (pderiv j (const7Free R)) +
        a₄ * aeval (upperLevel7 a₁ a₂ a₃) (pderiv j (pivot7Free R)) = 0)
    (hA1_zero : ∀ (i : Fin 4) (v : Fin 10 → L),
      ∑ j : Fin 7, upperJetMap G i v j * aeval (upperLevel7 a₁ a₂ a₃) (pderiv j (pivot7Free R)) = 0)
    (u k : Fin 4) (v : Fin 10 → L) :
    let μ := upperLevel7 a₁ a₂ a₃
    let C₂ := fun w : Fin 7 → L =>
      (polyJet₃L μ w (const7Free R)).c2 + a₄ * (polyJet₃L μ w (pivot7Free R)).c2
    let aQuad : Fin 4 → L := fun i =>
      (polyJet₃L μ (upperJetMap G i v) (pivot7Free R)).c2 +
        ∑ j : Fin 3,
          lowerQuad R a₀ a₁ a₂ a₃ G (fun r : Fin 6 => lowVec (upLowerIdx i j) v r.succ) *
            aeval μ (pderiv ⟨j.val + 4, by omega⟩ (pivot7Free R))
    C₂ (upperJetMap G u v) * aQuad k = C₂ (upperJetMap G k v) * aQuad u := by
  intro μ C₂ aQuad
  set w₀ := lowerLevel11 a₀ a₁ a₂
  obtain ⟨_, hq_ev, _⟩ := aeval_lowDen_and_upNum hGood.1 ha_ne hsol
  have hq_ne : aeval w₀ (lowDen R) ≠ 0 := by rw [hq_ev]; exact pow_ne_zero 4 ha_ne
  have hlow_ne : lowDen R ≠ 0 := fun h => hq_ne (by rw [h, map_zero])
  have hcross := cross_identity_away_of_dvd hGood.1 hGood.2.2.2 hlow_ne (dvd_refl (lowDen R)) u k
  have hjet := congrArg (locJet₄L w₀ (Fin.cons 0 v) hq_ne) hcross
  simp only [map_mul] at hjet
  let U : Fin 4 → Fin 7 → Jet4 L := fun i j =>
    locJet₄L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) (X j))
  have hrat_eq : ∀ (i : Fin 4) (P : MvPolynomial (Fin 7) K),
      locJet₄L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) P) = aeval (U i) P := by
    intro i P
    induction P using MvPolynomial.induction_on with
    | C r =>
      have h1 : ratLocMapHom (upNum R i) (dvd_refl _) (C r) =
          algebraMap (MvPolynomial (Fin 11) K) (Localization.Away (lowDen R)) (C r) := by
        simp [ratLocMapHom]
      rw [h1, locJet₄L_algebraMap]
      ext <;> simp [polyJet₄L]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, aeval_X]; rfl
  have hU0 : ∀ i : Fin 4, (fun j => (U i j).c0) = μ := fun i => by
    funext j
    rw [locJet₄L_c0, locEvalL_ratLocMapHom_X]
    obtain ⟨_, hq', hup'⟩ := aeval_lowDen_and_upNum hGood.1 ha_ne hsol
    rw [hq', hup' i j, mul_div_cancel_left₀ _ (pow_ne_zero 4 ha_ne)]
  have hU1 : ∀ i : Fin 4, (fun j => (U i j).c1) = upperJetMap G i v := fun i => by
    funext j
    rw [locJet₄L_c1, locJet₁L_snd_upNum_X hGood.1 ha_ne hsol hgrad (dvd_refl _) hq_ne i v j]
  set Au := aeval (U u) (pivot7Free R)
  set Ak := aeval (U k) (pivot7Free R)
  set Bu := aeval (U u) (const7Free R)
  set Bk := aeval (U k) (const7Free R)
  rw [hrat_eq u, hrat_eq k, hrat_eq u, hrat_eq k] at hjet
  set Cu : Jet4 L := Bu + Jet4.ofScalar a₄ * Au
  set Ck : Jet4 L := Bk + Jet4.ofScalar a₄ * Ak
  have hcrossC : Cu * Ak = Ck * Au := by
    simp only [Cu, Ck, add_mul]; rw [hjet]; ring
  have hU1' : ∀ i j, (U i j).c1 = upperJetMap G i v j := fun i j => congrFun (hU1 i) j
  have hA_info : ∀ i : Fin 4,
      (aeval (U i) (pivot7Free R)).c0 = 0 ∧
      (aeval (U i) (pivot7Free R)).c1 = 0 ∧
      (aeval (U i) (pivot7Free R)).c2 = aQuad i := fun i => by
    obtain ⟨hc0, hc1, hc2⟩ := aeval_jet4_c0_c1_c2 (U i) (pivot7Free R)
    rw [hU0 i] at hc0 hc1 hc2; rw [hU1 i] at hc2; simp_rw [hU1' i] at hc1
    obtain ⟨h0, h1, h2, h3, h456⟩ := locJet₄L_c2_upNum_X hGood.1 ha_ne hsol hgrad hq_ne i v
    have h0' : (U i 0).c2 = 0 := h0
    have h1' : (U i 1).c2 = 0 := h1
    have h2' : (U i 2).c2 = 0 := h2
    have h3' : (U i 3).c2 = 0 := h3
    have h456' : ∀ j : Fin 3, (U i ⟨j.val + 4, by omega⟩).c2 =
        lowerQuad R a₀ a₁ a₂ a₃ G (fun r : Fin 6 => lowVec (upLowerIdx i j) v r.succ) := h456
    refine ⟨hc0.trans hupA, hc1.trans (hA1_zero i v), ?_⟩
    rw [hc2]
    dsimp only [aQuad]
    congr 1
    rw [Fin.sum_univ_seven, Fin.sum_univ_three]
    change (U i 0).c2 * _ + (U i 1).c2 * _ + (U i 2).c2 * _ + (U i 3).c2 * _ +
        (U i ⟨(0 : Fin 3).val + 4, by omega⟩).c2 * _ +
        (U i ⟨(1 : Fin 3).val + 4, by omega⟩).c2 * _ +
        (U i ⟨(2 : Fin 3).val + 4, by omega⟩).c2 * _ = _
    rw [h0', h1', h2', h3', h456' 0, h456' 1, h456' 2]
    simp only [zero_mul, zero_add]
    rfl
  have hC_info : ∀ i : Fin 4,
      (aeval (U i) (const7Free R) + Jet4.ofScalar a₄ * aeval (U i) (pivot7Free R)).c0 = 0 ∧
      (aeval (U i) (const7Free R) + Jet4.ofScalar a₄ * aeval (U i) (pivot7Free R)).c1 = 0 ∧
      (aeval (U i) (const7Free R) + Jet4.ofScalar a₄ * aeval (U i) (pivot7Free R)).c2 =
        C₂ (upperJetMap G i v) := fun i => by
    obtain ⟨hB0, hB1, hB2⟩ := aeval_jet4_c0_c1_c2 (U i) (const7Free R)
    obtain ⟨hA0, hA1, hA2⟩ := aeval_jet4_c0_c1_c2 (U i) (pivot7Free R)
    rw [hU0 i] at hB0 hB1 hB2 hA0 hA1 hA2; rw [hU1 i] at hB2 hA2; simp_rw [hU1' i] at hB1 hA1
    refine ⟨?_, ?_, ?_⟩
    · change (aeval (U i) (const7Free R)).c0 + a₄ * (aeval (U i) (pivot7Free R)).c0 = 0
      rw [hB0, hA0, hupB, hupA, mul_zero, add_zero]
    · change (aeval (U i) (const7Free R)).c1 + (a₄ * (aeval (U i) (pivot7Free R)).c1 + 0 * (aeval (U i) (pivot7Free R)).c0) = 0
      rw [hB1, hA1, zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by linear_combination upperJetMap G i v j * hC1 j
    · change (aeval (U i) (const7Free R)).c2 + (a₄ * (aeval (U i) (pivot7Free R)).c2 +
        0 * (aeval (U i) (pivot7Free R)).c1 + 0 * (aeval (U i) (pivot7Free R)).c0) = C₂ (upperJetMap G i v)
      rw [hB2, hA2]
      have hcancel : (∑ j : Fin 7, (U i j).c2 * aeval μ (pderiv j (const7Free R))) +
          a₄ * (∑ j : Fin 7, (U i j).c2 * aeval μ (pderiv j (pivot7Free R))) = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun j _ => by linear_combination (U i j).c2 * hC1 j
      dsimp only [C₂]; linear_combination hcancel
  have hc4 := congrArg Jet4.c4 hcrossC
  obtain ⟨hAu0, hAu1, hAu2⟩ := hA_info u
  obtain ⟨hAk0, hAk1, hAk2⟩ := hA_info k
  obtain ⟨hCu0, hCu1, hCu2⟩ := hC_info u
  obtain ⟨hCk0, hCk1, hCk2⟩ := hC_info k
  change Au.c0 = 0 at hAu0; change Au.c1 = 0 at hAu1; change Au.c2 = aQuad u at hAu2
  change Ak.c0 = 0 at hAk0; change Ak.c1 = 0 at hAk1; change Ak.c2 = aQuad k at hAk2
  change Cu.c0 = 0 at hCu0; change Cu.c1 = 0 at hCu1; change Cu.c2 = C₂ (upperJetMap G u v) at hCu2
  change Ck.c0 = 0 at hCk0; change Ck.c1 = 0 at hCk1; change Ck.c2 = C₂ (upperJetMap G k v) at hCk2
  simp only [Jet4.mul_c4, hCu0, hCk0, hCu1, hCk1, hCu2, hCk2, hAu0, hAk0, hAu1, hAk1, hAu2, hAk2,
    zero_mul, mul_zero, zero_add, add_zero] at hc4
  exact hc4

/-! ## Section 3: All-degree four-pullback gcd-1 proportionality lemma (§24) -/

section PullbackGCD

variable {M : Type*} [Field M]

/-- The 4 polynomial pullback homomorphisms `V_u^* : MvPolynomial (Fin 6) M →ₐ[M] MvPolynomial (Fin 10) M`
for the alternating jet `G = ![κ, -κ, κ, 0, 0, 0]` (`X 0..2 ↦` raw pairs, `X 3..5 ↦` lower outputs). -/
def altPullHom (κ : M) (u : Fin 4) : MvPolynomial (Fin 6) M →ₐ[M] MvPolynomial (Fin 10) M :=
  let P : MvPolynomial (Fin 10) M := C κ * (X 0 - X 1 + X 2)
  let Q : MvPolynomial (Fin 10) M := C κ * (X 0 - X 1 + X 3)
  let R : MvPolynomial (Fin 10) M := C κ * (X 0 - X 2 + X 3)
  let S : MvPolynomial (Fin 10) M := C κ * (X 1 - X 2 + X 3)
  match u with
  | 0 => aeval ![X 4, X 5, X 6, P, Q, R]
  | 1 => aeval ![X 4, X 7, X 8, P, Q, S]
  | 2 => aeval ![X 5, X 7, X 9, P, R, S]
  | 3 => aeval ![X 6, X 8, X 9, Q, R, S]

/-- Evaluation of `altPullHom κ u F` at `v : Fin 10 → M` equals `eval (fun k => upperJetMap ![κ,-κ,κ,0,0,0] u v k.succ) F`. -/
theorem eval_altPullHom (κ : M) (u : Fin 4) (F : MvPolynomial (Fin 6) M) (v : Fin 10 → M) :
    eval v (altPullHom κ u F) =
      eval (fun k : Fin 6 => upperJetMap ![κ, -κ, κ, 0, 0, 0] u v k.succ) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [altPullHom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    congr 1
    fin_cases u <;> fin_cases j <;> simp [altPullHom, upperJetMap, lowerOutJet] <;> ring

/-- Invertible linear coordinate change `coordEquiv κ : MvPolynomial (Fin 10) M ≃ₐ[M] MvPolynomial (Fin 10) M`
sending `(P, Q, R, S; e₁₂..e₃₄) ↦ (X 0, X 1, X 2, X 3; X 4..X 9)`. -/
def coordFwd (κ : M) : MvPolynomial (Fin 10) M →ₐ[M] MvPolynomial (Fin 10) M :=
  aeval ![C κ⁻¹ * (X 0 - X 1 + X 2), C κ⁻¹ * (X 0 - X 1 + X 3),
          C κ⁻¹ * (X 0 - X 2 + X 3), C κ⁻¹ * (X 1 - X 2 + X 3),
          X 4, X 5, X 6, X 7, X 8, X 9]

def coordInv (κ : M) : MvPolynomial (Fin 10) M →ₐ[M] MvPolynomial (Fin 10) M :=
  aeval ![C κ * (X 0 - X 1 + X 2), C κ * (X 0 - X 1 + X 3),
          C κ * (X 0 - X 2 + X 3), C κ * (X 1 - X 2 + X 3),
          X 4, X 5, X 6, X 7, X 8, X 9]

lemma coordFwd_comp_coordInv {κ : M} (hκ : κ ≠ 0) :
    (coordFwd κ).comp (coordInv κ) = AlgHom.id M (MvPolynomial (Fin 10) M) := by
  apply MvPolynomial.algHom_ext; intro i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    simp only [AlgHom.comp_apply, AlgHom.id_apply, coordFwd, coordInv, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    try (simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ,
      map_one, one_mul]; ring)

lemma coordInv_comp_coordFwd {κ : M} (hκ : κ ≠ 0) :
    (coordInv κ).comp (coordFwd κ) = AlgHom.id M (MvPolynomial (Fin 10) M) := by
  apply MvPolynomial.algHom_ext; intro i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    simp only [AlgHom.comp_apply, AlgHom.id_apply, coordFwd, coordInv, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    try (simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ,
      map_one, one_mul]; ring)

/-- The 4 variable-inclusion maps `pullIdx u : Fin 6 → Fin 10` in `(P, Q, R, S; e₁₂..e₃₄)` coordinates. -/
def pullIdx : Fin 4 → Fin 6 → Fin 10
  | 0 => ![4, 5, 6, 0, 1, 2]
  | 1 => ![4, 7, 8, 0, 1, 3]
  | 2 => ![5, 7, 9, 0, 2, 3]
  | 3 => ![6, 8, 9, 1, 2, 3]

lemma pullIdx_injective (u : Fin 4) : Function.Injective (pullIdx u) := by
  intro i j hij; fin_cases u <;> fin_cases i <;> fin_cases j <;> simp_all [pullIdx]

/-- In `(P, Q, R, S; e₁₂..e₃₄)` coordinates, `coordFwd κ (altPullHom κ u F) = rename (pullIdx u) F`! -/
lemma coordFwd_altPullHom {κ : M} (hκ : κ ≠ 0) (u : Fin 4) (F : MvPolynomial (Fin 6) M) :
    coordFwd κ (altPullHom κ u F) = rename (pullIdx u) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [coordFwd, altPullHom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, rename_X]
    congr 1
    match u, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 =>
      simp only [coordFwd, altPullHom, pullIdx, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_add, map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
      try (simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ,
        map_one, one_mul]; ring)

/-- Over a field, `totalDegree (f * g) = totalDegree f + totalDegree g` for nonzero polynomials `f, g`. -/
lemma totalDegree_mul_eq_of_ne_zero {n : ℕ} {f g : MvPolynomial (Fin n) M}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree := by
  by_contra hne
  have hle := totalDegree_mul f g
  have hlt : (f * g).totalDegree < f.totalDegree + g.totalDegree := lt_of_le_of_ne hle hne
  set df := f.totalDegree
  set dg := g.totalDegree
  let fTop := f.homogeneousComponent df
  let gTop := g.homogeneousComponent dg
  have htop_ne : ∀ {P : MvPolynomial (Fin n) M}, P ≠ 0 → P.homogeneousComponent P.totalDegree ≠ 0 := by
    intro P hP hz
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image P.support (fun m => m.sum fun _ e => e)
      (Finset.nonempty_iff_ne_empty.mpr fun he => hP (support_eq_empty.mp he))
    have hmd : m.degree = P.totalDegree :=
      le_antisymm (le_totalDegree hm) (Finset.sup_le fun k hk => hmax k hk)
    have hc := congrArg (fun Q => Q.coeff m) hz
    rw [coeff_homogeneousComponent] at hc
    simp only [hmd, ↓reduceIte] at hc
    exact mem_support_iff.mp hm hc
  have hprod_ne : fTop * gTop ≠ 0 := mul_ne_zero (htop_ne hf) (htop_ne hg)
  have hprod_hom : (fTop * gTop).IsHomogeneous (df + dg) :=
    (homogeneousComponent_isHomogeneous df f).mul (homogeneousComponent_isHomogeneous dg g)
  have hcomp_eq : (f * g).homogeneousComponent (df + dg) = fTop * gTop := by
    ext m
    rw [coeff_homogeneousComponent]
    by_cases hmd : m.degree = df + dg
    · simp only [hmd, ↓reduceIte, coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases h1 : f.coeff ab.1 = 0
      · simp [fTop, coeff_homogeneousComponent, h1]
      · by_cases h2 : g.coeff ab.2 = 0
        · simp [gTop, coeff_homogeneousComponent, h2]
        · have hle1 : ab.1.degree ≤ df := le_totalDegree (mem_support_iff.mpr h1)
          have hle2 : ab.2.degree ≤ dg := le_totalDegree (mem_support_iff.mpr h2)
          have hsum := congrArg (fun d : Fin n →₀ ℕ => d.sum fun _ e => e) hab
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hsum
          change ab.1.degree + ab.2.degree = m.degree at hsum
          have ha1 : ab.1.degree = df := by omega
          have ha2 : ab.2.degree = dg := by omega
          simp only [fTop, gTop, coeff_homogeneousComponent, ha1, ha2, ↓reduceIte]
    · simp only [hmd, ↓reduceIte]
      symm; by_contra hne0
      have h1 := hprod_hom hne0
      exact hmd (by change ∑ i ∈ m.support, m i = df + dg; simpa [Finsupp.weight_apply, Finsupp.sum] using h1)
  have hcomp_zero : (f * g).homogeneousComponent (df + dg) = 0 := by
    ext m
    rw [coeff_homogeneousComponent]
    split_ifs with hmd
    · by_contra hne0
      have hle' : m.degree ≤ (f * g).totalDegree := le_totalDegree (mem_support_iff.mpr hne0)
      omega
    · rfl
  exact hprod_ne (hcomp_eq.symm.trans hcomp_zero)

/-- `altPullHom κ u` preserves homogeneity of any degree `d`. -/
lemma altPullHom_isHomogeneous {κ : M} (u : Fin 4) {d : ℕ} {P : MvPolynomial (Fin 6) M}
    (hP : P.IsHomogeneous d) : (altPullHom κ u P).IsHomogeneous d := by
  have hlin3 : ∀ a b c : Fin 10,
      (C κ * (X a - X b + X c) : MvPolynomial (Fin 10) M).IsHomogeneous 1 := fun a b c => by
    simpa [zero_add] using (isHomogeneous_C (Fin 10) κ).mul
      (((isHomogeneous_X M a).sub (isHomogeneous_X M b)).add (isHomogeneous_X M c))
  have hlin : ∀ i : Fin 6, (altPullHom κ u (X i)).IsHomogeneous 1 := fun i => by
    fin_cases u <;> fin_cases i <;> simp only [altPullHom, aeval_X]
    all_goals first | exact isHomogeneous_X M _ | exact hlin3 _ _ _
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [monomial_eq, map_mul, map_finsuppProd]
  have hCm : altPullHom κ u (C (P.coeff m)) = C (P.coeff m) := by
    fin_cases u <;> simp [altPullHom, MvPolynomial.algebraMap_eq]
  rw [hCm]
  have hdegm : ∑ i ∈ m.support, m i = d := by
    have h1 := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  have hprod : (m.prod fun i k => (altPullHom κ u (X i)) ^ k).IsHomogeneous d := by
    rw [← hdegm, Finsupp.prod]
    induction m.support using Finset.induction_on with
    | empty => simpa using isHomogeneous_C (Fin 10) (1 : M)
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has]
      have ha : ((altPullHom κ u (X a)) ^ m a).IsHomogeneous (m a) := by
        simpa using (hlin a).pow (m a)
      exact ha.mul ih
  simpa [zero_add] using (isHomogeneous_C (Fin 10) (P.coeff m)).mul hprod

/-- **All-degree four-pullback gcd-1 proportionality lemma (§24 & §26)**:
for ANY nonzero homogeneous `F : MvPolynomial (Fin 6) M` of total degree `d`, if
`a : Fin 4 → MvPolynomial (Fin 10) M` are homogeneous of degree `d` and satisfy
`a u * altPullHom κ k F = a k * altPullHom κ u F` for all `u, k : Fin 4`, then
`∃ lam : M, ∀ u : Fin 4, a u = C lam * altPullHom κ u F`! -/
theorem proportional_of_four_pullback_cross {κ : M} (hκ : κ ≠ 0) {d : ℕ}
    {F : MvPolynomial (Fin 6) M} (hF_ne : F ≠ 0) (hF_hom : F.IsHomogeneous d)
    (a : Fin 4 → MvPolynomial (Fin 10) M) (ha_hom : ∀ u : Fin 4, (a u).IsHomogeneous d)
    (hcross : ∀ u k : Fin 4, a u * altPullHom κ k F = a k * altPullHom κ u F) :
    ∃ lam : M, ∀ u : Fin 4, a u = C lam * altPullHom κ u F := by
  -- Transport to `(P, Q, R, S; e₁₂..e₃₄)` coordinates via `coordFwd κ`!
  let F' : Fin 4 → MvPolynomial (Fin 10) M := fun u => rename (pullIdx u) F
  let a' : Fin 4 → MvPolynomial (Fin 10) M := fun u => coordFwd κ (a u)
  have hF'_eq : ∀ u, coordFwd κ (altPullHom κ u F) = F' u := fun u => coordFwd_altPullHom hκ u F
  have hF'_ne : ∀ u, F' u ≠ 0 := fun u hz =>
    hF_ne (rename_injective (pullIdx u) (pullIdx_injective u) (by simpa [F'] using hz))
  have hcross' : ∀ u k : Fin 4, a' u * F' k = a' k * F' u := fun u k => by
    have h := congrArg (coordFwd κ) (hcross u k)
    simpa only [map_mul, hF'_eq] using h
  -- Every variable `j : Fin 10` is absent from some `F' u`!
  have habsent : ∀ j : Fin 10, ∃ u : Fin 4, (F' u).degreeOf j = 0 := by
    have hnot_mem : ∀ (u : Fin 4) (j : Fin 10) (P : MvPolynomial (Fin 6) M),
        (∀ r : Fin 6, pullIdx u r ≠ j) → (rename (pullIdx u) P).degreeOf j = 0 := by
      intro u j P hj
      induction P using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq =>
        rw [map_add]
        exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le j _ _) (max_le (le_of_eq hp) (le_of_eq hq)))
      | mul_X p r hp =>
        rw [map_mul]
        refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le j _ _) ?_)
        rw [hp, zero_add, rename_X, degreeOf_X]; simp [(hj r).symm]
    intro j; fin_cases j
    · exact ⟨3, hnot_mem 3 0 F (by intro r; fin_cases r <;> decide)⟩
    · exact ⟨2, hnot_mem 2 1 F (by intro r; fin_cases r <;> decide)⟩
    · exact ⟨1, hnot_mem 1 2 F (by intro r; fin_cases r <;> decide)⟩
    · exact ⟨0, hnot_mem 0 3 F (by intro r; fin_cases r <;> decide)⟩
    · exact ⟨2, hnot_mem 2 4 F (by intro r; fin_cases r <;> decide)⟩
    · exact ⟨1, hnot_mem 1 5 F (by intro r; fin_cases r <;> decide)⟩
    · exact ⟨1, hnot_mem 1 6 F (by intro r; fin_cases r <;> decide)⟩
    · exact ⟨0, hnot_mem 0 7 F (by intro r; fin_cases r <;> decide)⟩
    · exact ⟨0, hnot_mem 0 8 F (by intro r; fin_cases r <;> decide)⟩
    · exact ⟨0, hnot_mem 0 9 F (by intro r; fin_cases r <;> decide)⟩
  -- Therefore NO prime divides all four `F' u`!
  have hno_common_prime : ∀ p : MvPolynomial (Fin 10) M, Prime p → ¬ (∀ u : Fin 4, p ∣ F' u) := by
    intro p hp hall
    have hdeg0 : ∀ j : Fin 10, p.degreeOf j = 0 := fun j => by
      obtain ⟨u, hu⟩ := habsent j
      obtain ⟨q, hq⟩ := hall u
      have hq_ne : q ≠ 0 := by intro hz; rw [hz, mul_zero] at hq; exact hF'_ne u hq
      have hmul := degreeOf_mul_eq (n := j) hp.ne_zero hq_ne
      rw [← hq, hu] at hmul; omega
    -- A nonzero polynomial with `degreeOf j = 0` for all `j` is a constant `C c` with `c ≠ 0`, hence a unit!
    have hp_const : p = C (p.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C]; simp only [Ne.symm hm, ↓reduceIte]
        by_contra hne
        have ⟨j, hj⟩ : ∃ j : Fin 10, m j ≠ 0 := by
          by_contra hall0; push Not at hall0; exact hm (Finsupp.ext hall0)
        have hle := le_degreeOf_of_mem_support j (mem_support_iff.mpr hne)
        rw [hdeg0 j] at hle; omega
    have hc_ne : p.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hp_const; exact hp.ne_zero hp_const
    exact hp.not_isUnit (by rw [hp_const]; exact (isUnit_iff_ne_zero.mpr hc_ne).map C)
  -- Helper: any nonzero polynomial of totalDegree 0 over a field is a unit!
  have hisUnit_of_tot0 : ∀ {P : MvPolynomial (Fin 10) M}, P ≠ 0 → P.totalDegree = 0 → IsUnit P := by
    intro P hP htot
    have hPc : P = C (P.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C]; simp only [Ne.symm hm, ↓reduceIte]
        by_contra hne
        have hle : m.degree ≤ P.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
        have ⟨j, hj⟩ : ∃ j : Fin 10, m j ≠ 0 := by
          by_contra hall0; push Not at hall0; exact hm (Finsupp.ext hall0)
        have hpos : 0 < m.degree := by
          have : m j ≤ ∑ i ∈ m.support, m i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
          change 0 < ∑ i ∈ m.support, m i; omega
        omega
    have hc_ne : P.coeff 0 ≠ 0 := fun h => hP (by rw [hPc, h, map_zero])
    rw [hPc]; exact (isUnit_iff_ne_zero.mpr hc_ne).map C
  -- In the UFD `MvPolynomial (Fin 10) M`, `F' 0 ∣ a' 0` by strong induction on `b.totalDegree`!
  have hdvd0 : F' 0 ∣ a' 0 := by
    have hind : ∀ (n : ℕ) (b x : MvPolynomial (Fin 10) M), b ≠ 0 → b.totalDegree ≤ n →
        (∀ k : Fin 4, b ∣ x * F' k) → b ∣ x := by
      intro n
      induction n with
      | zero =>
        intro b x hb hdeg _
        exact (hisUnit_of_tot0 hb (Nat.eq_zero_of_le_zero hdeg)).dvd
      | succ n ih =>
        intro b x hb hdeg hball
        by_cases hu : IsUnit b
        · exact hu.dvd
        obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hb
        have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
        have hk_ex : ∃ k : Fin 4, ¬ (p ∣ F' k) := by
          by_contra hall; push Not at hall; exact hno_common_prime p hp hall
        obtain ⟨k, hpk⟩ := hk_ex
        have hpx : p ∣ x := (hp.dvd_or_dvd (dvd_trans hp_dvd (hball k))).resolve_right hpk
        obtain ⟨b', hb'⟩ := hp_dvd
        obtain ⟨x', hx'⟩ := hpx
        have hb'_ne : b' ≠ 0 := fun hz => hb (by rw [hb', hz, mul_zero])
        have hp_pos : 1 ≤ p.totalDegree := by
          by_contra h0
          exact hp.not_isUnit (hisUnit_of_tot0 hp.ne_zero (by omega))
        have hdeg' : b'.totalDegree ≤ n := by
          have hsum := totalDegree_mul_eq_of_ne_zero hp.ne_zero hb'_ne
          rw [← hb'] at hsum; omega
        have hball' : ∀ m : Fin 4, b' ∣ x' * F' m := fun m => by
          obtain ⟨q, hq⟩ := hball m
          refine ⟨q, ?_⟩
          have hm : p * (x' * F' m - b' * q) = 0 := by
            rw [hb', hx'] at hq; linear_combination hq
          exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hp.ne_zero)
        obtain ⟨q, hq⟩ := ih b' x' hb'_ne hdeg' hball'
        exact ⟨q, by rw [hx', hb', hq]; ring⟩
    exact hind _ (F' 0) (a' 0) (hF'_ne 0) le_rfl (fun k => ⟨a' k, by rw [hcross' 0 k, mul_comm]⟩)
  -- Transport `F' 0 ∣ a' 0` back to original coordinates via `coordInv κ`!
  obtain ⟨q', hq'⟩ := hdvd0
  set q := coordInv κ q'
  have ha0_eq : a 0 = altPullHom κ 0 F * q := by
    have h1 := congrArg (coordInv κ) hq'
    rw [map_mul] at h1
    have hid : ∀ P : MvPolynomial (Fin 10) M, coordInv κ (coordFwd κ P) = P := fun P =>
      AlgHom.congr_fun (coordInv_comp_coordFwd hκ) P
    rw [show a' 0 = coordFwd κ (a 0) from rfl, ← hF'_eq 0, hid, hid] at h1
    exact h1
  -- Since `a 0` and `altPullHom κ 0 F` are both homogeneous of degree `d` and `altPullHom κ 0 F ≠ 0`, `q` is constant `C lam`!
  have hF0_ne : altPullHom κ 0 F ≠ 0 := fun hz =>
    hF'_ne 0 (by rw [← hF'_eq 0, hz, map_zero])
  have hF0_hom : (altPullHom κ 0 F).IsHomogeneous d := altPullHom_isHomogeneous 0 hF_hom
  have hq_const : q = C (q.coeff 0) := by
    by_cases hq0 : q = 0
    · rw [hq0]; simp
    · have htot_eq : (altPullHom κ 0 F).totalDegree = d := hF0_hom.totalDegree hF0_ne
      have ha0_tot : (a 0).totalDegree ≤ d := (ha_hom 0).totalDegree_le
      have hmul_tot := totalDegree_mul_eq_of_ne_zero hF0_ne hq0
      rw [← ha0_eq, htot_eq] at hmul_tot
      have hq_tot : q.totalDegree = 0 := by omega
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C]; simp only [Ne.symm hm, ↓reduceIte]
        by_contra hne0
        have hle : m.degree ≤ q.totalDegree := le_totalDegree (mem_support_iff.mpr hne0)
        rw [hq_tot] at hle
        have hm0 : m = 0 := by
          ext j
          have h1 : m j ≤ m.degree := by
            by_cases hmj : m j = 0
            · omega
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hmj)
          have : m j = 0 := by omega
          exact this
        exact hm hm0
  refine ⟨q.coeff 0, fun u => ?_⟩
  have hc := hcross u 0
  rw [ha0_eq, hq_const] at hc
  have hmul : (a u - C (q.coeff 0) * altPullHom κ u F) * altPullHom κ 0 F = 0 := by
    linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hF0_ne)

end PullbackGCD

/-! ## Section 4: Unconditional Proposition 24.1 (`C₂|_H = 0`) -/

set_option maxHeartbeats 600000 in
/-- **Proposition 24.1 (complete, unconditional)**:
in the alternating D1 residue (`G 3 = G 4 = G 5 = 0`), the restricted quadratic upper numerator
`C₂|_H` vanishes identically! Specifically, for all `i ∈ {0, 1, 2}` and `j ∈ {3, 4, 5}`,
`Q₀ i.succ j.succ = sgn_i * sgn_j * α₀` (where `sgn = ![1, -1, 1]`). -/
theorem affine_binary_alternating_C2_H_eq_zero [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {κ c : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R)
    (hL2 :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let y : L := algebraMap K L κ * p + algebraMap K L c
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      let G : Fin 6 → L := fun k =>
        -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
      G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a₄ : L := algebraMap K L κ * q + algebraMap K L c
    let μ := upperLevel7 p q y
    let α₀ := aeval μ (pderiv 0 (pivot7Free R))
    let Q₀ : Fin 7 → Fin 7 → L := fun i j =>
      aeval μ (pderiv i (pderiv j (const7Free R))) + a₄ * aeval μ (pderiv i (pderiv j (pivot7Free R)))
    let sgn : Fin 3 → L := ![1, -1, 1]
    ∀ (i j : Fin 3), Q₀ ⟨i.val + 1, by omega⟩ ⟨j.val + 4, by omega⟩ = sgn i * sgn j * α₀ := by
  intro L emb p q y a₄ μ α₀ Q₀ sgn
  set x : L := emb (X 0)
  set κL : L := algebraMap K L κ
  set a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  set G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  have hκL : κL ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective (algebraMap K L))
      (mem_nonZeroDivisors_of_ne_zero hκ)
  have : CharZero L := charZero_of_injective_algebraMap (RingHom.injective (algebraMap K L))
  have : Infinite L := Infinite.of_injective _ (Nat.cast_injective (R := L))
  obtain ⟨ha_ne, hsol, hgrad, hupA, hα₀, _, _, _, _⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  obtain ⟨hupB, _, _, _⟩ :=
    affine_binary_upper_identities hGood.1 hκ hL hdvdR hdvdL
  have hAlt := affine_binary_eq_alternating_of_level2_zero hGood hκ hL hdvdR hdvdL hL2
  have hC1 := affine_binary_alternating_C1_eq_zero hGood hκ hL hdvdR hdvdL hL2
  obtain ⟨hα1, hα2, hα3, hα4, hα5, hα6⟩ :=
    affine_binary_alternating_A1_eq_alpha0_H hGood hκ hL hdvdR hdvdL hL2
  obtain ⟨hbase, hpure, _⟩ :=
    affine_binary_alternating_C2_bilinear_H hGood hκ hL hdvdR hdvdL hL2
  change a ≠ 0 at ha_ne
  change aeval (lowerLevel7 x p q) (const7Free R) + y * a = 0 at hsol
  change ∀ k : Fin 6, aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) at hgrad
  change aeval (upperLevel7 p q y) (pivot7Free R) = 0 at hupA
  change α₀ ≠ 0 at hα₀
  change aeval (upperLevel7 p q y) (const7Free R) = 0 at hupB
  change G = ![κL, -κL, κL, 0, 0, 0] at hAlt
  change ∀ j : Fin 7, aeval μ (pderiv j (const7Free R)) + a₄ * aeval μ (pderiv j (pivot7Free R)) = 0 at hC1
  change aeval μ (pderiv 1 (pivot7Free R)) = 0 at hα1
  change aeval μ (pderiv 2 (pivot7Free R)) = 0 at hα2
  change aeval μ (pderiv 3 (pivot7Free R)) = 0 at hα3
  change aeval μ (pderiv 4 (pivot7Free R)) = -(α₀ / κL) at hα4
  change aeval μ (pderiv 5 (pivot7Free R)) = α₀ / κL at hα5
  change aeval μ (pderiv 6 (pivot7Free R)) = -(α₀ / κL) at hα6
  change (Q₀ 0 1 = -(κL * α₀) ∧ Q₀ 0 2 = κL * α₀ ∧ Q₀ 0 3 = -(κL * α₀) ∧
    Q₀ 0 4 = 0 ∧ Q₀ 0 5 = 0 ∧ Q₀ 0 6 = 0) at hbase
  change (Q₀ 1 2 = 0 ∧ Q₀ 1 3 = 0 ∧ Q₀ 2 3 = 0 ∧
    Q₀ 4 5 = 0 ∧ Q₀ 4 6 = 0 ∧ Q₀ 5 6 = 0) at hpure
  -- Define the reduced quadratic polynomial `F_C : MvPolynomial (Fin 6) L` of `2 * C₂|_H`
  let M_LR : Fin 3 → Fin 3 → L := fun i j =>
    Q₀ ⟨i.val + 1, by omega⟩ ⟨j.val + 4, by omega⟩ - sgn i * sgn j * α₀
  let F_C : MvPolynomial (Fin 6) L :=
    ∑ i : Fin 3, ∑ j : Fin 3,
      C (2 * M_LR i j) * X (⟨i.val, by omega⟩ : Fin 6) * X (⟨j.val + 3, by omega⟩ : Fin 6)
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, j₀, hne_ij⟩ := hnot
  have hMLR_ne : M_LR i₀ j₀ ≠ 0 := sub_ne_zero.mpr hne_ij
  -- `F_C ≠ 0` and `F_C.IsHomogeneous 2`
  have hFC_ne : F_C ≠ 0 := by
    intro h0
    let m₀ : Fin 6 →₀ ℕ :=
      Finsupp.single (⟨i₀.val, by omega⟩ : Fin 6) 1 + Finsupp.single (⟨j₀.val + 3, by omega⟩ : Fin 6) 1
    have hc := congrArg (fun P => P.coeff m₀) h0
    have hcoeff : F_C.coeff m₀ = 2 * M_LR i₀ j₀ := by
      dsimp only [F_C]
      simp only [coeff_sum, show ∀ (r : L) (a b : Fin 6),
        (C r * X a * X b : MvPolynomial (Fin 6) L) =
          monomial (Finsupp.single a 1 + Finsupp.single b 1) r from fun r a b => by
            rw [C_mul_X_eq_monomial, show (X b : MvPolynomial (Fin 6) L) = monomial (Finsupp.single b 1) 1 from rfl,
              monomial_mul_monomial, mul_one],
        coeff_monomial]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp [m₀]
        · intro j _ hj
          have hne : Finsupp.single (⟨i₀.val, by omega⟩ : Fin 6) 1 +
              Finsupp.single (⟨j.val + 3, by omega⟩ : Fin 6) 1 ≠ m₀ := by
            intro heq
            have h1 := congrArg (fun f : Fin 6 →₀ ℕ => f ⟨j.val + 3, by omega⟩) heq
            simp only [m₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
            have hne1 : (⟨i₀.val, by omega⟩ : Fin 6) ≠ ⟨j.val + 3, by omega⟩ := by
              intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
            have hne2 : (⟨j₀.val + 3, by omega⟩ : Fin 6) ≠ ⟨j.val + 3, by omega⟩ := by
              intro h; apply hj; ext; have h' := congrArg Fin.val h; dsimp at h'; omega
            rw [Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne2.symm] at h1
            omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : Finsupp.single (⟨i.val, by omega⟩ : Fin 6) 1 +
            Finsupp.single (⟨j.val + 3, by omega⟩ : Fin 6) 1 ≠ m₀ := by
          intro heq
          have h1 := congrArg (fun f : Fin 6 →₀ ℕ => f ⟨i.val, by omega⟩) heq
          simp only [m₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
          have hne1 : (⟨i₀.val, by omega⟩ : Fin 6) ≠ ⟨i.val, by omega⟩ := by
            intro h; apply hi; ext; have h' := congrArg Fin.val h; dsimp at h'; omega
          have hne2 : (⟨j₀.val + 3, by omega⟩ : Fin 6) ≠ ⟨i.val, by omega⟩ := by
            intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
          rw [Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne2.symm] at h1
          omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoeff, show (0 : MvPolynomial (Fin 6) L).coeff m₀ = 0 from rfl] at hc
    exact mul_ne_zero two_ne_zero hMLR_ne hc
  have hFC_hom : F_C.IsHomogeneous 2 := by
    refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
    have h1 := ((isHomogeneous_C (Fin 6) (2 * M_LR i j)).mul
      (isHomogeneous_X L (⟨i.val, by omega⟩ : Fin 6))).mul
      (isHomogeneous_X L (⟨j.val + 3, by omega⟩ : Fin 6))
    simpa using h1
  -- Show `eval w F_C = 2 * C₂(alternatingEmbedH κL w)` for all `w : Fin 6 → L`!
  have hQ₀_symm : ∀ r s : Fin 7, Q₀ r s = Q₀ s r := fun r s => by simp only [Q₀, pderiv_comm_fin r s]
  have hQ₀_diag : ∀ r : Fin 7, Q₀ r r = 0 := fun r => by
    have hBrr : pderiv r (pderiv r (const7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var r (degreeOf_const7Free_le_one hGood.1 r)).2.1
    have hArr : pderiv r (pderiv r (pivot7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var r (degreeOf_pivot7Free_le_one hGood.1 r)).2.1
    simp [Q₀, hBrr, hArr]
  have hFC_eval : ∀ w : Fin 6 → L,
      eval w F_C = 2 * ((polyJet₃L μ (alternatingEmbedH κL w) (const7Free R)).c2 +
        a₄ * (polyJet₃L μ (alternatingEmbedH κL w) (pivot7Free R)).c2) := fun w => by
    have hB2 := two_mul_polyJet₃L_c2 μ (alternatingEmbedH κL w) (const7Free R)
    have hA2 := two_mul_polyJet₃L_c2 μ (alternatingEmbedH κL w) (pivot7Free R)
    have hfull : 2 * ((polyJet₃L μ (alternatingEmbedH κL w) (const7Free R)).c2 +
        a₄ * (polyJet₃L μ (alternatingEmbedH κL w) (pivot7Free R)).c2) =
        ∑ r : Fin 7, ∑ s : Fin 7, alternatingEmbedH κL w r * alternatingEmbedH κL w s * Q₀ r s := by
      calc _ = 2 * (polyJet₃L μ (alternatingEmbedH κL w) (const7Free R)).c2 +
              a₄ * (2 * (polyJet₃L μ (alternatingEmbedH κL w) (pivot7Free R)).c2) := by ring
        _ = _ := by
          rw [hB2, hA2, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by dsimp only [Q₀]; ring
    rw [hfull]
    simp only [F_C, M_LR, sgn, map_add, map_mul, eval_C, eval_X, Fin.sum_univ_three,
      Fin.sum_univ_seven, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
      Fin.reduceFinMk, alternatingEmbedH,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hQ₀_diag 0, hQ₀_diag 1,
      hQ₀_diag 2, hQ₀_diag 3, hQ₀_diag 4, hQ₀_diag 5, hQ₀_diag 6, hbase.1, hbase.2.1, hbase.2.2.1,
      hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2, hpure.1, hpure.2.1, hpure.2.2.1,
      hpure.2.2.2.1, hpure.2.2.2.2.1, hpure.2.2.2.2.2, hQ₀_symm 1 0, hQ₀_symm 2 0, hQ₀_symm 3 0,
      hQ₀_symm 4 0, hQ₀_symm 5 0, hQ₀_symm 6 0, hQ₀_symm 2 1, hQ₀_symm 3 1, hQ₀_symm 3 2,
      hQ₀_symm 5 4, hQ₀_symm 6 4, hQ₀_symm 6 5, hQ₀_symm 4 1, hQ₀_symm 4 2, hQ₀_symm 4 3,
      hQ₀_symm 5 1, hQ₀_symm 5 2, hQ₀_symm 5 3, hQ₀_symm 6 1, hQ₀_symm 6 2, hQ₀_symm 6 3]
    have hinv : ∀ z : L, z / κL * (κL * α₀) = z * α₀ := fun z => by
      rw [← mul_assoc, div_mul_cancel₀ _ hκL]
    linear_combination (2 * (w 0 - w 1 + w 2)) * hinv (w 3 - w 4 + w 5)
  -- Build the four degree-2 homogeneous polynomials `aPoly u : MvPolynomial (Fin 10) L` for `2 * aQuad u`!
  let A2_mat : Fin 7 → Fin 7 → L := fun r s => aeval μ (pderiv r (pderiv s (pivot7Free R)))
  let A2_poly : MvPolynomial (Fin 6) L :=
    let cH : Fin 6 → L := ![0, 0, 0, κL⁻¹, -κL⁻¹, κL⁻¹]
    ∑ i : Fin 6, ∑ j : Fin 6,
      C (A2_mat i.succ j.succ + cH i * A2_mat 0 j.succ + cH j * A2_mat 0 i.succ) * X i * X j
  let N_mat : Fin 6 → Fin 6 → L := lowerQuadMat R x p q y G
  let lowPull : Fin 4 → Fin 6 → MvPolynomial (Fin 10) L
    | 0 => ![X 0, X 1, X 2, X 4, X 5, X 7]
    | 1 => ![X 0, X 1, X 3, X 4, X 6, X 8]
    | 2 => ![X 0, X 2, X 3, X 5, X 6, X 9]
    | 3 => ![X 1, X 2, X 3, X 7, X 8, X 9]
  let N_poly : Fin 4 → MvPolynomial (Fin 10) L := fun ℓ =>
    ∑ i : Fin 6, ∑ j : Fin 6, C (N_mat i j) * lowPull ℓ i * lowPull ℓ j
  let aPoly : Fin 4 → MvPolynomial (Fin 10) L := fun u =>
    altPullHom κL u A2_poly -
      C (α₀ / κL) * (N_poly (upLowerIdx u 0) - N_poly (upLowerIdx u 1) + N_poly (upLowerIdx u 2))
  -- Check `eval v (aPoly u) = 2 * aQuad u`!
  have hA2_diag : ∀ r : Fin 7, A2_mat r r = 0 := fun r => by
    have hArr : pderiv r (pderiv r (pivot7Free R)) = 0 :=
      pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var r (degreeOf_pivot7Free_le_one hGood.1 r)).2.1
    simp [A2_mat, hArr]
  have hA2_symm : ∀ r s : Fin 7, A2_mat r s = A2_mat s r := fun r s => by
    simp only [A2_mat, pderiv_comm_fin r s]
  have hA2_eval : ∀ w : Fin 6 → L,
      eval w A2_poly = 2 * (polyJet₃L μ (alternatingEmbedH κL w) (pivot7Free R)).c2 := fun w => by
    rw [two_mul_polyJet₃L_c2]
    let cH : Fin 6 → L := ![0, 0, 0, κL⁻¹, -κL⁻¹, κL⁻¹]
    have h0_eq : alternatingEmbedH κL w 0 = ∑ i : Fin 6, cH i * w i := by
      simp [alternatingEmbedH, cH, Fin.sum_univ_six, div_eq_inv_mul]; ring
    have hsucc : ∀ k : Fin 6, alternatingEmbedH κL w k.succ = w k := fun k => by fin_cases k <;> rfl
    symm
    rw [Fin.sum_univ_succ]
    conv_lhs => arg 1; rw [Fin.sum_univ_succ]
    conv_lhs => arg 2; arg 2; ext i; rw [Fin.sum_univ_succ]
    change (alternatingEmbedH κL w 0 * alternatingEmbedH κL w 0 * A2_mat 0 0 +
        ∑ j : Fin 6, alternatingEmbedH κL w 0 * alternatingEmbedH κL w j.succ * A2_mat 0 j.succ) +
      ∑ i : Fin 6, (alternatingEmbedH κL w i.succ * alternatingEmbedH κL w 0 * A2_mat i.succ 0 +
        ∑ j : Fin 6, alternatingEmbedH κL w i.succ * alternatingEmbedH κL w j.succ * A2_mat i.succ j.succ) = _
    simp only [hA2_diag 0, mul_zero, zero_add, hsucc, h0_eq]
    have hterm1 : ∑ j : Fin 6, (∑ i : Fin 6, cH i * w i) * w j * A2_mat 0 j.succ =
        ∑ i : Fin 6, ∑ j : Fin 6, w i * w j * (cH i * A2_mat 0 j.succ) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    have hterm2 : ∑ i : Fin 6, w i * (∑ j : Fin 6, cH j * w j) * A2_mat i.succ 0 =
        ∑ i : Fin 6, ∑ j : Fin 6, w i * w j * (cH j * A2_mat 0 i.succ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [hA2_symm i.succ 0]; ring
    conv_lhs => arg 1; rw [hterm1]
    conv_lhs => arg 2; rw [Finset.sum_add_distrib]; arg 1; rw [hterm2]
    simp only [A2_poly, map_sum, map_mul, eval_C, eval_X, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hN_eval : ∀ (ℓ : Fin 4) (v : Fin 10 → L),
      eval v (N_poly ℓ) = 2 * lowerQuad R x p q y G (fun r : Fin 6 => lowVec ℓ v r.succ) := fun ℓ v => by
    rw [two_mul_lowerQuad]
    simp only [N_poly, N_mat, map_sum, map_mul, eval_C]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hlp : ∀ r : Fin 6, eval v (lowPull ℓ r) = lowVec ℓ v r.succ := fun r => by
      fin_cases ℓ <;> fin_cases r <;> simp [lowPull, lowVec]
    rw [hlp i, hlp j]; ring
  -- Check `hA1_zero` for `cleared_cross_order4`
  have hA1_zero : ∀ (i : Fin 4) (v : Fin 10 → L),
      ∑ j : Fin 7, upperJetMap G i v j * aeval (upperLevel7 p q y) (pderiv j (pivot7Free R)) = 0 := fun i v => by
    rw [show upperLevel7 p q y = μ from rfl, hAlt, upperJetMap_alternating_eq_embedH hκL i v]
    simp only [Fin.sum_univ_seven, alternatingEmbedH, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hα1, hα2, hα3, hα4, hα5, hα6, mul_zero, add_zero]
    ring
  -- Check `aPoly u * altPullHom κL k F_C = aPoly k * altPullHom κL u F_C` via `cleared_cross_order4` + `MvPolynomial.funext`!
  have hcross_poly : ∀ u k : Fin 4,
      aPoly u * altPullHom κL k F_C = aPoly k * altPullHom κL u F_C := fun u k => by
    apply MvPolynomial.funext; intro v
    simp only [map_mul, eval_altPullHom, hFC_eval]
    have hc4 := cleared_cross_order4 (a₄ := a₄) hGood ha_ne hsol hgrad hupA hupB hC1 hA1_zero u k v
    dsimp only at hc4
    rw [show upperLevel7 p q y = μ from rfl] at hc4
    have h4mul := congrArg (fun z : L => 4 * z) hc4
    have ha_ev : ∀ i : Fin 4, eval v (aPoly i) =
        2 * ((polyJet₃L μ (upperJetMap G i v) (pivot7Free R)).c2 +
          ∑ j : Fin 3, lowerQuad R x p q y G (fun r : Fin 6 => lowVec (upLowerIdx i j) v r.succ) *
            aeval μ (pderiv ⟨j.val + 4, by omega⟩ (pivot7Free R))) := fun i => by
      simp only [aPoly, map_sub, map_add, map_mul, eval_C, eval_altPullHom, hA2_eval, hN_eval,
        Fin.sum_univ_three]
      change 2 * (polyJet₃L μ (alternatingEmbedH κL (fun r : Fin 6 => upperJetMap ![κL, -κL, κL, 0, 0, 0] i v r.succ))
          (pivot7Free R)).c2 - _ =
        2 * ((polyJet₃L μ (upperJetMap G i v) (pivot7Free R)).c2 +
          (lowerQuad R x p q y G _ * aeval μ (pderiv 4 (pivot7Free R)) +
           lowerQuad R x p q y G _ * aeval μ (pderiv 5 (pivot7Free R)) +
           lowerQuad R x p q y G _ * aeval μ (pderiv 6 (pivot7Free R))))
      rw [hAlt, ← upperJetMap_alternating_eq_embedH hκL i v, hα4, hα5, hα6]
      ring
    rw [ha_ev u, ha_ev k]
    rw [hAlt, ← upperJetMap_alternating_eq_embedH hκL u v, ← upperJetMap_alternating_eq_embedH hκL k v]
    rw [hAlt] at h4mul
    linear_combination -h4mul
  -- Check `(aPoly u).IsHomogeneous 2`
  have haPoly_hom : ∀ u : Fin 4, (aPoly u).IsHomogeneous 2 := fun u => by
    have hA2_hom : A2_poly.IsHomogeneous 2 := by
      refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
      have h0 : (C (A2_mat i.succ j.succ + (![0, 0, 0, κL⁻¹, -κL⁻¹, κL⁻¹] : Fin 6 → L) i * A2_mat 0 j.succ +
          (![0, 0, 0, κL⁻¹, -κL⁻¹, κL⁻¹] : Fin 6 → L) j * A2_mat 0 i.succ) : MvPolynomial (Fin 6) L).IsHomogeneous 0 :=
        isHomogeneous_C (Fin 6) _
      have h12 := (h0.mul (isHomogeneous_X L i)).mul (isHomogeneous_X L j)
      simpa using h12
    have hpull_hom : (altPullHom κL u A2_poly).IsHomogeneous 2 := altPullHom_isHomogeneous u hA2_hom
    have hN_hom : ∀ ℓ : Fin 4, (N_poly ℓ).IsHomogeneous 2 := fun ℓ => by
      refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
      have hl : ∀ r : Fin 6, (lowPull ℓ r).IsHomogeneous 1 := fun r => by
        fin_cases ℓ <;> fin_cases r <;> exact isHomogeneous_X L _
      have h0 : (C (N_mat i j) : MvPolynomial (Fin 10) L).IsHomogeneous 0 := isHomogeneous_C (Fin 10) _
      simpa using (h0.mul (hl i)).mul (hl j)
    have hsub : (C (α₀ / κL) * (N_poly (upLowerIdx u 0) - N_poly (upLowerIdx u 1) +
        N_poly (upLowerIdx u 2))).IsHomogeneous 2 := by
      simpa [zero_add] using (isHomogeneous_C (Fin 10) (α₀ / κL)).mul
        (((hN_hom _).sub (hN_hom _)).add (hN_hom _))
    exact hpull_hom.sub hsub
  -- Apply `proportional_of_four_pullback_cross`!
  obtain ⟨lam, hlam⟩ := proportional_of_four_pullback_cross hκL hFC_ne hFC_hom aPoly haPoly_hom hcross_poly
  -- Step 1: In cube 1 (`u = 1`), `X 5` is absent from `altPullHom κL 1 _` and from `N_poly 1, N_poly 3`,
  -- appearing ONLY in `N_poly 0` in slot 4! Hence `N_mat i 4 = 0` for all `i ∈ {0, 1, 2}`!
  have hpd_pull : ∀ (u : Fin 4) (vidx : Fin 10) (P : MvPolynomial (Fin 6) L),
      (∀ r : Fin 6, (altPullHom κL u (X r)).degreeOf vidx = 0) →
      pderiv vidx (altPullHom κL u P) = 0 := by
    intro u vidx P h0
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
    | mul_X p r hp =>
      rw [map_mul, pderiv_mul, hp, zero_mul, zero_add, pderiv_eq_zero_of_degreeOf_eq_zero (h0 r), mul_zero]
  have hpd_N_absent : ∀ (ℓ : Fin 4) (vidx : Fin 10),
      (∀ r : Fin 6, (lowPull ℓ r).degreeOf vidx = 0) → pderiv vidx (N_poly ℓ) = 0 := by
    intro ℓ vidx h0
    simp only [N_poly, map_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [pderiv_mul, pderiv_mul, pderiv_C, zero_mul, zero_add,
      pderiv_eq_zero_of_degreeOf_eq_zero (h0 i), pderiv_eq_zero_of_degreeOf_eq_zero (h0 j),
      mul_zero, zero_mul, mul_zero, add_zero]
  have hpd_N0 : ∀ (vidx : Fin 10) (slot : Fin 6),
      (∀ r : Fin 6, lowPull 0 r = X vidx ↔ r = slot) →
      (∀ r : Fin 6, r ≠ slot → (lowPull 0 r).degreeOf vidx = 0) →
      pderiv vidx (N_poly 0) = 2 * ∑ i : Fin 6, C (N_mat i slot) * lowPull 0 i := by
    intro vidx slot hiff h0
    simp only [N_poly, map_sum, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
    have hpd_lp : ∀ r : Fin 6, pderiv vidx (lowPull 0 r) = if r = slot then 1 else 0 := fun r => by
      by_cases hr : r = slot
      · subst hr; simp only [↓reduceIte, (hiff r).mpr rfl, pderiv_X_self]
      · simp only [hr, ↓reduceIte, pderiv_eq_zero_of_degreeOf_eq_zero (h0 r hr)]
    simp only [hpd_lp, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcomm : ∑ x : Fin 6, lowPull 0 x * C (N_mat slot x) =
        ∑ x : Fin 6, C (N_mat x slot) * lowPull 0 x :=
      Finset.sum_congr rfl fun x _ => by dsimp only [N_mat]; rw [mul_comm, lowerQuadMat_symm]
    rw [hcomm]; ring
  have hN_i4 : ∀ i : Fin 3, N_mat ⟨i.val, by omega⟩ 4 = 0 := by
    have h1 := congrArg (pderiv (5 : Fin 10)) (hlam 1)
    have hpu : ∀ r : Fin 6, (altPullHom κL 1 (X r)).degreeOf 5 = 0 := fun r => by
      fin_cases r <;> simp [altPullHom, degreeOf_X] <;>
        exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) (by
          rw [degreeOf_C, zero_add]
          refine le_trans (degreeOf_add_le _ _ _) (max_le (le_trans (degreeOf_sub_le _ _ _)
            (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))) (by simp [degreeOf_X]))))
    have hN1 : pderiv (5 : Fin 10) (N_poly 1) = 0 := hpd_N_absent 1 5 (fun r => by fin_cases r <;> simp [lowPull, degreeOf_X])
    have hN3 : pderiv (5 : Fin 10) (N_poly 3) = 0 := hpd_N_absent 3 5 (fun r => by fin_cases r <;> simp [lowPull, degreeOf_X])
    simp only [aPoly, upLowerIdx, map_sub, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C,
      mul_zero, add_zero, hpd_pull 1 5 _ hpu, hN1, hN3, sub_zero, zero_sub] at h1
    rw [hpd_N0 5 4 (fun r => by fin_cases r <;> simp [lowPull, X_inj])
      (fun r hr => by fin_cases r <;> first | exact absurd rfl hr | simp [lowPull, degreeOf_X])] at h1
    intro i
    have hev := congrArg (eval (Pi.single ⟨i.val, by omega⟩ (1 : L))) h1
    simp only [map_neg, map_mul, eval_C, map_ofNat, map_sum, map_zero] at hev
    have hsum : ∑ k : Fin 6, N_mat k 4 * eval (Pi.single ⟨i.val, by omega⟩ (1 : L)) (lowPull 0 k) =
        N_mat ⟨i.val, by omega⟩ 4 := by
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · fin_cases i <;> simp [lowPull]
      · intro k _ hk; fin_cases i <;> fin_cases k <;> first | exact absurd rfl hk | simp [lowPull]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hev
    have hfac : -(α₀ / κL) * 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hα₀ hκL)) two_ne_zero
    exact (mul_eq_zero.mp (by linear_combination hev : (-(α₀ / κL) * 2) * N_mat ⟨i.val, by omega⟩ 4 = 0)).resolve_left hfac
  have hN_i3 : ∀ i : Fin 3, N_mat ⟨i.val, by omega⟩ 3 = 0 := by
    have h1 := congrArg (pderiv (4 : Fin 10)) (hlam 2)
    have hpu : ∀ r : Fin 6, (altPullHom κL 2 (X r)).degreeOf 4 = 0 := fun r => by
      fin_cases r <;> simp [altPullHom, degreeOf_X] <;>
        exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) (by
          rw [degreeOf_C, zero_add]
          refine le_trans (degreeOf_add_le _ _ _) (max_le (le_trans (degreeOf_sub_le _ _ _)
            (max_le (by simp [degreeOf_X]) (by simp [degreeOf_X]))) (by simp [degreeOf_X]))))
    have hN2 : pderiv (4 : Fin 10) (N_poly 2) = 0 := hpd_N_absent 2 4 (fun r => by fin_cases r <;> simp [lowPull, degreeOf_X])
    have hN3 : pderiv (4 : Fin 10) (N_poly 3) = 0 := hpd_N_absent 3 4 (fun r => by fin_cases r <;> simp [lowPull, degreeOf_X])
    simp only [aPoly, upLowerIdx, map_sub, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C,
      mul_zero, add_zero, hpd_pull 2 4 _ hpu, hN2, hN3, sub_zero, zero_sub] at h1
    rw [hpd_N0 4 3 (fun r => by fin_cases r <;> simp [lowPull, X_inj])
      (fun r hr => by fin_cases r <;> first | exact absurd rfl hr | simp [lowPull, degreeOf_X])] at h1
    intro i
    have hev := congrArg (eval (Pi.single ⟨i.val, by omega⟩ (1 : L))) h1
    simp only [map_neg, map_mul, eval_C, map_ofNat, map_sum, map_zero] at hev
    have hsum : ∑ k : Fin 6, N_mat k 3 * eval (Pi.single ⟨i.val, by omega⟩ (1 : L)) (lowPull 0 k) =
        N_mat ⟨i.val, by omega⟩ 3 := by
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · fin_cases i <;> simp [lowPull]
      · intro k _ hk; fin_cases i <;> fin_cases k <;> first | exact absurd rfl hk | simp [lowPull]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hev
    have hfac : -(α₀ / κL) * 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hα₀ hκL)) two_ne_zero
    exact (mul_eq_zero.mp (by linear_combination hev : (-(α₀ / κL) * 2) * N_mat ⟨i.val, by omega⟩ 3 = 0)).resolve_left hfac
  -- Step 2: Uniform pair translation `N_mat i 3 + N_mat i 4 + N_mat i 5 = 0` removes slot 5 too!
  have hN_i5 : ∀ i : Fin 3, N_mat ⟨i.val, by omega⟩ 5 = 0 := by
    intro i
    let g_i : K := if i = 1 then -κ else κ
    have hGi : G ⟨i.val, by omega⟩ = algebraMap K L g_i := by
      fin_cases i <;> simp [g_i, hAlt, κL]
    have hG3 : G 3 = 0 := by rw [hAlt]; rfl
    have hG4 : G 4 = 0 := by rw [hAlt]; rfl
    have hG5 : G 5 = 0 := by rw [hAlt]; rfl
    -- Polynomial identity `P_i = rename levelMap7 (∂_{i+1} B) + (C κ * X 1 + C c) * rename levelMap7 (∂_{i+1} A) + C g_i * rename levelMap7 A = 0`
    set P_i : MvPolynomial (Fin 4) K :=
      rename levelMap7 (pderiv ⟨i.val + 1, by omega⟩ (const7Free R)) +
        (C κ * X 1 + C c) * rename levelMap7 (pderiv ⟨i.val + 1, by omega⟩ (pivot7Free R)) +
        C g_i * rename levelMap7 (pivot7Free R)
    have hcomp_low : (![x, p, q, 0] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 x p q := by
      funext r; fin_cases r <;> rfl
    have hren3 : ∀ Q : MvPolynomial (Fin 7) K, (rename levelMap7 Q).degreeOf 3 = 0 := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C r => simp
      | add f g hf hg => rw [map_add]; exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq hf) (le_of_eq hg)))
      | mul_X f r hf => rw [map_mul]; refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) ?_); rw [hf, zero_add, rename_X, degreeOf_X]; fin_cases r <;> simp [levelMap7]
    have hPi_d3 : P_i.degreeOf 3 = 0 := by
      refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_))
      · refine le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq (hren3 _)) ?_)
        refine le_trans (degreeOf_mul_le _ _ _) ?_
        rw [hren3, add_zero]
        refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by rw [degreeOf_C]))
        refine le_trans (degreeOf_mul_le _ _ _) ?_
        rw [degreeOf_C, zero_add, degreeOf_X]; simp
      · refine le_trans (degreeOf_mul_le _ _ _) ?_
        rw [degreeOf_C, zero_add, hren3]
    have hPi_zero : P_i = 0 := by
      let proj : Fin 4 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 2, 0]
      have hP_eq : P_i = rename (Fin.castSucc : Fin 3 → Fin 4) (aeval proj P_i) := by
        rw [rename_eq_aeval_X, aeval_comp_aeval]
        conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hPi_d3]
        congr 2; funext r; fin_cases r <;> simp [proj]
      have hev : aeval (![x, p, q, 0] : Fin 4 → L) P_i = 0 := by
        simp only [P_i, map_add, map_mul, aeval_C, aeval_X, aeval_rename, hcomp_low]
        rw [show (![x, p, q, 0] : Fin 4 → L) 1 = p from rfl]
        have hg := hgrad ⟨i.val, by omega⟩
        rw [hGi] at hg
        change aeval (lowerLevel7 x p q) (pderiv ⟨i.val + 1, by omega⟩ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv ⟨i.val + 1, by omega⟩ (pivot7Free R)) =
          -(a * algebraMap K L g_i) at hg
        linear_combination hg
      rw [hP_eq, aeval_rename] at hev
      have hvec : (![x, p, q, 0] : Fin 4 → L) ∘ Fin.castSucc = fun r : Fin 3 => emb (X r) := by
        funext r; fin_cases r <;> rfl
      rw [hvec, aeval_levelField_X] at hev
      have hproj0 : aeval proj P_i = 0 :=
        IsFractionRing.injective (MvPolynomial (Fin 3) K) L (by rwa [map_zero])
      rw [hP_eq, hproj0, map_zero]
    have h2 := congrArg (aeval (![x, p, q, 0] : Fin 4 → L)) (congrArg (pderiv (2 : Fin 4)) hPi_zero)
    have hX1 : pderiv (2 : Fin 4) (X 1 : MvPolynomial (Fin 4) K) = 0 := by simp
    simp only [P_i, map_add, Derivation.leibniz, smul_eq_mul, map_zero, pderiv_2_rename_levelMap7,
      pderiv_C, hX1, mul_zero, add_zero] at h2
    simp only [map_add, map_mul, aeval_C, aeval_X, aeval_rename, hcomp_low] at h2
    rw [show (![x, p, q, 0] : Fin 4 → L) 1 = p from rfl] at h2
    have hsum : N_mat ⟨i.val, by omega⟩ 3 + N_mat ⟨i.val, by omega⟩ 4 + N_mat ⟨i.val, by omega⟩ 5 = 0 := by
      dsimp only [N_mat, lowerQuadMat]
      rw [hG3, hG4, hG5, hGi]
      have hs3 : (3 : Fin 6).succ = 4 := rfl
      have hs4 : (4 : Fin 6).succ = 5 := rfl
      have hs5 : (5 : Fin 6).succ = 6 := rfl
      simp only [zero_mul, add_zero, Fin.succ_mk, hs3, hs4, hs5]
      rw [← add_div, ← add_div, div_eq_zero_iff]
      left
      simp only [pderiv_comm_fin (⟨i.val + 1, by omega⟩ : Fin 7)]
      dsimp only [y, κL]
      linear_combination -h2
    linear_combination hsum - hN_i3 i - hN_i4 i
  -- Step 3: `N_mat i₀ (j₀ + 3) = 0` gives a polynomial identity `Q_{i₀, j₀} = 0`,
  -- whose evaluation at `![p, q, y, 0]` forces `M_LR i₀ j₀ = 0`, contradicting `hMLR_ne`!
  have hN_ij : N_mat ⟨i₀.val, by omega⟩ ⟨j₀.val + 3, by omega⟩ = 0 := by
    fin_cases j₀
    · exact hN_i3 i₀
    · exact hN_i4 i₀
    · exact hN_i5 i₀
  let g_i0 : K := if i₀ = 1 then -κ else κ
  have hGi0 : G ⟨i₀.val, by omega⟩ = algebraMap K L g_i0 := by
    fin_cases i₀ <;> simp [g_i0, hAlt, κL]
  have hGj0 : G ⟨j₀.val + 3, by omega⟩ = 0 := by
    fin_cases j₀ <;> rw [hAlt] <;> rfl
  have hnum0 : aeval (lowerLevel7 x p q) (pderiv ⟨i₀.val + 1, by omega⟩ (pderiv ⟨j₀.val + 4, by omega⟩ (const7Free R))) +
      y * aeval (lowerLevel7 x p q) (pderiv ⟨i₀.val + 1, by omega⟩ (pderiv ⟨j₀.val + 4, by omega⟩ (pivot7Free R))) +
      algebraMap K L g_i0 * aeval (lowerLevel7 x p q) (pderiv ⟨j₀.val + 4, by omega⟩ (pivot7Free R)) = 0 := by
    dsimp only [N_mat, lowerQuadMat] at hN_ij
    rw [hGi0, hGj0, zero_mul, add_zero, div_eq_zero_iff] at hN_ij
    exact neg_eq_zero.mp (hN_ij.resolve_right ha_ne)
  -- Lift `hnum0` to a polynomial identity `Q_ij = 0` in `MvPolynomial (Fin 4) K` and evaluate at `![p, q, y, 0]`!
  set Q_ij : MvPolynomial (Fin 4) K :=
    rename levelMap7 (pderiv ⟨i₀.val + 1, by omega⟩ (pderiv ⟨j₀.val + 4, by omega⟩ (const7Free R))) +
      (C κ * X 1 + C c) * rename levelMap7 (pderiv ⟨i₀.val + 1, by omega⟩ (pderiv ⟨j₀.val + 4, by omega⟩ (pivot7Free R))) +
      C g_i0 * rename levelMap7 (pderiv ⟨j₀.val + 4, by omega⟩ (pivot7Free R))
  have hcomp_low : (![x, p, q, 0] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 x p q := by
    funext r; fin_cases r <;> rfl
  have hcomp_up : (![p, q, y, 0] : Fin 4 → L) ∘ levelMap7 = μ := by
    funext r; fin_cases r <;> rfl
  have hren3 : ∀ Q : MvPolynomial (Fin 7) K, (rename levelMap7 Q).degreeOf 3 = 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add f g hf hg => rw [map_add]; exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq hf) (le_of_eq hg)))
    | mul_X f r hf => rw [map_mul]; refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) ?_); rw [hf, zero_add, rename_X, degreeOf_X]; fin_cases r <;> simp [levelMap7]
  have hQij_d3 : Q_ij.degreeOf 3 = 0 := by
    refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_))
    · refine le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq (hren3 _)) ?_)
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [hren3, add_zero]
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by rw [degreeOf_C]))
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, degreeOf_X]; simp
    · refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, hren3]
  have hQij_zero : Q_ij = 0 := by
    let proj : Fin 4 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 2, 0]
    have hP_eq : Q_ij = rename (Fin.castSucc : Fin 3 → Fin 4) (aeval proj Q_ij) := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hQij_d3]
      congr 2; funext r; fin_cases r <;> simp [proj]
    have hev : aeval (![x, p, q, 0] : Fin 4 → L) Q_ij = 0 := by
      simp only [Q_ij, map_add, map_mul, aeval_C, aeval_X, aeval_rename, hcomp_low]
      rw [show (![x, p, q, 0] : Fin 4 → L) 1 = p from rfl]
      linear_combination hnum0
    rw [hP_eq, aeval_rename] at hev
    have hvec : (![x, p, q, 0] : Fin 4 → L) ∘ Fin.castSucc = fun r : Fin 3 => emb (X r) := by
      funext r; fin_cases r <;> rfl
    rw [hvec, aeval_levelField_X] at hev
    have hproj0 : aeval proj Q_ij = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) L (by rwa [map_zero])
    rw [hP_eq, hproj0, map_zero]
  have hup_ev := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) hQij_zero
  simp only [Q_ij, map_add, map_mul, map_zero, aeval_C, aeval_X, aeval_rename, hcomp_up] at hup_ev
  rw [show (![p, q, y, 0] : Fin 4 → L) 1 = q from rfl] at hup_ev
  have hprod_eq : algebraMap K L g_i0 * aeval μ (pderiv ⟨j₀.val + 4, by omega⟩ (pivot7Free R)) =
      -(sgn i₀ * sgn j₀ * α₀) := by
    have hgi : algebraMap K L g_i0 = sgn i₀ * κL := by
      fin_cases i₀ <;> (simp [g_i0, sgn, κL]; try ring)
    have hαj : aeval μ (pderiv ⟨j₀.val + 4, by omega⟩ (pivot7Free R)) = -(sgn j₀ * (α₀ / κL)) := by
      fin_cases j₀
      · simpa [sgn] using hα4
      · simp [sgn, hα5]
      · simpa [sgn] using hα6
    rw [hgi, hαj]
    have : κL * (α₀ / κL) = α₀ := mul_div_cancel₀ _ hκL
    linear_combination -(sgn i₀ * sgn j₀) * this
  apply hMLR_ne
  dsimp only [M_LR, Q₀, a₄]
  linear_combination hup_ev - hprod_eq

end IntegrableSystems.CubeType.O2ResidualD1ReductionAlignedHigher
