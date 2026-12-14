module

public import IntegrableSystems.Classification.CubeTypeO2ResidualD1ReductionExit

/-!
# Higher-Order Taylor Reductions for Affine-Binary D1 (`docs/conjectures/o2-rds-astra.md` §§21.2–21.4)

This module discharges the concrete §21.2 and §21.4 obligations of
`D1BinaryAffineToAlternatingJet` unconditionally for actual `GoodRule R` using an order-3
truncated jet ring `Jet3 L ≅ L[ε]/(ε⁴)` lifted to `Localization.Away h`:

1. **`Jet3 L` and order-2/order-3 cleared GA identities (`cleared_cross_order2`, `cleared_cross_order3`):**
   - `Jet3 L` (`L × L × L × L` with truncated polynomial multiplication mod `ε⁴`), `polyJet₃L`,
     `locJet₃L` via `IsLocalization.Away.lift`, and projection `toDual : Jet3 L →ₐ[K] DualNumber L`
     reusing `locJet₁L_snd_upNum_X`.
   - Vanishing-gradient quadratic composition: when `aeval μ P = 0` and `∀ i, aeval μ (pderiv i P) = 0`,
     `(aeval U P).c2` depends ONLY on `(U i).c1` (no nonlinear input corrections!).
   - Order-2 and order-3 cleared GA identities for `C = B + a₄ A` at a singular upper point `μ`.

2. **Unconditional affine-binary upper-surface quadratic base identity (`affine_binary_quadBase_sum`):**
   - For any affine-binary D1 `PolyMA R`, the mixed base/singleton second-order coefficients of
     `C = B + (κ q + c) A` at `μ = upperLevel7 p q (κ p + c)` satisfy
     `∑_{m=1}^3 B_{C₂}(e₀, e_m) = -κ * α₀ ≠ 0`.

3. **Unconditional §21.2 (`affine_binary_pure_level1_nondominant`):**
   - For any affine-binary D1 `GoodRule R` whose generic lower level gradient has zero level-two part
     (`G 3 = G 4 = G 5 = 0`), NO first upper map is dominant:
     `G` must be one of `κ e₁`, `κ e₂`, `κ e₃`, or `κ(1, -1, 1; 0, 0, 0)`.

4. **Unconditional §21.4 (`affine_binary_singleton_jet_false` & `affine_binary_eq_alternating_of_level2_zero`):**
   - Excludes all three singleton jets `κ e₁`, `κ e₂`, `κ e₃` for any actual affine-binary D1
     `GoodRule R`!
   - Combined with §21.1 (`affine_binary_level2_zero_of_prime_list`), forces the generic lower level
     gradient of any affine-binary D1 `GoodRule R` (under Theorem 99.5's D1 prime list) to be
     uniquely the alternating jet **`G = ![κ, -κ, κ, 0, 0, 0]`**!

Not claimed here: Theorem 99.5's D1 prime list or §§23–26 higher-order Taylor reductions from
`G = ![κ, -κ, κ, 0, 0, 0]` to `AlternatingD1AlignedJet`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace IntegrableSystems.CubeType.O2ResidualD1Reduction

open Function Finset MvPolynomial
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

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-! ## Section 1: Order-3 truncated jet ring `Jet3 L ≅ L[ε]/(ε⁴)` -/

/-- Order-3 truncated jet ring `L[ε]/(ε⁴)`. -/
@[ext]
structure Jet3 (L : Type*) where
  c0 : L
  c1 : L
  c2 : L
  c3 : L

namespace Jet3

instance : Zero (Jet3 L) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Jet3 L) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Jet3 L) := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Neg (Jet3 L) := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
instance : Sub (Jet3 L) := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
instance : Mul (Jet3 L) := ⟨fun x y =>
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩⟩

@[simp] lemma zero_c0 : (0 : Jet3 L).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Jet3 L).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Jet3 L).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : Jet3 L).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : Jet3 L).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Jet3 L).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Jet3 L).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : Jet3 L).c3 = 0 := rfl
@[simp] lemma add_c0 (x y : Jet3 L) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : Jet3 L) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : Jet3 L) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : Jet3 L) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 (x : Jet3 L) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : Jet3 L) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : Jet3 L) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : Jet3 L) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 (x y : Jet3 L) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : Jet3 L) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : Jet3 L) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : Jet3 L) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] lemma mul_c0 (x y : Jet3 L) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] lemma mul_c1 (x y : Jet3 L) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] lemma mul_c2 (x y : Jet3 L) : (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl
@[simp] lemma mul_c3 (x y : Jet3 L) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 := rfl

instance : CommRing (Jet3 L) where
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

/-- Constant embedding `L →+* Jet3 L`. -/
def ofScalar : L →+* Jet3 L where
  toFun r := ⟨r, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance : Algebra L (Jet3 L) := RingHom.toAlgebra ofScalar

instance : Algebra K (Jet3 L) := RingHom.toAlgebra (ofScalar.comp (algebraMap K L))

@[simp] lemma algebraMap_K_c0 (r : K) : (algebraMap K (Jet3 L) r).c0 = algebraMap K L r := rfl
@[simp] lemma algebraMap_K_c1 (r : K) : (algebraMap K (Jet3 L) r).c1 = 0 := rfl
@[simp] lemma algebraMap_K_c2 (r : K) : (algebraMap K (Jet3 L) r).c2 = 0 := rfl
@[simp] lemma algebraMap_K_c3 (r : K) : (algebraMap K (Jet3 L) r).c3 = 0 := rfl

/-- Projection `Jet3 L →+* DualNumber L` keeping the 0th and 1st order terms. -/
def toDual : Jet3 L →+* DualNumber L where
  toFun x := TrivSqZeroExt.inl x.c0 + TrivSqZeroExt.inr x.c1
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

/-- Every element of `Jet3 L` with nonzero constant term is a unit. -/
theorem isUnit_of_c0_ne_zero {x : Jet3 L} (hx : x.c0 ≠ 0) : IsUnit x := by
  let inv : Jet3 L :=
    ⟨x.c0⁻¹,
     -x.c1 * x.c0⁻¹ ^ 2,
     (x.c1 ^ 2 - x.c0 * x.c2) * x.c0⁻¹ ^ 3,
     (2 * x.c0 * x.c1 * x.c2 - x.c1 ^ 3 - x.c0 ^ 2 * x.c3) * x.c0⁻¹ ^ 4⟩
  refine isUnit_iff_exists_inv.mpr ⟨inv, ?_⟩
  ext <;> simp [inv] <;> field_simp [hx] <;> ring

end Jet3

/-- Order-3 polynomial jet homomorphism at `w₀` in direction `v`. -/
def polyJet₃L {m : ℕ} (w₀ v : Fin m → L) : MvPolynomial (Fin m) K →ₐ[K] Jet3 L :=
  aeval (fun j => (⟨w₀ j, v j, 0, 0⟩ : Jet3 L))

/-- `Jet3.toDual ∘ polyJet₃L = polyJet₁L`. -/
theorem toDual_polyJet₃L {m : ℕ} (w₀ v : Fin m → L) (P : MvPolynomial (Fin m) K) :
    Jet3.toDual (polyJet₃L w₀ v P) = polyJet₁L w₀ v P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [show polyJet₃L w₀ v (C r) = algebraMap K (Jet3 L) r by simp [polyJet₃L]]
    ext <;> simp [polyJet₁L, Jet3.toDual]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    ext <;> simp [polyJet₃L, polyJet₁L, Jet3.toDual]

theorem polyJet₃L_c0 {m : ℕ} (w₀ v : Fin m → L) (P : MvPolynomial (Fin m) K) :
    (polyJet₃L w₀ v P).c0 = aeval w₀ P := by
  have := congrArg TrivSqZeroExt.fst (toDual_polyJet₃L w₀ v P)
  simpa [Jet3.toDual, polyJet₁L_fst] using this

theorem polyJet₃L_c1 {m : ℕ} (w₀ v : Fin m → L) (P : MvPolynomial (Fin m) K) :
    (polyJet₃L w₀ v P).c1 = ∑ j : Fin m, v j * aeval w₀ (pderiv j P) := by
  have := congrArg TrivSqZeroExt.snd (toDual_polyJet₃L w₀ v P)
  simpa [Jet3.toDual, polyJet₁L_snd] using this

/-- Order-3 localized jet homomorphism `Localization.Away h →+* Jet3 L`. -/
def locJet₃L {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → L)
    (hh : aeval w₀ h ≠ 0) : Localization.Away h →+* Jet3 L :=
  IsLocalization.Away.lift h (g := (polyJet₃L w₀ v).toRingHom)
    (Jet3.isUnit_of_c0_ne_zero (by change (polyJet₃L w₀ v h).c0 ≠ 0; rw [polyJet₃L_c0]; exact hh))

theorem locJet₃L_algebraMap {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → L)
    (hh : aeval w₀ h ≠ 0) (P : MvPolynomial (Fin m) K) :
    locJet₃L w₀ v hh (algebraMap (MvPolynomial (Fin m) K) (Localization.Away h) P) =
      polyJet₃L w₀ v P := by
  simp [locJet₃L]

/-- `Jet3.toDual ∘ locJet₃L = locJet₁L`. -/
theorem toDual_locJet₃L {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → L)
    (hh : aeval w₀ h ≠ 0) (x : Localization.Away h) :
    Jet3.toDual (locJet₃L w₀ v hh x) = locJet₁L w₀ v hh x := by
  have hcomp : Jet3.toDual.comp (locJet₃L w₀ v hh) = locJet₁L w₀ v hh := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    apply RingHom.ext
    intro P
    simp only [RingHom.comp_apply, locJet₃L_algebraMap, locJet₁L_algebraMap, toDual_polyJet₃L]
  exact congrFun (congrArg DFunLike.coe hcomp) x

theorem locJet₃L_c0 {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → L)
    (hh : aeval w₀ h ≠ 0) (x : Localization.Away h) :
    (locJet₃L w₀ v hh x).c0 = locEvalL w₀ hh x := by
  have := congrArg TrivSqZeroExt.fst (toDual_locJet₃L w₀ v hh x)
  simpa [Jet3.toDual, locJet₁L_fst] using this

theorem locJet₃L_c1 {m : ℕ} {h : MvPolynomial (Fin m) K} (w₀ v : Fin m → L)
    (hh : aeval w₀ h ≠ 0) (x : Localization.Away h) :
    (locJet₃L w₀ v hh x).c1 = (locJet₁L w₀ v hh x).snd := by
  have := congrArg TrivSqZeroExt.snd (toDual_locJet₃L w₀ v hh x)
  simpa [Jet3.toDual] using this

/-- Composition of `aeval` on `Jet3 L` when `P` is evaluated at `U : Fin n → Jet3 L`:
- `.c0` is `aeval (fun i => (U i).c0) P`
- `.c1` is `∑ i, (U i).c1 * aeval (fun j => (U j).c0) (pderiv i P)`
- `.c2` is `(polyJet₃L (fun i => (U i).c0) (fun i => (U i).c1) P).c2 + ∑ i, (U i).c2 * aeval (fun j => (U j).c0) (pderiv i P)`!
In particular, when `∀ i, aeval μ (pderiv i P) = 0`, NO nonlinear `(U i).c2` correction enters `.c2`! -/
theorem aeval_jet3_c0_c1_c2 {n : ℕ} (U : Fin n → Jet3 L) (P : MvPolynomial (Fin n) K) :
    let μ := fun i => (U i).c0
    let V := fun i => (U i).c1
    (aeval U P).c0 = aeval μ P ∧
    (aeval U P).c1 = ∑ i : Fin n, V i * aeval μ (pderiv i P) ∧
    (aeval U P).c2 = (polyJet₃L μ V P).c2 + ∑ i : Fin n, (U i).c2 * aeval μ (pderiv i P) := by
  intro μ V
  induction P using MvPolynomial.induction_on with
  | C r => simp [polyJet₃L]
  | add p q hp hq =>
    rcases hp with ⟨hp0, hp1, hp2⟩
    rcases hq with ⟨hq0, hq1, hq2⟩
    refine ⟨by simp [map_add, hp0, hq0], ?_, ?_⟩
    · simp only [map_add, Jet3.add_c1, hp1, hq1, mul_add, Finset.sum_add_distrib]
    · simp only [map_add, Jet3.add_c2, hp2, hq2, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p k hp =>
    rcases hp with ⟨hp0, hp1, hp2⟩
    have hX_pd : ∀ i : Fin n,
        aeval μ (pderiv i (X k : MvPolynomial (Fin n) K)) = if i = k then (1 : L) else 0 := fun i => by
      rw [pderiv_X]; by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    have hsum1 : ∑ i : Fin n, V i * aeval μ (pderiv i (p * X k)) =
        (∑ i : Fin n, V i * aeval μ (pderiv i p)) * μ k + aeval μ p * V k := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, hX_pd, mul_ite,
        mul_one, mul_zero, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · ring
    have hsum2 : ∑ i : Fin n, (U i).c2 * aeval μ (pderiv i (p * X k)) =
        (∑ i : Fin n, (U i).c2 * aeval μ (pderiv i p)) * μ k + aeval μ p * (U k).c2 := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, hX_pd, mul_ite,
        mul_one, mul_zero, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · ring
    refine ⟨by simp [map_mul, hp0, μ], ?_, ?_⟩
    · rw [map_mul, aeval_X, Jet3.mul_c1, hp0, hp1, hsum1]; ring
    · rw [map_mul, aeval_X, Jet3.mul_c2, hp0, hp1, hp2, hsum2,
        map_mul, polyJet₃L, aeval_X, Jet3.mul_c2]
      change aeval μ p * (U k).c2 + (∑ i, V i * aeval μ (pderiv i p)) * V k +
          ((polyJet₃L μ V p).c2 + ∑ i, (U i).c2 * aeval μ (pderiv i p)) * μ k =
        (polyJet₃L μ V p).c0 * 0 + (polyJet₃L μ V p).c1 * V k + (polyJet₃L μ V p).c2 * μ k +
          ((∑ i, (U i).c2 * aeval μ (pderiv i p)) * μ k + aeval μ p * (U k).c2)
      rw [polyJet₃L_c0, polyJet₃L_c1]; ring

/-- Explicit formula for `(polyJet₃L μ v P).c2` on a sum of two basis vectors `e_a + e_b` (`a ≠ b`)
when `P` is multiaffine (`∀ i, P.degreeOf i ≤ 1`):
`(polyJet₃L μ (Pi.single a 1 + Pi.single b 1) P).c2 = aeval μ (pderiv a (pderiv b P))`
and `(polyJet₃L μ (Pi.single a 1) P).c2 = 0`! -/
theorem polyJet₃L_c2_single_eq_zero {n : ℕ} (μ : Fin n → L) (a : Fin n)
    {P : MvPolynomial (Fin n) K} (hd : P.degreeOf a ≤ 1) :
    (polyJet₃L μ (Pi.single a 1) P).c2 = 0 := by
  obtain ⟨hdec, hA0, hB0⟩ := affine_decomp_var a hd
  have hconst : ∀ Q : MvPolynomial (Fin n) K, Q.degreeOf a = 0 →
      polyJet₃L μ (Pi.single a 1) Q = Jet3.ofScalar (aeval μ Q) := by
    intro Q hQ0
    have hQeq := aeval_update_zero_of_degreeOf_eq_zero hQ0
    rw [← hQeq]
    have hcomp : ∀ R : MvPolynomial (Fin n) K,
        polyJet₃L μ (Pi.single a 1) (aeval (update (X : Fin n → MvPolynomial (Fin n) K) a 0) R) =
          Jet3.ofScalar (aeval μ (aeval (update (X : Fin n → MvPolynomial (Fin n) K) a 0) R)) := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C r => ext <;> simp [polyJet₃L, Jet3.ofScalar]
      | add f g hf hg => simp only [map_add, hf, hg]
      | mul_X f k hf =>
        rw [map_mul, map_mul, map_mul, map_mul, aeval_X, hf]
        by_cases hka : k = a
        · subst hka; simp
        · rw [update_of_ne hka]
          ext <;> simp [polyJet₃L, Jet3.ofScalar, Pi.single_eq_of_ne hka]
    exact hcomp Q
  have hpoly : polyJet₃L μ (Pi.single a 1) P =
      polyJet₃L μ (Pi.single a 1) (X a : MvPolynomial (Fin n) K) * Jet3.ofScalar (aeval μ (pderiv a P)) +
        Jet3.ofScalar (aeval μ (aeval (update (X : Fin n → MvPolynomial (Fin n) K) a 0) P)) := by
    conv_lhs => rw [hdec]
    rw [map_add, map_mul, hconst _ hA0, hconst _ hB0]
  rw [hpoly, show polyJet₃L μ (Pi.single a 1) (X a : MvPolynomial (Fin n) K) = ⟨μ a, 1, 0, 0⟩ by
    simp [polyJet₃L]]
  simp only [Jet3.add_c2, Jet3.mul_c2, Jet3.ofScalar, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, mul_zero, zero_mul, add_zero]

/-- Universal formula for `2 * (polyJet₃L μ v P).c2`: equals the Hessian quadratic form
`∑ i, ∑ j, v i * v j * aeval μ (pderiv i (pderiv j P))`. -/
theorem two_mul_polyJet₃L_c2 {n : ℕ} (μ v : Fin n → L) (P : MvPolynomial (Fin n) K) :
    2 * (polyJet₃L μ v P).c2 =
      ∑ i : Fin n, ∑ j : Fin n, v i * v j * aeval μ (pderiv i (pderiv j P)) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [polyJet₃L]
  | add p q hp hq =>
    simp only [map_add, Jet3.add_c2, mul_add, hp, hq, ← Finset.sum_add_distrib]
  | mul_X p k hp =>
    have hX_pd : ∀ i : Fin n,
        aeval μ (pderiv i (X k : MvPolynomial (Fin n) K)) = if i = k then (1 : L) else 0 := fun i => by
      rw [pderiv_X]; by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    have hX_pd2 : ∀ i j : Fin n,
        aeval μ (pderiv i (pderiv j (X k : MvPolynomial (Fin n) K))) = 0 := fun i j => by
      rw [pderiv_X]; by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    have hlhs : 2 * (polyJet₃L μ v (p * X k)).c2 =
        2 * (polyJet₃L μ v p).c1 * v k + (2 * (polyJet₃L μ v p).c2) * μ k := by
      rw [map_mul, show polyJet₃L μ v (X k) = (⟨μ k, v k, 0, 0⟩ : Jet3 L) by simp [polyJet₃L],
        Jet3.mul_c2]
      ring
    rw [hlhs, polyJet₃L_c1, hp]
    have hrhs : ∀ i j : Fin n,
        v i * v j * aeval μ (pderiv i (pderiv j (p * X k))) =
          (v i * v j * aeval μ (pderiv i (pderiv j p))) * μ k +
          (if j = k then v i * v k * aeval μ (pderiv i p) else 0) +
          (if i = k then v k * v j * aeval μ (pderiv j p) else 0) := fun i j => by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, hX_pd, hX_pd2]
      split_ifs with hjk hik <;> subst_vars <;> ring
    simp only [hrhs, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    have h1 : ∑ i : Fin n, v i * v k * aeval μ (pderiv i p) =
        (∑ i : Fin n, v i * aeval μ (pderiv i p)) * v k := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = k then v k * v j * aeval μ (pderiv j p) else 0) =
        (∑ j : Fin n, v j * aeval μ (pderiv j p)) * v k := by
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]; ring

/-- Commutativity of partial derivatives `pderiv i (pderiv j P) = pderiv j (pderiv i P)`. -/
theorem pderiv_comm_fin {n : ℕ} (i j : Fin n) (P : MvPolynomial (Fin n) K) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  ext m
  simp only [coeff_pderiv]
  rw [add_right_comm m (Finsupp.single i 1) (Finsupp.single j 1)]
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    ring

/-- For a multiaffine polynomial (`P.degreeOf a ≤ 1`, `P.degreeOf b ≤ 1`, `a ≠ b`) in `CharZero`,
`(polyJet₃L μ (Pi.single a 1 + Pi.single b 1) P).c2 = aeval μ (pderiv a (pderiv b P))`. -/
theorem polyJet₃L_c2_single_add_single [CharZero K] {n : ℕ} (μ : Fin n → L) {a b : Fin n} (_hab : a ≠ b)
    {P : MvPolynomial (Fin n) K} (hda : P.degreeOf a ≤ 1) (hdb : P.degreeOf b ≤ 1) :
    (polyJet₃L μ (Pi.single a 1 + Pi.single b 1) P).c2 = aeval μ (pderiv a (pderiv b P)) := by
  have : CharZero L := charZero_of_injective_algebraMap (RingHom.injective (algebraMap K L))
  have h2ne : (2 : L) ≠ 0 := two_ne_zero
  have hda2 : pderiv a (pderiv a P) = 0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var a hda).2.1
  have hdb2 : pderiv b (pderiv b P) = 0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (affine_decomp_var b hdb).2.1
  set vab : Fin n → L := Pi.single a (1 : L) + Pi.single b 1
  have htwo := two_mul_polyJet₃L_c2 μ vab P
  have hpa : ∀ f : Fin n → L, ∑ j : Fin n, (Pi.single a (1 : L) : Fin n → L) j * f j = f a := fun f => by
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja; simp [Pi.single_eq_of_ne hja]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpb : ∀ f : Fin n → L, ∑ j : Fin n, (Pi.single b (1 : L) : Fin n → L) j * f j = f b := fun f => by
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [Pi.single_eq_of_ne hjb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      vab i * vab j * aeval μ (pderiv i (pderiv j P)) =
      2 * aeval μ (pderiv a (pderiv b P)) := by
    have hinner : ∀ i : Fin n,
        ∑ j : Fin n, vab i * vab j * aeval μ (pderiv i (pderiv j P)) =
          vab i * (aeval μ (pderiv i (pderiv a P)) + aeval μ (pderiv i (pderiv b P))) := fun i => by
      simp only [vab, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      have hrw1 : ∀ c : L, ∑ j : Fin n, c * (Pi.single a (1 : L) : Fin n → L) j * aeval μ (pderiv i (pderiv j P)) =
          c * aeval μ (pderiv i (pderiv a P)) := fun c => by
        have := hpa (fun j => aeval μ (pderiv i (pderiv j P)))
        rw [← this, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hrw2 : ∀ c : L, ∑ j : Fin n, c * (Pi.single b (1 : L) : Fin n → L) j * aeval μ (pderiv i (pderiv j P)) =
          c * aeval μ (pderiv i (pderiv b P)) := fun c => by
        have := hpb (fun j => aeval μ (pderiv i (pderiv j P)))
        rw [← this, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrw1, hrw2, hrw1, hrw2]
    simp_rw [hinner]
    simp only [vab, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hpa, hpb, hda2, hdb2, map_zero, pderiv_comm_fin b a]; ring
  rw [hsum] at htwo
  exact mul_left_cancel₀ h2ne htwo

/-! ## Section 2: Order-2 & Order-3 cleared GA identities for actual `GoodRule R` -/

/-- **Order-2 cleared GA identity for actual `GoodRule R`**:
at a regular lower level datum `(a₀, a₁, a₂, a₃, G)` with singular upper point `μ = upperLevel7 a₁ a₂ a₃`,
for ANY `a₄ : L`, writing `C₁(w) = ∑ i, w i * (∂_i B(μ) + a₄ * ∂_i A(μ))` and
`A₁(w) = ∑ i, w i * ∂_i A(μ)`, if `B(μ) + a₄ * A(μ) = 0` (which holds automatically since `A(μ)=0`
and `B(μ)=0`), then for ALL `u, k : Fin 4` and ALL `v : Fin 10 → L`:
`C₁(V_u v) * A₁(V_k v) = C₁(V_k v) * A₁(V_u v)`. -/
theorem cleared_cross_order2 [Infinite K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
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
    (u k : Fin 4) (v : Fin 10 → L) :
    let μ := upperLevel7 a₁ a₂ a₃
    let A₁ := fun w : Fin 7 → L => ∑ i : Fin 7, w i * aeval μ (pderiv i (pivot7Free R))
    let C₁ := fun w : Fin 7 → L =>
      ∑ i : Fin 7, w i * (aeval μ (pderiv i (const7Free R)) + a₄ * aeval μ (pderiv i (pivot7Free R)))
    C₁ (upperJetMap G u v) * A₁ (upperJetMap G k v) =
      C₁ (upperJetMap G k v) * A₁ (upperJetMap G u v) := by
  intro μ A₁ C₁
  set w₀ := lowerLevel11 a₀ a₁ a₂
  obtain ⟨_, hq_ev, _⟩ := aeval_lowDen_and_upNum hGood.1 ha_ne hsol
  have hq_ne : aeval w₀ (lowDen R) ≠ 0 := by rw [hq_ev]; exact pow_ne_zero 4 ha_ne
  have hlow_ne : lowDen R ≠ 0 := fun h => hq_ne (by rw [h, map_zero])
  have hcross := cross_identity_away_of_dvd hGood.1 hGood.2.2.2 hlow_ne (dvd_refl (lowDen R)) u k
  have hjet := congrArg (locJet₃L w₀ (Fin.cons 0 v) hq_ne) hcross
  simp only [map_mul] at hjet
  -- Add `a₄ * A(U_u) * A(U_k)` to both sides in `Jet3 L`
  set Au := locJet₃L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R u) (dvd_refl _) (pivot7Free R))
  set Ak := locJet₃L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R k) (dvd_refl _) (pivot7Free R))
  set Bu := locJet₃L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R u) (dvd_refl _) (const7Free R))
  set Bk := locJet₃L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R k) (dvd_refl _) (const7Free R))
  set Cu : Jet3 L := Bu + Jet3.ofScalar a₄ * Au
  set Ck : Jet3 L := Bk + Jet3.ofScalar a₄ * Ak
  have hcrossC : Cu * Ak = Ck * Au := by
    simp only [Cu, Ck, add_mul]
    rw [hjet]; ring
  have hU_ev : ∀ i : Fin 4, (fun j => aeval w₀ (upNum R i j) / aeval w₀ (lowDen R)) = μ := fun i => by
    funext j
    obtain ⟨_, hq', hup'⟩ := aeval_lowDen_and_upNum hGood.1 ha_ne hsol
    rw [hq', hup' i j, mul_div_cancel_left₀ _ (pow_ne_zero 4 ha_ne)]
  have hA0 : ∀ i : Fin 4,
      (locJet₃L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) (pivot7Free R))).c0 = 0 := fun i => by
    rw [locJet₃L_c0, locEvalL_ratLocMapHom, hU_ev i]; exact hupA
  have hB0 : ∀ i : Fin 4,
      (locJet₃L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) (const7Free R))).c0 = 0 := fun i => by
    rw [locJet₃L_c0, locEvalL_ratLocMapHom, hU_ev i]; exact hupB
  have hA1 : ∀ i : Fin 4,
      (locJet₃L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) (pivot7Free R))).c1 =
        A₁ (upperJetMap G i v) := fun i => by
    rw [locJet₃L_c1, locJet₁L_snd_ratLocMapHom, hU_ev i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [locJet₁L_snd_upNum_X hGood.1 ha_ne hsol hgrad (dvd_refl _) hq_ne i v j]; ring
  have hB1 : ∀ i : Fin 4,
      (locJet₃L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) (const7Free R))).c1 =
        ∑ j : Fin 7, upperJetMap G i v j * aeval μ (pderiv j (const7Free R)) := fun i => by
    rw [locJet₃L_c1, locJet₁L_snd_ratLocMapHom, hU_ev i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [locJet₁L_snd_upNum_X hGood.1 ha_ne hsol hgrad (dvd_refl _) hq_ne i v j]; ring
  have hCu0 : Cu.c0 = 0 := by simp [Cu, Au, Bu, Jet3.ofScalar, hB0 u, hA0 u]
  have hCk0 : Ck.c0 = 0 := by simp [Ck, Ak, Bk, Jet3.ofScalar, hB0 k, hA0 k]
  have hCu1 : Cu.c1 = C₁ (upperJetMap G u v) := by
    simp only [Cu, Au, Bu, Jet3.add_c1, Jet3.mul_c1, Jet3.ofScalar, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, hB1 u, hA1 u, hA0 u, mul_zero, add_zero, C₁, A₁, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hCk1 : Ck.c1 = C₁ (upperJetMap G k v) := by
    simp only [Ck, Ak, Bk, Jet3.add_c1, Jet3.mul_c1, Jet3.ofScalar, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, hB1 k, hA1 k, hA0 k, mul_zero, add_zero, C₁, A₁, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hc2 := congrArg Jet3.c2 hcrossC
  simp only [Jet3.mul_c2, hCu0, hCk0, hCu1, hCk1] at hc2
  simp only [Au, Ak, hA0 u, hA0 k, zero_mul, mul_zero, zero_add, add_zero, hA1 u, hA1 k] at hc2
  exact hc2

/-- **Order-3 cleared GA identity for actual `GoodRule R` when `C₁ = 0`**:
at a regular lower level datum `(a₀, a₁, a₂, a₃, G)` with singular upper point `μ = upperLevel7 a₁ a₂ a₃`,
if `A(μ) = 0`, `B(μ) = 0`, and `∀ j, ∂_j B(μ) + a₄ * ∂_j A(μ) = 0` (`C₁ = 0`), then for ALL
`u, k : Fin 4` and ALL `v : Fin 10 → L`:
`C₂(V_u v) * A₁(V_k v) = C₂(V_k v) * A₁(V_u v)`
where `C₂(w) := (polyJet₃L μ w (const7Free R)).c2 + a₄ * (polyJet₃L μ w (pivot7Free R)).c2`! -/
theorem cleared_cross_order3 [Infinite K] {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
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
    (u k : Fin 4) (v : Fin 10 → L) :
    let μ := upperLevel7 a₁ a₂ a₃
    let A₁ := fun w : Fin 7 → L => ∑ i : Fin 7, w i * aeval μ (pderiv i (pivot7Free R))
    let C₂ := fun w : Fin 7 → L =>
      (polyJet₃L μ w (const7Free R)).c2 + a₄ * (polyJet₃L μ w (pivot7Free R)).c2
    C₂ (upperJetMap G u v) * A₁ (upperJetMap G k v) =
      C₂ (upperJetMap G k v) * A₁ (upperJetMap G u v) := by
  intro μ A₁ C₂
  set w₀ := lowerLevel11 a₀ a₁ a₂
  obtain ⟨_, hq_ev, _⟩ := aeval_lowDen_and_upNum hGood.1 ha_ne hsol
  have hq_ne : aeval w₀ (lowDen R) ≠ 0 := by rw [hq_ev]; exact pow_ne_zero 4 ha_ne
  have hlow_ne : lowDen R ≠ 0 := fun h => hq_ne (by rw [h, map_zero])
  have hcross := cross_identity_away_of_dvd hGood.1 hGood.2.2.2 hlow_ne (dvd_refl (lowDen R)) u k
  have hjet := congrArg (locJet₃L w₀ (Fin.cons 0 v) hq_ne) hcross
  simp only [map_mul] at hjet
  -- Express `locJet₃L (ratLocMapHom (upNum R i) _ P)` as `aeval (U i) P`!
  let U : Fin 4 → Fin 7 → Jet3 L := fun i j =>
    locJet₃L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) (X j))
  have hrat_eq : ∀ (i : Fin 4) (P : MvPolynomial (Fin 7) K),
      locJet₃L w₀ (Fin.cons 0 v) hq_ne (ratLocMapHom (upNum R i) (dvd_refl _) P) = aeval (U i) P := by
    intro i P
    induction P using MvPolynomial.induction_on with
    | C r =>
      have h1 : ratLocMapHom (upNum R i) (dvd_refl _) (C r) =
          algebraMap (MvPolynomial (Fin 11) K) (Localization.Away (lowDen R)) (C r) := by
        simp [ratLocMapHom]
      rw [h1, locJet₃L_algebraMap]
      ext <;> simp [polyJet₃L]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, aeval_X]; rfl
  have hU0 : ∀ i : Fin 4, (fun j => (U i j).c0) = μ := fun i => by
    funext j
    simp only [U, locJet₃L_c0, locEvalL_ratLocMapHom_X]
    obtain ⟨_, hq', hup'⟩ := aeval_lowDen_and_upNum hGood.1 ha_ne hsol
    rw [hq', hup' i j, mul_div_cancel_left₀ _ (pow_ne_zero 4 ha_ne)]
  have hU1 : ∀ i : Fin 4, (fun j => (U i j).c1) = upperJetMap G i v := fun i => by
    funext j
    simp only [U, locJet₃L_c1]
    exact locJet₁L_snd_upNum_X hGood.1 ha_ne hsol hgrad (dvd_refl _) hq_ne i v j
  set Au := aeval (U u) (pivot7Free R)
  set Ak := aeval (U k) (pivot7Free R)
  set Bu := aeval (U u) (const7Free R)
  set Bk := aeval (U k) (const7Free R)
  set Cu : Jet3 L := Bu + Jet3.ofScalar a₄ * Au
  set Ck : Jet3 L := Bk + Jet3.ofScalar a₄ * Ak
  have hcrossC : Cu * Ak = Ck * Au := by
    rw [hrat_eq u (const7Free R), hrat_eq k (pivot7Free R),
      hrat_eq k (const7Free R), hrat_eq u (pivot7Free R)] at hjet
    simp only [Cu, Ck, add_mul]
    rw [hjet]; ring
  -- Compute `.c0, .c1, .c2` of `Au, Ak, Cu, Ck` via `aeval_jet3_c0_c1_c2`!
  have hAu := aeval_jet3_c0_c1_c2 (U u) (pivot7Free R)
  have hAk := aeval_jet3_c0_c1_c2 (U k) (pivot7Free R)
  have hBu := aeval_jet3_c0_c1_c2 (U u) (const7Free R)
  have hBk := aeval_jet3_c0_c1_c2 (U k) (const7Free R)
  rw [hU0 u, hU1 u] at hAu hBu
  rw [hU0 k, hU1 k] at hAk hBk
  have hCu0 : Cu.c0 = 0 := by
    change Bu.c0 + a₄ * Au.c0 = 0
    rw [hBu.1, hAu.1, hupB, hupA]; ring
  have hCk0 : Ck.c0 = 0 := by
    change Bk.c0 + a₄ * Ak.c0 = 0
    rw [hBk.1, hAk.1, hupB, hupA]; ring
  have hCu1 : Cu.c1 = 0 := by
    change Bu.c1 + (a₄ * Au.c1 + 0 * Au.c0) = 0
    rw [hBu.2.1, hAu.2.1, zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by linear_combination upperJetMap G u v j * hC1 j
  have hCk1 : Ck.c1 = 0 := by
    change Bk.c1 + (a₄ * Ak.c1 + 0 * Ak.c0) = 0
    rw [hBk.2.1, hAk.2.1, zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by linear_combination upperJetMap G k v j * hC1 j
  have hCu2 : Cu.c2 = C₂ (upperJetMap G u v) := by
    change Bu.c2 + (a₄ * Au.c2 + 0 * Au.c1 + 0 * Au.c0) = C₂ (upperJetMap G u v)
    rw [hBu.2.2, hAu.2.2]
    have hcancel : (∑ j : Fin 7, (U u j).c2 * aeval μ (pderiv j (const7Free R))) +
        a₄ * (∑ j : Fin 7, (U u j).c2 * aeval μ (pderiv j (pivot7Free R))) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by linear_combination (U u j).c2 * hC1 j
    dsimp only [C₂]; linear_combination hcancel
  have hCk2 : Ck.c2 = C₂ (upperJetMap G k v) := by
    change Bk.c2 + (a₄ * Ak.c2 + 0 * Ak.c1 + 0 * Ak.c0) = C₂ (upperJetMap G k v)
    rw [hBk.2.2, hAk.2.2]
    have hcancel : (∑ j : Fin 7, (U k j).c2 * aeval μ (pderiv j (const7Free R))) +
        a₄ * (∑ j : Fin 7, (U k j).c2 * aeval μ (pderiv j (pivot7Free R))) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by linear_combination (U k j).c2 * hC1 j
    dsimp only [C₂]; linear_combination hcancel
  have hc3 := congrArg Jet3.c3 hcrossC
  simp only [Jet3.mul_c3, hCu0, hCk0, hCu1, hCk1, hCu2, hCk2, zero_mul, zero_add, add_zero] at hc3
  change C₂ (upperJetMap G u v) * Ak.c1 + Cu.c3 * Ak.c0 = C₂ (upperJetMap G k v) * Au.c1 + Ck.c3 * Au.c0 at hc3
  rw [hAu.1, hAk.1, hupA, mul_zero, mul_zero, add_zero, add_zero, hAu.2.1, hAk.2.1] at hc3
  exact hc3

/-! ## Section 3: Affine-binary D1 upper-surface identities & zero-gradient transport -/

/-- `pivot7Free R` and `const7Free R` are multiaffine (`degreeOf i ≤ 1`) whenever `PolyMA R`. -/
lemma degreeOf_pivot7Free_le_one {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (i : Fin 7) :
    (pivot7Free R).degreeOf i ≤ 1 := by
  have h1 := eq_X7_mul_pivot7Free_add_const7Free hR
  have hpd : pderiv (7 : Fin 8) R = rename Fin.castSucc (pivot7Free R) := by
    have := congrArg (pderiv (7 : Fin 8)) h1
    have hpd7 : ∀ P : MvPolynomial (Fin 7) K, pderiv (7 : Fin 8) (rename Fin.castSucc P) = 0 := by
      intro P; rw [pderiv_rename_fin]; exact Finset.sum_eq_zero fun j _ => by fin_cases j <;> simp
    simp only [map_add, Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, hpd7, mul_zero,
      add_zero, zero_add] at this
    exact this
  rw [← degreeOf_rename_of_injective (Fin.castSucc_injective 7) i, ← hpd]
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hle := le_trans (le_degreeOf_of_mem_support i.castSucc (mem_support_iff.mpr (left_ne_zero_of_mul hm))) (hR i.castSucc)
  simp only [Finsupp.coe_add, Pi.add_apply] at hle
  exact le_trans (Nat.le_add_right _ _) hle

lemma degreeOf_const7Free_le_one {R : MvPolynomial (Fin 8) K} (hR : PolyMA R) (i : Fin 7) :
    (const7Free R).degreeOf i ≤ 1 := by
  have h1 := eq_X7_mul_pivot7Free_add_const7Free hR
  rw [← degreeOf_rename_of_injective (Fin.castSucc_injective 7) i]
  rw [degreeOf_le_iff]
  intro m hm
  have h7 : m (7 : Fin 8) = 0 := by
    by_contra hne
    have hpd7 : (rename Fin.castSucc (const7Free R)).degreeOf 7 = 0 := by
      apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro n hn
      have h0 : ∀ P : MvPolynomial (Fin 7) K, (rename Fin.castSucc P).degreeOf 7 = 0 := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add f g hf hg => rw [map_add]; exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq hf) (le_of_eq hg)))
        | mul_X f k hf =>
          rw [map_mul]; refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) ?_)
          rw [hf, zero_add, rename_X, degreeOf_X]
          have h7k : (7 : Fin 8) ≠ k.castSucc := fun h => Nat.ne_of_gt k.isLt (congrArg Fin.val h)
          simp [h7k]
      have := le_degreeOf_of_mem_support 7 hn; rw [h0] at this; exact this
    have := le_degreeOf_of_mem_support 7 hm; rw [hpd7] at this; omega
  have hcoeff : R.coeff m = (rename Fin.castSucc (const7Free R)).coeff m := by
    have hc := congrArg (fun P => P.coeff m) h1
    have hadd : (X 7 * rename Fin.castSucc (pivot7Free R) + rename Fin.castSucc (const7Free R)).coeff m =
        (X 7 * rename Fin.castSucc (pivot7Free R)).coeff m + (rename Fin.castSucc (const7Free R)).coeff m :=
      Finsupp.add_apply _ _ m
    rw [hadd, coeff_X_mul'] at hc
    simp [Finsupp.mem_support_iff, h7] at hc
    exact hc
  rw [mem_support_iff, ← hcoeff] at hm
  exact le_trans (le_degreeOf_of_mem_support i.castSucc (mem_support_iff.mpr hm)) (hR i.castSucc)

/-- Unconditional affine-binary upper-surface identities at `μ = upperLevel7 p q (κ p + c)`,
`a₄ = κ q + c`:
1. `aeval μ (const7Free R) = 0`
2. `(C₁)₀ = aeval μ (pderiv 0 (const7Free R)) + a₄ * aeval μ (pderiv 0 (pivot7Free R)) = 0`
3. `(C₁)₁ + (C₁)₂ + (C₁)₃ = 0`
4. `∑_{m=1}^3 (aeval μ (pderiv 0 (pderiv m (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv m (pivot7Free R)))) = -(κL * α₀)`. -/
theorem affine_binary_upper_identities {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {κ c : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a₄ : L := algebraMap K L κ * q + algebraMap K L c
    let μ := upperLevel7 p q y
    aeval μ (const7Free R) = 0 ∧
    aeval μ (pderiv 0 (const7Free R)) + a₄ * aeval μ (pderiv 0 (pivot7Free R)) = 0 ∧
    (aeval μ (pderiv 1 (const7Free R)) + a₄ * aeval μ (pderiv 1 (pivot7Free R))) +
      (aeval μ (pderiv 2 (const7Free R)) + a₄ * aeval μ (pderiv 2 (pivot7Free R))) +
      (aeval μ (pderiv 3 (const7Free R)) + a₄ * aeval μ (pderiv 3 (pivot7Free R))) = 0 ∧
    (aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R)))) +
      (aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R)))) +
      (aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R)))) =
      -(algebraMap K L κ * aeval μ (pderiv 0 (pivot7Free R))) := by
  intro L emb p q y a₄ μ
  obtain ⟨hfacL, ς, hfacP, _, _, _⟩ := affine_binary_levelPoly_factor hR hκ hL hdvdR hdvdL
  have hcomp_up : (![p, q, y, a₄] : Fin 4 → L) ∘ levelMap7 = μ := by
    funext i; fin_cases i <;> rfl
  have ha₄_zero : a₄ - algebraMap K L κ * q - algebraMap K L c = 0 := by simp [a₄]
  have hy_zero : y - algebraMap K L κ * p - algebraMap K L c = 0 := by simp [y]
  have hupA : aeval μ (pivot7Free R) = 0 := by
    have h1 : aeval μ (pivot7Free R) = aeval (![p, q, y, a₄] : Fin 4 → L) (rename levelMap7 (pivot7Free R)) := by
      rw [aeval_rename, hcomp_up]
    rw [h1, hfacP, map_mul, map_sub, map_sub, map_mul, aeval_X, aeval_X, aeval_C, aeval_C,
      show (![p, q, y, a₄] : Fin 4 → L) 2 = y from rfl,
      show (![p, q, y, a₄] : Fin 4 → L) 0 = p from rfl, hy_zero, zero_mul]
  -- 1. `aeval μ (const7Free R) = 0`
  have hupB : aeval μ (const7Free R) = 0 := by
    have h1 := congrArg (aeval (![p, q, y, a₄] : Fin 4 → L)) (levelPoly_eq_X3_mul_add hR)
    rw [hfacL] at h1
    simp only [map_mul, map_add, map_sub, aeval_X, aeval_C, aeval_rename, hcomp_up, hupA, mul_zero,
      zero_add] at h1
    exact h1.symm
  -- 2. `(C₁)₀ = 0`
  have hpd0_eq : pderiv (0 : Fin 4) (levelPoly R) =
      (X 3 - C κ * X 1 - C c) * pderiv 0 (rename levelMap7 (pivot7Free R)) := by
    rw [hfacL, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h0 : pderiv (0 : Fin 4) (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) = 0 := by simp
    rw [h0, mul_zero, add_zero]
  have hpd0_lhs : pderiv (0 : Fin 4) (levelPoly R) =
      X 3 * rename levelMap7 (pderiv 0 (pivot7Free R)) + rename levelMap7 (pderiv 0 (const7Free R)) := by
    have hX3 : pderiv (0 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    rw [levelPoly_eq_X3_mul_add hR, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hX3, mul_zero, add_zero, pderiv_0_rename_levelMap7, pderiv_0_rename_levelMap7]
  have hC1_0 : aeval μ (pderiv 0 (const7Free R)) + a₄ * aeval μ (pderiv 0 (pivot7Free R)) = 0 := by
    have h1 := congrArg (aeval (![p, q, y, a₄] : Fin 4 → L)) (hpd0_lhs.symm.trans hpd0_eq)
    simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, aeval_rename, hcomp_up] at h1
    rw [show (![p, q, y, a₄] : Fin 4 → L) 3 = a₄ from rfl,
      show (![p, q, y, a₄] : Fin 4 → L) 1 = q from rfl, ha₄_zero, zero_mul] at h1
    linear_combination h1
  -- 3. `(C₁)₁ + (C₁)₂ + (C₁)₃ = 0`
  have hC1_123 : (aeval μ (pderiv 1 (const7Free R)) + a₄ * aeval μ (pderiv 1 (pivot7Free R))) +
      (aeval μ (pderiv 2 (const7Free R)) + a₄ * aeval μ (pderiv 2 (pivot7Free R))) +
      (aeval μ (pderiv 3 (const7Free R)) + a₄ * aeval μ (pderiv 3 (pivot7Free R))) = 0 := by
    have hpoly := congrArg (pderiv (1 : Fin 4)) (levelPoly_eq_X3_mul_add hR)
    rw [hfacL, Derivation.leibniz, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, pderiv_1_rename_levelMap7, pderiv_1_rename_levelMap7] at hpoly
    have hp1L : pderiv (1 : Fin 4) (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) = -C κ := by simp
    have hp1X : pderiv (1 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    rw [hp1L, hp1X, mul_zero, add_zero] at hpoly
    have h1 := congrArg (aeval (![p, q, y, a₄] : Fin 4 → L)) hpoly
    simp only [map_add, map_mul, map_sub, map_neg, aeval_X, aeval_C, aeval_rename, hcomp_up, hupA,
      zero_mul] at h1
    rw [show (![p, q, y, a₄] : Fin 4 → L) 3 = a₄ from rfl,
      show (![p, q, y, a₄] : Fin 4 → L) 1 = q from rfl, ha₄_zero, zero_mul, add_zero] at h1
    linear_combination -h1
  -- 4. `∑_{m=1}^3 (∂₀ ∂_m B + a₄ ∂₀ ∂_m A)(μ) = -κ α₀`
  have hquad : (aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R)))) +
      (aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R)))) +
      (aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R)))) =
      -(algebraMap K L κ * aeval μ (pderiv 0 (pivot7Free R))) := by
    have h1 := congrArg (aeval (![p, q, y, a₄] : Fin 4 → L))
      (congrArg (pderiv (1 : Fin 4)) (hpd0_lhs.symm.trans hpd0_eq))
    rw [map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul] at h1
    have hp1X : pderiv (1 : Fin 4) (X 3 : MvPolynomial (Fin 4) K) = 0 := by simp
    have hp1L : pderiv (1 : Fin 4) (X 3 - C κ * X 1 - C c : MvPolynomial (Fin 4) K) = -C κ := by simp
    rw [hp1X, hp1L, mul_zero, add_zero, pderiv_0_rename_levelMap7, pderiv_1_rename_levelMap7,
      pderiv_1_rename_levelMap7] at h1
    simp only [map_add, map_mul, map_sub, map_neg, aeval_X, aeval_C, aeval_rename, hcomp_up] at h1
    rw [show (![p, q, y, a₄] : Fin 4 → L) 3 = a₄ from rfl,
      show (![p, q, y, a₄] : Fin 4 → L) 1 = q from rfl, ha₄_zero, zero_mul, zero_add] at h1
    rw [pderiv_comm_fin 0 1, pderiv_comm_fin 0 2, pderiv_comm_fin 0 3,
      pderiv_comm_fin 0 1, pderiv_comm_fin 0 2, pderiv_comm_fin 0 3]
    linear_combination h1
  exact ⟨hupB, hC1_0, hC1_123, hquad⟩

/-- If `G k = 0` at the generic lower level datum of an affine-binary D1 rule, then BOTH
`(C₁)_{k.succ} = 0` AND `(C₂)_{0, k.succ} = 0` at the upper level point `μ = upperLevel7 p q y`! -/
theorem affine_binary_zero_grad_implies_upper_C1_C2 {R : MvPolynomial (Fin 8) K}
    {κ c : K} (k : Fin 6)
    (hGk :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let y : L := algebraMap K L κ * p + algebraMap K L c
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = 0) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a₄ : L := algebraMap K L κ * q + algebraMap K L c
    let μ := upperLevel7 p q y
    (aeval μ (pderiv k.succ (const7Free R)) + a₄ * aeval μ (pderiv k.succ (pivot7Free R)) = 0) ∧
    (aeval μ (pderiv 0 (pderiv k.succ (const7Free R))) +
      a₄ * aeval μ (pderiv 0 (pderiv k.succ (pivot7Free R))) = 0) := by
  intro L emb p q y a₄ μ
  set x : L := emb (X 0)
  set P : MvPolynomial (Fin 4) K :=
    rename levelMap7 (pderiv k.succ (const7Free R)) +
      (C κ * X 1 + C c) * rename levelMap7 (pderiv k.succ (pivot7Free R))
  have hcomp_low : (![x, p, q, 0] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 x p q := by
    funext i; fin_cases i <;> rfl
  have hcomp_up : (![p, q, y, 0] : Fin 4 → L) ∘ levelMap7 = μ := by
    funext i; fin_cases i <;> rfl
  have hP_d3 : P.degreeOf 3 = 0 := by
    have hren3 : ∀ Q : MvPolynomial (Fin 7) K, (rename levelMap7 Q).degreeOf 3 = 0 := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg => rw [map_add]; exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq hf) (le_of_eq hg)))
      | mul_X f j hf =>
        rw [map_mul]; refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) ?_)
        rw [hf, zero_add, rename_X, degreeOf_X]; fin_cases j <;> simp [levelMap7]
    refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq (hren3 _)) ?_))
    refine le_trans (degreeOf_mul_le _ _ _) ?_
    rw [hren3, add_zero]
    refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by rw [degreeOf_C]))
    refine le_trans (degreeOf_mul_le _ _ _) ?_
    rw [degreeOf_C, zero_add, degreeOf_X]; simp
  have hP_zero : P = 0 := by
    let proj : Fin 4 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 2, 0]
    have hP_eq : P = rename (Fin.castSucc : Fin 3 → Fin 4) (aeval proj P) := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hP_d3]
      congr 2; funext i; fin_cases i <;> simp [proj]
    have hev : aeval (![x, p, q, 0] : Fin 4 → L) P = 0 := by
      simp only [P, map_add, map_mul, aeval_C, aeval_X, aeval_rename, hcomp_low]
      rw [show (![x, p, q, 0] : Fin 4 → L) 1 = p from rfl]
      exact hGk
    rw [hP_eq, aeval_rename] at hev
    have hvec : (![x, p, q, 0] : Fin 4 → L) ∘ Fin.castSucc = fun i : Fin 3 => emb (X i) := by
      funext i; fin_cases i <;> rfl
    rw [hvec, aeval_levelField_X] at hev
    have hproj0 : aeval proj P = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) L (by rwa [map_zero])
    rw [hP_eq, hproj0, map_zero]
  constructor
  · have h1 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) hP_zero
    simp only [P, map_add, map_mul, map_zero, aeval_C, aeval_X, aeval_rename, hcomp_up] at h1
    rw [show (![p, q, y, 0] : Fin 4 → L) 1 = q from rfl] at h1
    exact h1
  · have h2 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) (congrArg (pderiv (0 : Fin 4)) hP_zero)
    have hX1 : pderiv (0 : Fin 4) (X 1 : MvPolynomial (Fin 4) K) = 0 := by simp
    simp only [P, map_add, Derivation.leibniz, smul_eq_mul, map_zero, pderiv_0_rename_levelMap7,
      pderiv_C, hX1, mul_zero, add_zero] at h2
    simp only [map_add, map_mul, aeval_C, aeval_X, aeval_rename, hcomp_up] at h2
    rw [show (![p, q, y, 0] : Fin 4 → L) 1 = q from rfl] at h2
    exact h2

/-! ## Section 4: Unconditional §21.2 (No dominant first upper map for pure level-one gradient) -/

/-- Pure linear algebra of §21.2 (equations (21.3)–(21.4)):
if `G = ![a, b, c', 0, 0, 0]` (`a + b + c' = κ ≠ 0`), `α₀ ≠ 0`, `α₁ + α₂ + α₃ = 0`,
`α₀ + κ * (α₄ + α₅ + α₆) = 0`, `upperJetMap G u` is surjective, and every `L_k = A₁ ∘ V_k` is
proportional to `L_u`, then `α₁ = α₂ = α₃ = 0` and ALL FOUR `L_k` are EQUAL (`L_k = L_u`). -/
theorem pure_level1_prop_forces_equal_pivots
    {a b c' κ : L} (hκ : κ ≠ 0) (habc : a + b + c' = κ)
    {α : Fin 7 → L} (hα₀ : α 0 ≠ 0)
    (_hα123 : α 1 + α 2 + α 3 = 0)
    (hα0456 : α 0 + κ * (α 4 + α 5 + α 6) = 0)
    (u : Fin 4) (hsurj : Function.Surjective (upperJetMap (![a, b, c', 0, 0, 0] : Fin 6 → L) u))
    (hprop : ∀ k : Fin 4, ∃ lam : L, ∀ v : Fin 10 → L,
      ∑ i : Fin 7, α i * upperJetMap (![a, b, c', 0, 0, 0] : Fin 6 → L) k v i =
        lam * ∑ i : Fin 7, α i * upperJetMap (![a, b, c', 0, 0, 0] : Fin 6 → L) u v i) :
    α 1 = 0 ∧ α 2 = 0 ∧ α 3 = 0 ∧
    (∀ (k : Fin 4) (v : Fin 10 → L),
      ∑ i : Fin 7, α i * upperJetMap (![a, b, c', 0, 0, 0] : Fin 6 → L) k v i =
        ∑ i : Fin 7, α i * upperJetMap (![a, b, c', 0, 0, 0] : Fin 6 → L) u v i) := by
  set G : Fin 6 → L := ![a, b, c', 0, 0, 0]
  set Lk : Fin 4 → (Fin 10 → L) → L := fun k v => ∑ i : Fin 7, α i * upperJetMap G k v i
  choose lam hlam using hprop
  change ∀ (k : Fin 4) (v : Fin 10 → L), Lk k v = lam k * Lk u v at hlam
  -- First, `Lk u` is nonzero since `upperJetMap G u` is surjective and `α 0 ≠ 0`
  obtain ⟨v₀, hv₀⟩ := hsurj (Pi.single 0 1)
  have hLu_ne : Lk u v₀ ≠ 0 := by
    have : Lk u v₀ = α 0 := by
      simp only [Lk, hv₀]
      rw [Finset.sum_eq_single (0 : Fin 7)]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [this]
  -- Evaluate `Lk k` on the 6 pure pair basis vectors `Pi.single j 1` (`j ∈ {4,5,6,7,8,9}`)
  have hpair : ∀ (k : Fin 4) (j : Fin 10),
      (j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9) →
      Lk k (Pi.single j 1) =
        α 1 * upperJetMap G k (Pi.single j 1) 1 +
        α 2 * upperJetMap G k (Pi.single j 1) 2 +
        α 3 * upperJetMap G k (Pi.single j 1) 3 := by
    intro k j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases k <;>
      simp [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G]
  -- Show `α 1 = α 2 = α 3 = 0` using the disjointness of the 4 raw pair sets `{4,5,6}, {4,7,8}, {5,7,9}, {6,8,9}`
  have hα123_zero : α 1 = 0 ∧ α 2 = 0 ∧ α 3 = 0 := by
    by_contra hnot
    -- First show `Lk u` is nonzero on some pair variable OR `lam k = 0` for all `k` with nonzero pair coeff
    have hlam_ne : ∀ k : Fin 4, Lk k (Pi.single 4 1) ≠ 0 ∨ Lk k (Pi.single 5 1) ≠ 0 ∨
        Lk k (Pi.single 6 1) ≠ 0 ∨ Lk k (Pi.single 7 1) ≠ 0 ∨ Lk k (Pi.single 8 1) ≠ 0 ∨
        Lk k (Pi.single 9 1) ≠ 0 := by
      intro k
      have hα_ne : α 1 ≠ 0 ∨ α 2 ≠ 0 ∨ α 3 ≠ 0 := by
        by_contra hall; push Not at hall; exact hnot hall
      fin_cases k
      · rcases hα_ne with h | h | h
        · left; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
        · right; left; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
        · right; right; left; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
      · rcases hα_ne with h | h | h
        · left; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
        · right; right; right; left; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
        · right; right; right; right; left; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
      · rcases hα_ne with h | h | h
        · right; left; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
        · right; right; right; left; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
        · right; right; right; right; right; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
      · rcases hα_ne with h | h | h
        · right; right; left; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
        · right; right; right; right; left; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
        · right; right; right; right; right; simpa [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G] using h
    have hlam_all_ne : ∀ k : Fin 4, lam k ≠ 0 := fun k hk => by
      have h0 : ∀ j : Fin 10, Lk k (Pi.single j 1) = 0 := fun j => by rw [hlam k, hk, zero_mul]
      rcases hlam_ne k with h | h | h | h | h | h <;> exact h (h0 _)
    -- Every pair variable `j ∈ {4..9}` is absent from some cube `k`, so `Lk u (Pi.single j 1) = 0`!
    have hLu_pair_zero : ∀ j : Fin 10, (j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9) →
        Lk u (Pi.single j 1) = 0 := by
      intro j hj
      have hex : ∃ k : Fin 4, Lk k (Pi.single j 1) = 0 := by
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, by simp [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G]⟩
        · exact ⟨1, by simp [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G]⟩
        · exact ⟨1, by simp [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G]⟩
        · exact ⟨0, by simp [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G]⟩
        · exact ⟨0, by simp [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G]⟩
        · exact ⟨0, by simp [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G]⟩
      obtain ⟨k, hk0⟩ := hex
      rw [hlam k] at hk0
      exact (mul_eq_zero.mp hk0).resolve_left (hlam_all_ne k)
    rcases hlam_ne u with h | h | h | h | h | h
    · exact h (hLu_pair_zero 4 (Or.inl rfl))
    · exact h (hLu_pair_zero 5 (Or.inr (Or.inl rfl)))
    · exact h (hLu_pair_zero 6 (Or.inr (Or.inr (Or.inl rfl))))
    · exact h (hLu_pair_zero 7 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact h (hLu_pair_zero 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact h (hLu_pair_zero 9 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  rcases hα123_zero with ⟨hα1, hα2, hα3⟩
  -- Now compute `Lk k` on the 4 singleton basis vectors `Pi.single s 1` (`s ∈ {0,1,2,3}`):
  -- Divide by `α 0 ≠ 0`: put `u' = α 4 / α 0, v' = α 5 / α 0, w' = α 6 / α 0`
  set u' := α 4 / α 0
  set v' := α 5 / α 0
  set w' := α 6 / α 0
  have hsum_uvw : u' + v' + w' = -(κ⁻¹) := by
    have h1 : α 4 + α 5 + α 6 = -(α 0 / κ) := by
      have : κ * (α 4 + α 5 + α 6) = -α 0 := by linear_combination hα0456
      field_simp [hκ]; linear_combination this
    simp only [u', v', w']
    field_simp [hα₀, hκ]
    linear_combination hα0456
  -- Normalized coefficients of `Lk k / α 0` on `s = 0, 1, 2, 3`:
  -- L0 = (1 + a(u'+v'+w'), b(u'+v') + a w'?, wait: P=a x0+b x1+c' x2, Q=a x0+b x1+c' x3, R=a x0+b x2+c' x3, S=a x1+b x2+c' x3)
  -- Check directly:
  -- L0 - L1 = (α0 + a α6)(x0 - x1)
  -- L1 - L2 = (α0 + b α5)(x1 - x2)
  -- L2 - L3 = (α0 + c' α4)(x2 - x3)
  let sing : Fin 4 → Fin 10 := Fin.castLE (by decide)
  have hdiff01 : ∀ s : Fin 4, Lk 0 (Pi.single (sing s) 1) - Lk 1 (Pi.single (sing s) 1) =
      (α 0 + a * α 6) * (if s = 0 then 1 else if s = 1 then -1 else 0) := fun s => by
    fin_cases s <;> simp [sing, Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3] <;> ring
  have hdiff12 : ∀ s : Fin 4, Lk 1 (Pi.single (sing s) 1) - Lk 2 (Pi.single (sing s) 1) =
      (α 0 + b * α 5) * (if s = 1 then 1 else if s = 2 then -1 else 0) := fun s => by
    fin_cases s <;> simp [sing, Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3] <;> ring
  have hdiff23 : ∀ s : Fin 4, Lk 2 (Pi.single (sing s) 1) - Lk 3 (Pi.single (sing s) 1) =
      (α 0 + c' * α 4) * (if s = 2 then 1 else if s = 3 then -1 else 0) := fun s => by
    fin_cases s <;> simp [sing, Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3] <;> ring
  -- Since `Lk k = lam k * Lk u`, `Lk i - Lk j = (lam i - lam j) * Lk u` all lie in a 1D space!
  have h1D : ∀ (p₁ p₂ : L) (f₁ f₂ : Fin 4 → L),
      (∀ s : Fin 4, f₁ s = p₁ * Lk u (Pi.single (sing s) 1)) →
      (∀ s : Fin 4, f₂ s = p₂ * Lk u (Pi.single (sing s) 1)) →
      ∀ s₁ s₂ : Fin 4, f₁ s₁ * f₂ s₂ = f₁ s₂ * f₂ s₁ := fun p₁ p₂ f₁ f₂ hf₁ hf₂ s₁ s₂ => by
    rw [hf₁ s₁, hf₁ s₂, hf₂ s₁, hf₂ s₂]; ring
  have h01_12 : (α 0 + a * α 6) * (α 0 + b * α 5) = 0 := by
    have := h1D (lam 0 - lam 1) (lam 1 - lam 2)
      (fun s => Lk 0 (Pi.single (sing s) 1) - Lk 1 (Pi.single (sing s) 1))
      (fun s => Lk 1 (Pi.single (sing s) 1) - Lk 2 (Pi.single (sing s) 1))
      (fun s => by rw [hlam 0, hlam 1]; ring)
      (fun s => by rw [hlam 1, hlam 2]; ring) 0 1
    simpa [hdiff01, hdiff12] using this
  have h01_23 : (α 0 + a * α 6) * (α 0 + c' * α 4) = 0 := by
    have := h1D (lam 0 - lam 1) (lam 2 - lam 3)
      (fun s => Lk 0 (Pi.single (sing s) 1) - Lk 1 (Pi.single (sing s) 1))
      (fun s => Lk 2 (Pi.single (sing s) 1) - Lk 3 (Pi.single (sing s) 1))
      (fun s => by rw [hlam 0, hlam 1]; ring)
      (fun s => by rw [hlam 2, hlam 3]; ring) 0 2
    simpa [hdiff01, hdiff23] using this
  have h12_23 : (α 0 + b * α 5) * (α 0 + c' * α 4) = 0 := by
    have := h1D (lam 1 - lam 2) (lam 2 - lam 3)
      (fun s => Lk 1 (Pi.single (sing s) 1) - Lk 2 (Pi.single (sing s) 1))
      (fun s => Lk 2 (Pi.single (sing s) 1) - Lk 3 (Pi.single (sing s) 1))
      (fun s => by rw [hlam 1, hlam 2]; ring)
      (fun s => by rw [hlam 2, hlam 3]; ring) 1 2
    simpa [hdiff12, hdiff23] using this
  -- Exclude each of the three "single nonzero" cases (exact §21.2 algebra!):
  have hzero01 : α 0 + a * α 6 = 0 := by
    by_contra hne01
    have h12 : α 0 + b * α 5 = 0 := (mul_eq_zero.mp h01_12).resolve_left hne01
    have h23 : α 0 + c' * α 4 = 0 := (mul_eq_zero.mp h01_23).resolve_left hne01
    have hL3_3 : Lk 3 (Pi.single (sing 3) 1) = 0 := by
      have := h1D (lam 0 - lam 1) (lam 3)
        (fun s => Lk 0 (Pi.single (sing s) 1) - Lk 1 (Pi.single (sing s) 1))
        (fun s => Lk 3 (Pi.single (sing s) 1))
        (fun s => by rw [hlam 0, hlam 1]; ring)
        (fun s => hlam 3 _) 0 3
      simp only [hdiff01, Fin.isValue, ↓reduceIte, mul_one, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide, mul_zero, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hne01
    have hL3_2 : Lk 3 (Pi.single (sing 2) 1) = 0 := by
      have := h1D (lam 0 - lam 1) (lam 3)
        (fun s => Lk 0 (Pi.single (sing s) 1) - Lk 1 (Pi.single (sing s) 1))
        (fun s => Lk 3 (Pi.single (sing s) 1))
        (fun s => by rw [hlam 0, hlam 1]; ring)
        (fun s => hlam 3 _) 0 2
      simp only [hdiff01, Fin.isValue, ↓reduceIte, mul_one, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, mul_zero, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hne01
    have hL3_3' : α 0 + c' * (α 4 + α 5 + α 6) = 0 := by
      simp [sing, Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3] at hL3_3
      linear_combination hL3_3
    have hL3_2' : b * (α 5 + α 6) = 0 := by
      simp [sing, Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3] at hL3_2
      linear_combination hL3_2
    have hc'_eq : c' = κ := by
      have hsum_ne : α 4 + α 5 + α 6 ≠ 0 := by
        intro h; rw [h, mul_zero, add_zero] at hα0456; exact hα₀ hα0456
      have : (c' - κ) * (α 4 + α 5 + α 6) = 0 := by linear_combination hL3_3' - hα0456
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hsum_ne)
    have hab0 : a + b = 0 := by linear_combination habc - hc'_eq
    have hb_ne : b ≠ 0 := by intro h; rw [h, zero_mul, add_zero] at h12; exact hα₀ h12
    have h56 : α 5 + α 6 = 0 := (mul_eq_zero.mp hL3_2').resolve_left hb_ne
    exact hne01 (by linear_combination h12 - α 5 * hab0 + a * h56)
  have hzero23 : α 0 + c' * α 4 = 0 := by
    by_contra hne23
    have h12 : α 0 + b * α 5 = 0 := (mul_eq_zero.mp h12_23).resolve_right hne23
    have hL0_0 : Lk 0 (Pi.single (sing 0) 1) = 0 := by
      have := h1D (lam 2 - lam 3) (lam 0)
        (fun s => Lk 2 (Pi.single (sing s) 1) - Lk 3 (Pi.single (sing s) 1))
        (fun s => Lk 0 (Pi.single (sing s) 1))
        (fun s => by rw [hlam 2, hlam 3]; ring)
        (fun s => hlam 0 _) 2 0
      simp only [hdiff23, Fin.isValue, ↓reduceIte, mul_one, show (0 : Fin 4) ≠ 2 by decide,
        show (0 : Fin 4) ≠ 3 by decide, mul_zero, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hne23
    have hL0_1 : Lk 0 (Pi.single (sing 1) 1) = 0 := by
      have := h1D (lam 2 - lam 3) (lam 0)
        (fun s => Lk 2 (Pi.single (sing s) 1) - Lk 3 (Pi.single (sing s) 1))
        (fun s => Lk 0 (Pi.single (sing s) 1))
        (fun s => by rw [hlam 2, hlam 3]; ring)
        (fun s => hlam 0 _) 2 1
      simp only [hdiff23, Fin.isValue, ↓reduceIte, mul_one, show (1 : Fin 4) ≠ 2 by decide,
        show (1 : Fin 4) ≠ 3 by decide, mul_zero, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hne23
    have hL0_0' : α 0 + a * (α 4 + α 5 + α 6) = 0 := by
      simp [sing, Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3] at hL0_0
      linear_combination hL0_0
    have hL0_1' : b * (α 4 + α 5) = 0 := by
      simp [sing, Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3] at hL0_1
      linear_combination hL0_1
    have ha_eq : a = κ := by
      have hsum_ne : α 4 + α 5 + α 6 ≠ 0 := by
        intro h; rw [h, mul_zero, add_zero] at hα0456; exact hα₀ hα0456
      have : (a - κ) * (α 4 + α 5 + α 6) = 0 := by linear_combination hL0_0' - hα0456
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hsum_ne)
    have hbc0 : b + c' = 0 := by linear_combination habc - ha_eq
    have hb_ne : b ≠ 0 := by intro h; rw [h, zero_mul, add_zero] at h12; exact hα₀ h12
    have h45 : α 4 + α 5 = 0 := (mul_eq_zero.mp hL0_1').resolve_left hb_ne
    exact hne23 (by linear_combination h12 - α 5 * hbc0 + c' * h45)
  have hzero12 : α 0 + b * α 5 = 0 := by
    by_contra hne12
    have hL0_0 : Lk 0 (Pi.single (sing 0) 1) = 0 := by
      have := h1D (lam 1 - lam 2) (lam 0)
        (fun s => Lk 1 (Pi.single (sing s) 1) - Lk 2 (Pi.single (sing s) 1))
        (fun s => Lk 0 (Pi.single (sing s) 1))
        (fun s => by rw [hlam 1, hlam 2]; ring)
        (fun s => hlam 0 _) 1 0
      simp only [hdiff12, Fin.isValue, ↓reduceIte, mul_one, show (0 : Fin 4) ≠ 1 by decide,
        show (0 : Fin 4) ≠ 2 by decide, mul_zero, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hne12
    have hL3_3 : Lk 3 (Pi.single (sing 3) 1) = 0 := by
      have := h1D (lam 1 - lam 2) (lam 3)
        (fun s => Lk 1 (Pi.single (sing s) 1) - Lk 2 (Pi.single (sing s) 1))
        (fun s => Lk 3 (Pi.single (sing s) 1))
        (fun s => by rw [hlam 1, hlam 2]; ring)
        (fun s => hlam 3 _) 1 3
      simp only [hdiff12, Fin.isValue, ↓reduceIte, mul_one, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide, mul_zero, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hne12
    have hL0_0' : α 0 + a * (α 4 + α 5 + α 6) = 0 := by
      simp [sing, Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3] at hL0_0
      linear_combination hL0_0
    have hL3_3' : α 0 + c' * (α 4 + α 5 + α 6) = 0 := by
      simp [sing, Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3] at hL3_3
      linear_combination hL3_3
    have hsum_ne : α 4 + α 5 + α 6 ≠ 0 := by
      intro h; rw [h, mul_zero, add_zero] at hα0456; exact hα₀ hα0456
    have ha_eq : a = κ := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hL0_0' - hα0456)).resolve_right hsum_ne)
    have hc'_eq : c' = κ := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hL3_3' - hα0456)).resolve_right hsum_ne)
    have hb_eq : b = -κ := by linear_combination habc - ha_eq - hc'_eq
    exact hne12 (by linear_combination -hα0456 + hzero01 + hzero23 + α 5 * hb_eq - α 6 * ha_eq - α 4 * hc'_eq)
  -- All three differences vanish, hence `Lk 0 = Lk 1 = Lk 2 = Lk 3` on every `v : Fin 10 → L`!
  have hall_eq : ∀ (k : Fin 4) (v : Fin 10 → L), Lk k v = Lk 0 v := fun k v => by
    have hdiff_v : ∀ (i j : Fin 4),
        Lk i v - Lk j v =
          (if i = 0 ∧ j = 1 then (α 0 + a * α 6) * (v 0 - v 1)
           else if i = 1 ∧ j = 2 then (α 0 + b * α 5) * (v 1 - v 2)
           else if i = 2 ∧ j = 3 then (α 0 + c' * α 4) * (v 2 - v 3)
           else Lk i v - Lk j v) := fun i j => by
      by_cases h01 : i = 0 ∧ j = 1
      · rcases h01 with ⟨rfl, rfl⟩
        simp [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3]; ring
      · by_cases h12 : i = 1 ∧ j = 2
        · rcases h12 with ⟨rfl, rfl⟩
          simp [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3]; ring
        · by_cases h23 : i = 2 ∧ j = 3
          · rcases h23 with ⟨rfl, rfl⟩
            simp [Lk, Fin.sum_univ_seven, upperJetMap, lowerOutJet, G, hα1, hα2, hα3]; ring
          · simp [h01, h12, h23]
    have e01 : Lk 0 v = Lk 1 v := sub_eq_zero.mp (by simpa [hzero01] using hdiff_v 0 1)
    have e12 : Lk 1 v = Lk 2 v := sub_eq_zero.mp (by simpa [hzero12] using hdiff_v 1 2)
    have e23 : Lk 2 v = Lk 3 v := sub_eq_zero.mp (by simpa [hzero23] using hdiff_v 2 3)
    fin_cases k
    · rfl
    · exact e01.symm
    · exact (e01.trans e12).symm
    · exact (e01.trans (e12.trans e23)).symm
  exact ⟨hα1, hα2, hα3, fun k v => (hall_eq k v).trans (hall_eq u v).symm⟩

lemma upperJetMap_zero (G : Fin 6 → L) (u : Fin 4) :
    upperJetMap G u 0 = 0 := by
  funext i; fin_cases u <;> fin_cases i <;> simp [upperJetMap, lowerOutJet]

lemma upperJetMap_add (G : Fin 6 → L) (u : Fin 4) (v₁ v₂ : Fin 10 → L) :
    upperJetMap G u (v₁ + v₂) = upperJetMap G u v₁ + upperJetMap G u v₂ := by
  funext i; fin_cases u <;> fin_cases i <;> simp [upperJetMap, lowerOutJet] <;> ring

lemma upperJetMap_smul (G : Fin 6 → L) (u : Fin 4) (c' : L) (v₁ : Fin 10 → L) :
    upperJetMap G u (c' • v₁) = c' • upperJetMap G u v₁ := by
  funext i; fin_cases u <;> fin_cases i <;> simp [upperJetMap, lowerOutJet] <;> ring

lemma pure_level1_pair_witness (a b c' : L) (u : Fin 4) (m : Fin 3) :
    ∃ (j : Fin 10) (k : Fin 4),
      upperJetMap (![a, b, c', 0, 0, 0] : Fin 6 → L) u (Pi.single j 1) =
        Pi.single (Fin.castLE (by decide) m.succ) 1 ∧
      upperJetMap (![a, b, c', 0, 0, 0] : Fin 6 → L) k (Pi.single j 1) = 0 := by
  fin_cases u <;> fin_cases m
  · exact ⟨4, 2, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨5, 1, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨6, 1, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨4, 2, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨7, 0, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨8, 0, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨5, 1, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨7, 0, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨9, 0, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨6, 1, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨8, 0, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩
  · exact ⟨9, 0, by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet],
      by funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet]⟩

/-- **Unconditional §21.2**: for any affine-binary D1 `GoodRule R` whose generic lower level
gradient has zero level-two part (`G 3 = G 4 = G 5 = 0`), NO first upper map is dominant:
for every `u : Fin 4` and `e : Fin 7 ↪ Fin 10`, `(upperJetMatrix G u e).det = 0`. -/
theorem affine_binary_pure_level1_nondominant [CharZero K]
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
      G 3 = 0 ∧ G 4 = 0 ∧ G 5 = 0)
    (u : Fin 4) (e : Fin 7 ↪ Fin 10) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    (upperJetMatrix G u e).det = 0 := by
  intro L emb x p q y a G
  obtain ⟨ha_ne, hsol, hgrad, hupA, hα₀, hsum1, _, hα123, hα0456⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  obtain ⟨hupB, hC1_0, _, hquad⟩ :=
    affine_binary_upper_identities hGood.1 hκ hL hdvdR hdvdL
  set a₄ : L := algebraMap K L κ * q + algebraMap K L c
  set μ : Fin 7 → L := upperLevel7 p q y
  change aeval (lowerLevel7 x p q) (pivot7Free R) ≠ 0 at ha_ne
  change aeval (lowerLevel7 x p q) (const7Free R) + y * aeval (lowerLevel7 x p q) (pivot7Free R) = 0 at hsol
  change ∀ k : Fin 6, aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) at hgrad
  change aeval (upperLevel7 p q y) (pivot7Free R) = 0 at hupA
  change aeval μ (pderiv 0 (pivot7Free R)) ≠ 0 at hα₀
  change G 0 + G 1 + G 2 = algebraMap K L κ at hsum1
  change aeval μ (pderiv 1 (pivot7Free R)) + aeval μ (pderiv 2 (pivot7Free R)) +
    aeval μ (pderiv 3 (pivot7Free R)) = 0 at hα123
  change aeval μ (pderiv 0 (pivot7Free R)) + algebraMap K L κ *
    (aeval μ (pderiv 4 (pivot7Free R)) + aeval μ (pderiv 5 (pivot7Free R)) +
      aeval μ (pderiv 6 (pivot7Free R))) = 0 at hα0456
  change aeval (upperLevel7 p q y) (const7Free R) = 0 at hupB
  change aeval μ (pderiv 0 (const7Free R)) + a₄ * aeval μ (pderiv 0 (pivot7Free R)) = 0 at hC1_0
  change (aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R)))) +
    (aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R)))) +
    (aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R)))) =
    -(algebraMap K L κ * aeval μ (pderiv 0 (pivot7Free R))) at hquad
  have hκL : algebraMap K L κ ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective (algebraMap K L))
      (mem_nonZeroDivisors_of_ne_zero hκ)
  rcases hL2 with ⟨hG3, hG4, hG5⟩
  change G 3 = 0 at hG3; change G 4 = 0 at hG4; change G 5 = 0 at hG5
  have hGeq : G = ![G 0, G 1, G 2, 0, 0, 0] := by
    funext k; fin_cases k
    · rfl
    · rfl
    · rfl
    · exact hG3
    · exact hG4
    · exact hG5
  by_contra hdet
  -- Step 1: `upperJetMap G u` is surjective because `(upperJetMatrix G u e).det ≠ 0`
  have hsurj : Function.Surjective (upperJetMap G u) := by
    intro w
    set M := upperJetMatrix G u e
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    let z : Fin 7 → L := M⁻¹.mulVec w
    let v : Fin 10 → L := ∑ r : Fin 7, z r • Pi.single (e r) (1 : L)
    refine ⟨v, ?_⟩
    have hsum_map : ∀ s : Finset (Fin 7),
        upperJetMap G u (∑ r ∈ s, z r • Pi.single (e r) (1 : L)) =
          ∑ r ∈ s, z r • upperJetMap G u (Pi.single (e r) 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [upperJetMap_zero]
      | insert r s hrs ih =>
        rw [Finset.sum_insert hrs, upperJetMap_add, upperJetMap_smul, ih, Finset.sum_insert hrs]
    have hlin : upperJetMap G u v = M.mulVec z := by
      rw [show v = ∑ r ∈ Finset.univ, z r • Pi.single (e r) (1 : L) from rfl, hsum_map]
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, M,
        upperJetMatrix]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hlin, Matrix.mulVec_mulVec w M M⁻¹,
      Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  -- Step 2: `false_of_goodRule_levelJet_submersive_nonprop` forces all `A₁ ∘ V_k` proportional to `A₁ ∘ V_u`
  obtain ⟨v₀_p, hv₀_p⟩ := hsurj (Pi.single 0 1)
  have hLu_v0 : ∑ i : Fin 7, aeval μ (pderiv i (pivot7Free R)) * upperJetMap G u v₀_p i =
      aeval μ (pderiv 0 (pivot7Free R)) := by
    rw [hv₀_p, Finset.sum_eq_single (0 : Fin 7)]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprop : ∀ k : Fin 4, ∃ lam : L, ∀ v : Fin 10 → L,
      ∑ i : Fin 7, aeval μ (pderiv i (pivot7Free R)) * upperJetMap G k v i =
        lam * ∑ i : Fin 7, aeval μ (pderiv i (pivot7Free R)) * upperJetMap G u v i := by
    intro k
    refine ⟨(∑ i : Fin 7, aeval μ (pderiv i (pivot7Free R)) * upperJetMap G k v₀_p i) /
        aeval μ (pderiv 0 (pivot7Free R)), fun v => ?_⟩
    by_contra hne
    have hnonprop :
        (∑ i : Fin 7, aeval (upperLevel7 p q y) (pderiv i (pivot7Free R)) * upperJetMap G u v₀_p i) *
          (∑ i : Fin 7, aeval (upperLevel7 p q y) (pderiv i (pivot7Free R)) * upperJetMap G k v i) ≠
        (∑ i : Fin 7, aeval (upperLevel7 p q y) (pderiv i (pivot7Free R)) * upperJetMap G u v i) *
          (∑ i : Fin 7, aeval (upperLevel7 p q y) (pderiv i (pivot7Free R)) * upperJetMap G k v₀_p i) := by
      intro heq
      rw [show upperLevel7 p q y = μ from rfl] at heq
      rw [hLu_v0] at heq
      apply hne
      rw [div_mul_eq_mul_div, eq_div_iff hα₀]
      linear_combination heq
    exact false_of_goodRule_levelJet_submersive_nonprop hGood ha_ne hsol hgrad hupA u k e
      e.injective hdet v₀_p v hnonprop
  -- Step 3: Apply `pure_level1_prop_forces_equal_pivots`!
  rw [hGeq] at hprop hsurj
  obtain ⟨hα1, hα2, hα3, hLeq⟩ := pure_level1_prop_forces_equal_pivots hκL hsum1 hα₀ hα123 hα0456 u hsurj hprop
  rw [← hGeq] at hsurj hLeq
  -- Step 4: For each `m ∈ {1, 2, 3}`, pick the raw pair `j_m` in slot `m` of cube `u` and a cube `k_m` missing `j_m`!
  let slot : Fin 3 → Fin 7 := fun m => Fin.castLE (by decide) m.succ
  have hpair_witness : ∀ m : Fin 3, ∃ (j : Fin 10) (k : Fin 4),
      upperJetMap G u (Pi.single j 1) = Pi.single (slot m) 1 ∧
      upperJetMap G k (Pi.single j 1) = 0 := by
    intro m; rw [hGeq]; exact pure_level1_pair_witness (G 0) (G 1) (G 2) u m
  -- Pick `v₀` with `upperJetMap G u v₀ = Pi.single 0 1`!
  obtain ⟨v₀, hv₀⟩ := hsurj (Pi.single 0 1)
  have hadd_V : ∀ (i : Fin 4) (v w : Fin 10 → L),
      upperJetMap G i (v + w) = upperJetMap G i v + upperJetMap G i w := fun i v w =>
    upperJetMap_add G i v w
  have hA1_e0 : ∑ i : Fin 7, aeval μ (pderiv i (pivot7Free R)) * upperJetMap G u v₀ i =
      aeval μ (pderiv 0 (pivot7Free R)) := by
    rw [hv₀, Finset.sum_eq_single (0 : Fin 7)]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA1_pair_zero : ∀ (m : Fin 3),
      ∑ i : Fin 7, aeval μ (pderiv i (pivot7Free R)) * (Pi.single (slot m) (1 : L) : Fin 7 → L) i = 0 := fun m => by
    rw [Finset.sum_eq_single (slot m)]
    · fin_cases m <;> simp [slot, hα1, hα2, hα3]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 5: `C₁ = 0`! First `(C₁)₄,₅,₆ = 0` from `hG3, hG4, hG5`, then `(C₁)₁,₂,₃ = 0` from `cleared_cross_order2`!
  have hC1_456 : ∀ k ∈ ({3, 4, 5} : Finset (Fin 6)),
      aeval μ (pderiv k.succ (const7Free R)) + a₄ * aeval μ (pderiv k.succ (pivot7Free R)) = 0 := by
    intro k hk
    have hGk0 : aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = 0 := by
      have := hgrad k
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hG3, mul_zero, neg_zero] at this; exact this
      · rw [hG4, mul_zero, neg_zero] at this; exact this
      · rw [hG5, mul_zero, neg_zero] at this; exact this
    exact (affine_binary_zero_grad_implies_upper_C1_C2 k hGk0).1
  have hC1_123 : ∀ m : Fin 3,
      aeval μ (pderiv (slot m) (const7Free R)) +
        a₄ * aeval μ (pderiv (slot m) (pivot7Free R)) = 0 := by
    intro m
    obtain ⟨j, k, hVu_j, hVk_j⟩ := hpair_witness m
    have hc2_0 := cleared_cross_order2 (a₄ := a₄) hGood ha_ne hsol hgrad hupA hupB u k v₀
    have hc2_1 := cleared_cross_order2 (a₄ := a₄) hGood ha_ne hsol hgrad hupA hupB u k (v₀ + Pi.single j 1)
    dsimp only at hc2_0 hc2_1
    rw [show upperLevel7 p q y = μ from rfl] at hc2_0 hc2_1
    have hA_u0 : ∑ i : Fin 7, upperJetMap G u v₀ i * aeval μ (pderiv i (pivot7Free R)) =
        aeval μ (pderiv 0 (pivot7Free R)) := by
      rw [← hA1_e0]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hA_k0 : ∑ i : Fin 7, upperJetMap G k v₀ i * aeval μ (pderiv i (pivot7Free R)) =
        aeval μ (pderiv 0 (pivot7Free R)) := by
      have := hLeq k v₀; rw [hA1_e0] at this
      rw [← this]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hA_u1 : ∑ i : Fin 7, upperJetMap G u (v₀ + Pi.single j 1) i * aeval μ (pderiv i (pivot7Free R)) =
        aeval μ (pderiv 0 (pivot7Free R)) := by
      rw [hadd_V, hVu_j]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hA_u0]
      have : ∑ i : Fin 7, (Pi.single (slot m) (1 : L) : Fin 7 → L) i * aeval μ (pderiv i (pivot7Free R)) = 0 := by
        rw [← hA1_pair_zero m]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this, add_zero]
    have hVk_same : upperJetMap G k (v₀ + Pi.single j 1) = upperJetMap G k v₀ := by
      rw [hadd_V, hVk_j, add_zero]
    rw [hA_u0, hA_k0] at hc2_0
    rw [hA_u1, hVk_same, hA_k0] at hc2_1
    have hC1_eq0 := mul_right_cancel₀ hα₀ hc2_0
    have hC1_eq1 := mul_right_cancel₀ hα₀ hc2_1
    have hdiff : (∑ i : Fin 7, upperJetMap G u (v₀ + Pi.single j 1) i *
        (aeval μ (pderiv i (const7Free R)) + a₄ * aeval μ (pderiv i (pivot7Free R)))) -
        (∑ i : Fin 7, upperJetMap G u v₀ i *
        (aeval μ (pderiv i (const7Free R)) + a₄ * aeval μ (pderiv i (pivot7Free R)))) = 0 := by
      rw [hC1_eq1, hC1_eq0, sub_self]
    rw [hadd_V, hVu_j] at hdiff
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_sub_cancel_left] at hdiff
    rw [Finset.sum_eq_single (slot m)] at hdiff
    · simpa using hdiff
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC1_all : ∀ j : Fin 7,
      aeval μ (pderiv j (const7Free R)) + a₄ * aeval μ (pderiv j (pivot7Free R)) = 0 := by
    intro j; fin_cases j
    · exact hC1_0
    · exact hC1_123 0
    · exact hC1_123 1
    · exact hC1_123 2
    · exact hC1_456 3 (by simp)
    · exact hC1_456 4 (by simp)
    · exact hC1_456 5 (by simp)
  -- Step 6: `cleared_cross_order3` gives `(C₂)_{0, m} = 0` for `m ∈ {1, 2, 3}`, contradicting `hquad`!
  have hC2_zero : ∀ m : Fin 3,
      aeval μ (pderiv 0 (pderiv (slot m) (const7Free R))) +
        a₄ * aeval μ (pderiv 0 (pderiv (slot m) (pivot7Free R))) = 0 := by
    intro m
    obtain ⟨j, k, hVu_j, hVk_j⟩ := hpair_witness m
    have hc3_0 := cleared_cross_order3 (a₄ := a₄) hGood ha_ne hsol hgrad hupA hupB hC1_all u k v₀
    have hc3_1 := cleared_cross_order3 (a₄ := a₄) hGood ha_ne hsol hgrad hupA hupB hC1_all u k (v₀ + Pi.single j 1)
    dsimp only at hc3_0 hc3_1
    rw [show upperLevel7 p q y = μ from rfl] at hc3_0 hc3_1
    have hA_u0 : ∑ i : Fin 7, upperJetMap G u v₀ i * aeval μ (pderiv i (pivot7Free R)) =
        aeval μ (pderiv 0 (pivot7Free R)) := by
      rw [← hA1_e0]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hA_k0 : ∑ i : Fin 7, upperJetMap G k v₀ i * aeval μ (pderiv i (pivot7Free R)) =
        aeval μ (pderiv 0 (pivot7Free R)) := by
      have := hLeq k v₀; rw [hA1_e0] at this
      rw [← this]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hA_u1 : ∑ i : Fin 7, upperJetMap G u (v₀ + Pi.single j 1) i * aeval μ (pderiv i (pivot7Free R)) =
        aeval μ (pderiv 0 (pivot7Free R)) := by
      rw [hadd_V, hVu_j]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hA_u0]
      have : ∑ i : Fin 7, (Pi.single (slot m) (1 : L) : Fin 7 → L) i * aeval μ (pderiv i (pivot7Free R)) = 0 := by
        rw [← hA1_pair_zero m]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this, add_zero]
    have hVk_same : upperJetMap G k (v₀ + Pi.single j 1) = upperJetMap G k v₀ := by
      rw [hadd_V, hVk_j, add_zero]
    rw [hA_u0, hA_k0] at hc3_0
    rw [hA_u1, hVk_same, hA_k0] at hc3_1
    have hC2_eq0 := mul_right_cancel₀ hα₀ hc3_0
    have hC2_eq1 := mul_right_cancel₀ hα₀ hc3_1
    have hC2_e0 : (polyJet₃L μ (upperJetMap G u v₀) (const7Free R)).c2 +
        a₄ * (polyJet₃L μ (upperJetMap G u v₀) (pivot7Free R)).c2 = 0 := by
      rw [hv₀, polyJet₃L_c2_single_eq_zero μ 0 (degreeOf_const7Free_le_one hGood.1 0),
        polyJet₃L_c2_single_eq_zero μ 0 (degreeOf_pivot7Free_le_one hGood.1 0), mul_zero, add_zero]
    have hC2_e0m : (polyJet₃L μ (upperJetMap G u (v₀ + Pi.single j 1)) (const7Free R)).c2 +
        a₄ * (polyJet₃L μ (upperJetMap G u (v₀ + Pi.single j 1)) (pivot7Free R)).c2 = 0 := by
      rw [hC2_eq1, ← hC2_eq0, hC2_e0]
    rw [hadd_V, hv₀, hVu_j] at hC2_e0m
    have hne0m : (0 : Fin 7) ≠ slot m := by fin_cases m <;> decide
    rw [polyJet₃L_c2_single_add_single μ hne0m (degreeOf_const7Free_le_one hGood.1 0)
        (degreeOf_const7Free_le_one hGood.1 _),
      polyJet₃L_c2_single_add_single μ hne0m (degreeOf_pivot7Free_le_one hGood.1 0)
        (degreeOf_pivot7Free_le_one hGood.1 _)] at hC2_e0m
    exact hC2_e0m
  have h0_eq : (0 : L) = -(algebraMap K L κ * aeval μ (pderiv 0 (pivot7Free R))) := by
    have h1 := hC2_zero 0
    have h2 := hC2_zero 1
    have h3 := hC2_zero 2
    change aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R))) = 0 at h1
    change aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R))) = 0 at h2
    change aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R))) = 0 at h3
    linear_combination hquad - h1 - h2 - h3
  exact neg_ne_zero.mpr (mul_ne_zero hκL hα₀) h0_eq.symm

/-! ## Section 5: Unconditional §21.4 (Exclusion of all three singleton jets `κ e₁, κ e₂, κ e₃`) -/

/-- **Unconditional §21.4**: no affine-binary D1 `GoodRule R` can have generic lower level
gradient equal to any of the three singleton jets `κ e₁`, `κ e₂`, or `κ e₃`! -/
theorem affine_binary_singleton_jet_false [CharZero K]
    {R : MvPolynomial (Fin 8) K} (hGood : GoodRule R)
    {κ c : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R)
    (hSing :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let y : L := algebraMap K L κ * p + algebraMap K L c
      let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
      let G : Fin 6 → L := fun k =>
        -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
      G = ![algebraMap K L κ, 0, 0, 0, 0, 0] ∨
      G = ![0, algebraMap K L κ, 0, 0, 0, 0] ∨
      G = ![0, 0, algebraMap K L κ, 0, 0, 0]) : False := by
  set L := LevelField K
  set emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
  set x : L := emb (X 0); set p : L := emb (X 1); set q : L := emb (X 2)
  set y : L := algebraMap K L κ * p + algebraMap K L c
  set a₄ : L := algebraMap K L κ * q + algebraMap K L c
  set μ : Fin 7 → L := upperLevel7 p q y
  set a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
  set G : Fin 6 → L := fun k =>
    -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
      y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
  obtain ⟨ha_ne, hsol, hgrad, hupA, hα₀, _, _, _, _⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  obtain ⟨hupB, hC1_0, hC1_123, hquad⟩ :=
    affine_binary_upper_identities hGood.1 hκ hL hdvdR hdvdL
  change aeval (lowerLevel7 x p q) (pivot7Free R) ≠ 0 at ha_ne
  change aeval (lowerLevel7 x p q) (const7Free R) + y * aeval (lowerLevel7 x p q) (pivot7Free R) = 0 at hsol
  change ∀ k : Fin 6, aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
    y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) at hgrad
  change aeval (upperLevel7 p q y) (pivot7Free R) = 0 at hupA
  change aeval μ (pderiv 0 (pivot7Free R)) ≠ 0 at hα₀
  change aeval (upperLevel7 p q y) (const7Free R) = 0 at hupB
  change aeval μ (pderiv 0 (const7Free R)) + a₄ * aeval μ (pderiv 0 (pivot7Free R)) = 0 at hC1_0
  change (aeval μ (pderiv 1 (const7Free R)) + a₄ * aeval μ (pderiv 1 (pivot7Free R))) +
    (aeval μ (pderiv 2 (const7Free R)) + a₄ * aeval μ (pderiv 2 (pivot7Free R))) +
    (aeval μ (pderiv 3 (const7Free R)) + a₄ * aeval μ (pderiv 3 (pivot7Free R))) = 0 at hC1_123
  change (aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R)))) +
    (aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R)))) +
    (aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R)))) =
    -(algebraMap K L κ * aeval μ (pderiv 0 (pivot7Free R))) at hquad
  have hκL : algebraMap K L κ ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective (algebraMap K L))
      (mem_nonZeroDivisors_of_ne_zero hκ)
  have hzero_of_G : ∀ k : Fin 6, G k = 0 →
      (aeval μ (pderiv k.succ (const7Free R)) + a₄ * aeval μ (pderiv k.succ (pivot7Free R)) = 0) ∧
      (aeval μ (pderiv 0 (pderiv k.succ (const7Free R))) +
        a₄ * aeval μ (pderiv 0 (pderiv k.succ (pivot7Free R))) = 0) := fun k hGk => by
    have h0 : aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = 0 := by
      have := hgrad k
      change aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
          y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) = -(a * G k) at this
      rw [hGk, mul_zero, neg_zero] at this; exact this
    exact affine_binary_zero_grad_implies_upper_C1_C2 k h0
  -- Helper: given `m ∈ {1, 2, 3}` with `C₁ = 0`, `(C₂)_{0, m} = -(κL * α₀)`, and `u, k, v` with
  -- `V_u v = e₀ + e_m` and `V_k v = e₀`, `cleared_cross_order3` gives `-(κL * α₀) * α₀ = 0`, contradiction!
  have hcontra_at : ∀ (m : Fin 7) (hm0 : (0 : Fin 7) ≠ m)
      (hC1 : ∀ j : Fin 7, aeval μ (pderiv j (const7Free R)) + a₄ * aeval μ (pderiv j (pivot7Free R)) = 0)
      (hC2m : aeval μ (pderiv 0 (pderiv m (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv m (pivot7Free R))) =
        -(algebraMap K L κ * aeval μ (pderiv 0 (pivot7Free R))))
      (u k : Fin 4) (v : Fin 10 → L)
      (hVu : upperJetMap G u v = Pi.single 0 1 + Pi.single m 1)
      (hVk : upperJetMap G k v = Pi.single 0 1), False := by
    intro m hm0 hC1 hC2m u k v hVu hVk
    have hc3 := cleared_cross_order3 (a₄ := a₄) hGood ha_ne hsol hgrad hupA hupB hC1 u k v
    rw [hVu, hVk] at hc3
    have hC2_k : (polyJet₃L μ (Pi.single 0 (1 : L)) (const7Free R)).c2 +
        a₄ * (polyJet₃L μ (Pi.single 0 (1 : L)) (pivot7Free R)).c2 = 0 := by
      rw [polyJet₃L_c2_single_eq_zero μ 0 (degreeOf_const7Free_le_one hGood.1 0),
        polyJet₃L_c2_single_eq_zero μ 0 (degreeOf_pivot7Free_le_one hGood.1 0), mul_zero, add_zero]
    have hC2_u : (polyJet₃L μ (Pi.single 0 (1 : L) + Pi.single m 1) (const7Free R)).c2 +
        a₄ * (polyJet₃L μ (Pi.single 0 (1 : L) + Pi.single m 1) (pivot7Free R)).c2 =
        -(algebraMap K L κ * aeval μ (pderiv 0 (pivot7Free R))) := by
      rw [polyJet₃L_c2_single_add_single μ hm0 (degreeOf_const7Free_le_one hGood.1 0)
          (degreeOf_const7Free_le_one hGood.1 m),
        polyJet₃L_c2_single_add_single μ hm0 (degreeOf_pivot7Free_le_one hGood.1 0)
          (degreeOf_pivot7Free_le_one hGood.1 m)]
      exact hC2m
    dsimp only at hc3
    rw [show upperLevel7 p q y = μ from rfl] at hc3
    rw [hC2_u, hC2_k, zero_mul] at hc3
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc3
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hκL hα₀)) hα₀ hc3
  rcases hSing with hG | hG | hG
  · change G = ![algebraMap K L κ, 0, 0, 0, 0, 0] at hG
    have h1 := hzero_of_G 1 (by rw [hG]; rfl)
    have h2 := hzero_of_G 2 (by rw [hG]; rfl)
    have h3 := hzero_of_G 3 (by rw [hG]; rfl)
    have h4 := hzero_of_G 4 (by rw [hG]; rfl)
    have h5 := hzero_of_G 5 (by rw [hG]; rfl)
    change (aeval μ (pderiv 2 (const7Free R)) + a₄ * aeval μ (pderiv 2 (pivot7Free R)) = 0) ∧
      (aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R))) = 0) at h1
    change (aeval μ (pderiv 3 (const7Free R)) + a₄ * aeval μ (pderiv 3 (pivot7Free R)) = 0) ∧
      (aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R))) = 0) at h2
    have hC1 : ∀ j : Fin 7, aeval μ (pderiv j (const7Free R)) + a₄ * aeval μ (pderiv j (pivot7Free R)) = 0 := by
      intro j; fin_cases j
      · exact hC1_0
      · change aeval μ (pderiv 1 (const7Free R)) + a₄ * aeval μ (pderiv 1 (pivot7Free R)) = 0
        linear_combination hC1_123 - h1.1 - h2.1
      · exact h1.1
      · exact h2.1
      · exact h3.1
      · exact h4.1
      · exact h5.1
    have hC2m : aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R))) =
        -(algebraMap K L κ * aeval μ (pderiv 0 (pivot7Free R))) := by
      linear_combination hquad - h1.2 - h2.2
    exact hcontra_at 1 (by decide) hC1 hC2m 2 3 ![0, 0, 1, 1, 0, 1, 0, 0, 0, 0]
      (by rw [hG]; funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet])
      (by rw [hG]; funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet])
  · change G = ![0, algebraMap K L κ, 0, 0, 0, 0] at hG
    have h0 := hzero_of_G 0 (by rw [hG]; rfl)
    have h2 := hzero_of_G 2 (by rw [hG]; rfl)
    have h3 := hzero_of_G 3 (by rw [hG]; rfl)
    have h4 := hzero_of_G 4 (by rw [hG]; rfl)
    have h5 := hzero_of_G 5 (by rw [hG]; rfl)
    change (aeval μ (pderiv 1 (const7Free R)) + a₄ * aeval μ (pderiv 1 (pivot7Free R)) = 0) ∧
      (aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R))) = 0) at h0
    change (aeval μ (pderiv 3 (const7Free R)) + a₄ * aeval μ (pderiv 3 (pivot7Free R)) = 0) ∧
      (aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R))) = 0) at h2
    have hC1 : ∀ j : Fin 7, aeval μ (pderiv j (const7Free R)) + a₄ * aeval μ (pderiv j (pivot7Free R)) = 0 := by
      intro j; fin_cases j
      · exact hC1_0
      · exact h0.1
      · change aeval μ (pderiv 2 (const7Free R)) + a₄ * aeval μ (pderiv 2 (pivot7Free R)) = 0
        linear_combination hC1_123 - h0.1 - h2.1
      · exact h2.1
      · exact h3.1
      · exact h4.1
      · exact h5.1
    have hC2m : aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R))) =
        -(algebraMap K L κ * aeval μ (pderiv 0 (pivot7Free R))) := by
      linear_combination hquad - h0.2 - h2.2
    exact hcontra_at 2 (by decide) hC1 hC2m 0 3 ![1, 0, 0, 1, 0, 1, 0, 0, 0, 0]
      (by rw [hG]; funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet])
      (by rw [hG]; funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet])
  · change G = ![0, 0, algebraMap K L κ, 0, 0, 0] at hG
    have h0 := hzero_of_G 0 (by rw [hG]; rfl)
    have h1 := hzero_of_G 1 (by rw [hG]; rfl)
    have h3 := hzero_of_G 3 (by rw [hG]; rfl)
    have h4 := hzero_of_G 4 (by rw [hG]; rfl)
    have h5 := hzero_of_G 5 (by rw [hG]; rfl)
    change (aeval μ (pderiv 1 (const7Free R)) + a₄ * aeval μ (pderiv 1 (pivot7Free R)) = 0) ∧
      (aeval μ (pderiv 0 (pderiv 1 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 1 (pivot7Free R))) = 0) at h0
    change (aeval μ (pderiv 2 (const7Free R)) + a₄ * aeval μ (pderiv 2 (pivot7Free R)) = 0) ∧
      (aeval μ (pderiv 0 (pderiv 2 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 2 (pivot7Free R))) = 0) at h1
    have hC1 : ∀ j : Fin 7, aeval μ (pderiv j (const7Free R)) + a₄ * aeval μ (pderiv j (pivot7Free R)) = 0 := by
      intro j; fin_cases j
      · exact hC1_0
      · exact h0.1
      · exact h1.1
      · change aeval μ (pderiv 3 (const7Free R)) + a₄ * aeval μ (pderiv 3 (pivot7Free R)) = 0
        linear_combination hC1_123 - h0.1 - h1.1
      · exact h3.1
      · exact h4.1
      · exact h5.1
    have hC2m : aeval μ (pderiv 0 (pderiv 3 (const7Free R))) + a₄ * aeval μ (pderiv 0 (pderiv 3 (pivot7Free R))) =
        -(algebraMap K L κ * aeval μ (pderiv 0 (pivot7Free R))) := by
      linear_combination hquad - h0.2 - h1.2
    exact hcontra_at 3 (by decide) hC1 hC2m 0 1 ![1, 1, 0, 0, 0, 0, 1, 0, 0, 0]
      (by rw [hG]; funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet])
      (by rw [hG]; funext i; fin_cases i <;> simp [upperJetMap, lowerOutJet])

/-- **Complete unconditional §§21.2–21.4 assembly**:
for ANY affine-binary D1 `GoodRule R` whose generic lower level gradient has zero level-two part
(`G 3 = G 4 = G 5 = 0`), the generic lower level gradient is UNIQUELY the alternating jet
`G = ![κ, -κ, κ, 0, 0, 0]`! -/
theorem affine_binary_eq_alternating_of_level2_zero [CharZero K]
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
    let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a : L := aeval (lowerLevel7 x p q) (pivot7Free R)
    let G : Fin 6 → L := fun k =>
      -(aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R))) / a
    G = ![algebraMap K L κ, -algebraMap K L κ, algebraMap K L κ, 0, 0, 0] := by
  intro L emb x p q y a G
  obtain ⟨_, _, _, _, _, hsum1, _, _, _⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  have hκL : algebraMap K L κ ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective (algebraMap K L))
      (mem_nonZeroDivisors_of_ne_zero hκ)
  have hGeq : G = ![G 0, G 1, G 2, 0, 0, 0] := by
    funext k; fin_cases k
    · rfl
    · rfl
    · rfl
    · exact hL2.1
    · exact hL2.2.1
    · exact hL2.2.2
  have hd0 := affine_binary_pure_level1_nondominant hGood hκ hL hdvdR hdvdL hL2 0 ⟨![0, 4, 5, 6, 1, 2, 3], by decide⟩
  have hd1 := affine_binary_pure_level1_nondominant hGood hκ hL hdvdR hdvdL hL2 1 ⟨![1, 4, 7, 8, 0, 2, 3], by decide⟩
  have hd2 := affine_binary_pure_level1_nondominant hGood hκ hL hdvdR hdvdL hL2 2 ⟨![2, 5, 7, 9, 0, 1, 3], by decide⟩
  have hd3 := affine_binary_pure_level1_nondominant hGood hκ hL hdvdR hdvdL hL2 3 ⟨![3, 6, 8, 9, 0, 1, 2], by decide⟩
  change (upperJetMatrix G 0 _).det = 0 at hd0
  change (upperJetMatrix G 1 _).det = 0 at hd1
  change (upperJetMatrix G 2 _).det = 0 at hd2
  change (upperJetMatrix G 3 _).det = 0 at hd3
  rw [hGeq] at hd0 hd1 hd2 hd3
  have hdets := jet21_3_dets (G 0) (G 1) (G 2)
  have hbc : G 1 * G 2 * (G 1 + G 2) = 0 := by rw [← neg_eq_zero, ← hdets.1]; exact hd0
  have hac_bc : G 0 * G 2 * (G 1 + G 2) = 0 := by rw [← neg_eq_zero, ← hdets.2.1]; exact hd1
  have hac_ab : G 0 * G 2 * (G 0 + G 1) = 0 := by rw [← neg_eq_zero, ← hdets.2.2.1]; exact hd2
  have hab : G 0 * G 1 * (G 0 + G 1) = 0 := by rw [← neg_eq_zero, ← hdets.2.2.2]; exact hd3
  rcases binary_pure_level1_nondominant_dichotomy hsum1 hκL hbc hac_bc hac_ab hab with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exfalso
    change G 0 = _ at h0; change G 1 = _ at h1; change G 2 = _ at h2
    exact affine_binary_singleton_jet_false hGood hκ hL hdvdR hdvdL
      (Or.inl (by change G = _; rw [hGeq, h0, h1, h2]))
  · exfalso
    change G 0 = _ at h0; change G 1 = _ at h1; change G 2 = _ at h2
    exact affine_binary_singleton_jet_false hGood hκ hL hdvdR hdvdL
      (Or.inr (Or.inl (by change G = _; rw [hGeq, h0, h1, h2])))
  · exfalso
    change G 0 = _ at h0; change G 1 = _ at h1; change G 2 = _ at h2
    exact affine_binary_singleton_jet_false hGood hκ hL hdvdR hdvdL
      (Or.inr (Or.inr (by change G = _; rw [hGeq, h0, h1, h2])))
  · change G 0 = _ at h0; change G 1 = _ at h1; change G 2 = _ at h2
    rw [hGeq, h0, h1, h2]

/-! ## Section 6: Unconditional Proposition 23.1 (part 1: `C₁ = 0` for the alternating jet) -/

/-- If `G k = algebraMap K L g` for a constant `g : K` on the generic lower level locus of an
affine-binary D1 rule, then `(C₁)_{k.succ} = 0` at the singular upper point `μ = upperLevel7 p q y`. -/
theorem affine_binary_const_grad_implies_upper_C1 {R : MvPolynomial (Fin 8) K} (hR : PolyMA R)
    {κ c g : K} (hκ : κ ≠ 0) (hL : levelPoly R ≠ 0)
    (hdvdR : (X 3 - C κ * X 1 - C c) ∣ levelPoly R)
    (hdvdL : (X 2 - C κ * X 0 - C c) ∣ levelPoly R)
    (k : Fin 6)
    (hGk :
      let L := LevelField K
      let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
      let x : L := emb (X 0); let p : L := emb (X 1); let q : L := emb (X 2)
      let y : L := algebraMap K L κ * p + algebraMap K L c
      aeval (lowerLevel7 x p q) (pderiv k.succ (const7Free R)) +
        y * aeval (lowerLevel7 x p q) (pderiv k.succ (pivot7Free R)) =
        -(aeval (lowerLevel7 x p q) (pivot7Free R) * algebraMap K L g)) :
    let L := LevelField K
    let emb : MvPolynomial (Fin 3) K →+* L := algebraMap (MvPolynomial (Fin 3) K) L
    let p : L := emb (X 1); let q : L := emb (X 2)
    let y : L := algebraMap K L κ * p + algebraMap K L c
    let a₄ : L := algebraMap K L κ * q + algebraMap K L c
    let μ := upperLevel7 p q y
    aeval μ (pderiv k.succ (const7Free R)) + a₄ * aeval μ (pderiv k.succ (pivot7Free R)) = 0 := by
  intro L emb p q y a₄ μ
  set x : L := emb (X 0)
  obtain ⟨_, _, _, hupA, _, _, _, _, _⟩ :=
    affine_binary_generic_levelDatum hR hκ hL hdvdR hdvdL
  set P : MvPolynomial (Fin 4) K :=
    rename levelMap7 (pderiv k.succ (const7Free R)) +
      (C κ * X 1 + C c) * rename levelMap7 (pderiv k.succ (pivot7Free R)) +
      C g * rename levelMap7 (pivot7Free R)
  have hcomp_low : (![x, p, q, 0] : Fin 4 → L) ∘ levelMap7 = lowerLevel7 x p q := by
    funext i; fin_cases i <;> rfl
  have hcomp_up : (![p, q, y, 0] : Fin 4 → L) ∘ levelMap7 = μ := by
    funext i; fin_cases i <;> rfl
  have hren3 : ∀ Q : MvPolynomial (Fin 7) K, (rename levelMap7 Q).degreeOf 3 = 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => rw [map_add]; exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq hf) (le_of_eq hg)))
    | mul_X f j hf =>
      rw [map_mul]; refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_mul_le _ _ _) ?_)
      rw [hf, zero_add, rename_X, degreeOf_X]; fin_cases j <;> simp [levelMap7]
  have hP_d3 : P.degreeOf 3 = 0 := by
    refine Nat.eq_zero_of_le_zero (le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_))
    · refine le_trans (degreeOf_add_le _ _ _) (max_le (le_of_eq (hren3 _)) ?_)
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [hren3, add_zero]
      refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ (by rw [degreeOf_C]))
      refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, degreeOf_X]; simp
    · refine le_trans (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_C, zero_add, hren3]
  have hP_zero : P = 0 := by
    let proj : Fin 4 → MvPolynomial (Fin 3) K := ![X 0, X 1, X 2, 0]
    have hP_eq : P = rename (Fin.castSucc : Fin 3 → Fin 4) (aeval proj P) := by
      rw [rename_eq_aeval_X, aeval_comp_aeval]
      conv_lhs => rw [← aeval_update_zero_of_degreeOf_eq_zero hP_d3]
      congr 2; funext i; fin_cases i <;> simp [proj]
    have hev : aeval (![x, p, q, 0] : Fin 4 → L) P = 0 := by
      simp only [P, map_add, map_mul, aeval_C, aeval_X, aeval_rename, hcomp_low]
      rw [show (![x, p, q, 0] : Fin 4 → L) 1 = p from rfl]
      linear_combination hGk
    rw [hP_eq, aeval_rename] at hev
    have hvec : (![x, p, q, 0] : Fin 4 → L) ∘ Fin.castSucc = fun i : Fin 3 => emb (X i) := by
      funext i; fin_cases i <;> rfl
    rw [hvec, aeval_levelField_X] at hev
    have hproj0 : aeval proj P = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) K) L (by rwa [map_zero])
    rw [hP_eq, hproj0, map_zero]
  have h1 := congrArg (aeval (![p, q, y, 0] : Fin 4 → L)) hP_zero
  simp only [P, map_add, map_mul, map_zero, aeval_C, aeval_X, aeval_rename, hcomp_up] at h1
  change aeval μ (pivot7Free R) = 0 at hupA
  rw [hupA, mul_zero, add_zero, show (![p, q, y, 0] : Fin 4 → L) 1 = q from rfl] at h1
  exact h1

/-- **Proposition 23.1 (part 1, unconditional)**: in the alternating D1 residue
`G = ![κ, -κ, κ, 0, 0, 0]`, the entire first-order upper numerator vanishes: `∀ j : Fin 7, (C₁)_j = 0`. -/
theorem affine_binary_alternating_C1_eq_zero [CharZero K]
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
    ∀ j : Fin 7, aeval μ (pderiv j (const7Free R)) + a₄ * aeval μ (pderiv j (pivot7Free R)) = 0 := by
  intro L emb p q y a₄ μ j
  have hAlt := affine_binary_eq_alternating_of_level2_zero hGood hκ hL hdvdR hdvdL hL2
  obtain ⟨_, _, hgrad, _, _, _, _, _, _⟩ :=
    affine_binary_generic_levelDatum hGood.1 hκ hL hdvdR hdvdL
  obtain ⟨_, hC1_0, _, _⟩ :=
    affine_binary_upper_identities hGood.1 hκ hL hdvdR hdvdL
  fin_cases j
  · exact hC1_0
  · refine affine_binary_const_grad_implies_upper_C1 (g := κ) hGood.1 hκ hL hdvdR hdvdL 0 ?_
    have h0 := congrFun hAlt 0; have hg := hgrad 0; dsimp only at hg; rw [h0] at hg; exact hg
  · refine affine_binary_const_grad_implies_upper_C1 (g := -κ) hGood.1 hκ hL hdvdR hdvdL 1 ?_
    have h1 := congrFun hAlt 1; have hg := hgrad 1; dsimp only at hg; rw [h1] at hg; simpa [map_neg] using hg
  · refine affine_binary_const_grad_implies_upper_C1 (g := κ) hGood.1 hκ hL hdvdR hdvdL 2 ?_
    have h2 := congrFun hAlt 2; have hg := hgrad 2; dsimp only at hg; rw [h2] at hg; exact hg
  · refine affine_binary_const_grad_implies_upper_C1 (g := 0) hGood.1 hκ hL hdvdR hdvdL 3 ?_
    have h3 := congrFun hAlt 3; have hg := hgrad 3; dsimp only at hg; rw [h3] at hg; simpa using hg
  · refine affine_binary_const_grad_implies_upper_C1 (g := 0) hGood.1 hκ hL hdvdR hdvdL 4 ?_
    have h4 := congrFun hAlt 4; have hg := hgrad 4; dsimp only at hg; rw [h4] at hg; simpa using hg
  · refine affine_binary_const_grad_implies_upper_C1 (g := 0) hGood.1 hκ hL hdvdR hdvdL 5 ?_
    have h5 := congrFun hAlt 5; have hg := hgrad 5; dsimp only at hg; rw [h5] at hg; simpa using hg

end

end IntegrableSystems.CubeType.O2ResidualD1Reduction
